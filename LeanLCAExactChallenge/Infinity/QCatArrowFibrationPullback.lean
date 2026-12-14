/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.InnerAnodyneMapping
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientStableCalculus
import LeanLCAExactChallenge.Infinity.QCatArrowLocalizationBridge
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing

/-!
# Inner-Horn Pullback Stability Along `qcatArrowDom` and `qcatArrowCod`

For any quasicategory `L : SSet.QCat.{u}`, any `n : ℕ`, any inner index `k : Fin (n + 3)` with
`0 < k.val ∧ k.val < n + 2`, any simplex `σ : Δ[n + 2] ⟶ L.obj`, and any quasicategory
`Q : SSet.QCat.{u}`, we prove that pulling back `Λ[n + 2, k].ι : Λ[n + 2, k] ⟶ Δ[n + 2]` along
either `(qcatArrowCod L).hom : (qcatArrow L).obj ⟶ L.obj` or `(qcatArrowDom L).hom` induces a
bicategorical equivalence on internal homs into `Q.obj`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial

/-! ## Section 1: Master `Finset`-Pairing Inner-Anodyne Lemma and `tailOverSlice` -/

private lemma sset_map_comp_apply {X : SSet.{u}} {U V W : SimplexCategoryᵒᵖ}
    (φ : U ⟶ V) (ψ : V ⟶ W) (x : X.obj U) :
    X.map ψ (X.map φ x) = X.map (φ ≫ ψ) x := by
  rw [X.map_comp]; rfl

private lemma sset_map_id_apply {X : SSet.{u}} {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    X.map (𝟙 U) x = x := by
  rw [X.map_id]; rfl

private lemma typeCat_ofHom_apply {α β : Type u} (f : α → β) (x : α) :
    (TypeCat.ofHom f) x = f x := rfl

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

/-- Master `Finset`-pairing inner-anodyne lemma on `Δ[N]`: given an interior vertex
`v : Fin (N + 1)` and an upward-closed predicate `P : Finset (Fin (N + 1)) → Prop` such that
every `P`-set contains vertices strictly below and strictly above `v` and `P S ↔ P (insert v S)`,
the subcomplex `{ α | ¬ P (img α) } ↪ Δ[N]` is inner anodyne. -/
private lemma finsetPairing_innerAnodyne
    {N : ℕ} (v : Fin (N + 1)) (P : Finset (Fin (N + 1)) → Prop)
    (hP_up : ∀ {S T : Finset (Fin (N + 1))}, S ⊆ T → P S → P T)
    (hP_lo : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ a ∈ S, a < v)
    (hP_hi : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ b ∈ S, v < b)
    (hP_v : ∀ {S : Finset (Fin (N + 1))}, P S ↔ P (insert v S)) :
    let K : SSet.Subcomplex (Δ[N] : SSet.{u}) :=
      { obj := fun U ↦ { α : (Δ[N] : SSet.{u}).obj U |
          ¬ P (Finset.univ.image (fun t ↦ (SSet.stdSimplex.objEquiv α).toOrderHom t)) }
        map := fun {_U _V} φ α hα hP ↦ hα (hP_up (by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨t, _, rfl⟩
          exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩) hP) }
    SSet.innerAnodyneExtensions K.ι := by
  classical
  intro K
  let img : ∀ {U : SimplexCategoryᵒᵖ}, (Δ[N] : SSet.{u}).obj U → Finset (Fin (N + 1)) :=
    fun {U} α ↦ Finset.univ.image (fun t : Fin (U.unop.len + 1) ↦
      (SSet.stdSimplex.objEquiv α).toOrderHom t)
  have himg_mono : ∀ {U V : SimplexCategoryᵒᵖ} (φ : U ⟶ V) (α : (Δ[N] : SSet.{u}).obj U),
      img ((Δ[N] : SSet.{u}).map φ α) ⊆ img α := by
    intro U V φ α x hx
    rcases Finset.mem_image.1 hx with ⟨t, _, rfl⟩
    exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩
  let Top : Finset (Finset (Fin (N + 1))) := Finset.univ.filter (fun T ↦ v ∈ T ∧ P T)
  let topOf : Finset (Fin (N + 1)) → Finset (Fin (N + 1)) := fun S ↦ insert v S
  have htopOf_mem : ∀ {S : Finset (Fin (N + 1))}, P S → topOf S ∈ Top := by
    intro S hS
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self v S, hP_v.1 hS⟩
  have htopOf_sub : ∀ {S₁ S₂ : Finset (Fin (N + 1))}, S₁ ⊆ S₂ → topOf S₁ ⊆ topOf S₂ :=
    fun h ↦ Finset.insert_subset_insert v h
  let isDownClosed : Finset (Finset (Fin (N + 1))) → Prop := fun M ↦
    M ⊆ Top ∧ ∀ T₁ ∈ Top, ∀ T₂ ∈ M, T₁.card < T₂.card → T₁ ∈ M
  let subOf : ∀ (M : Finset (Finset (Fin (N + 1)))), isDownClosed M →
      SSet.Subcomplex (Δ[N] : SSet.{u}) := fun M hM ↦
    { obj := fun U ↦ { α : (Δ[N] : SSet.{u}).obj U | ¬ P (img α) ∨ topOf (img α) ∈ M }
      map := fun {_U _V} φ α hα ↦ by
        by_cases hP : P (img ((Δ[N] : SSet.{u}).map φ α))
        · right
          have hPα : P (img α) := hP_up (himg_mono φ α) hP
          rcases hα with hnot | hMα
          · exact absurd hPα hnot
          · have hsub : topOf (img ((Δ[N] : SSet.{u}).map φ α)) ⊆ topOf (img α) :=
              htopOf_sub (himg_mono φ α)
            rcases eq_or_lt_of_le (Finset.card_le_card hsub) with heq | hlt
            · rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)]
              exact hMα
            · exact hM.2 _ (htopOf_mem hP) _ hMα hlt
        · exact Or.inl hP }
  have hTop_dc : isDownClosed Top := ⟨Finset.Subset.refl _, fun T₁ hT₁ _ _ _ ↦ hT₁⟩
  have hEmpty_dc : isDownClosed ∅ :=
    ⟨Finset.empty_subset _, fun _ _ _ h _ ↦ absurd h (Finset.notMem_empty _)⟩
  have hstep : ∀ (k' : ℕ) (M : Finset (Finset (Fin (N + 1)))) (hM : isDownClosed M),
      (Top \ M).card = k' →
      SSet.innerAnodyneExtensions
        (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf Top hTop_dc from
          fun _ _ hx ↦ hx.imp_right (fun h ↦ hM.1 h))) := by
    intro k'
    induction k' with
    | zero =>
      intro M hM hcard
      have hM_eq : M = Top := by
        apply Finset.Subset.antisymm hM.1
        intro T hT
        by_contra hnot
        have hpos : 0 < (Top \ M).card := Finset.card_pos.2 ⟨T, Finset.mem_sdiff.2 ⟨hT, hnot⟩⟩
        omega
      have hsub_eq : subOf M hM = subOf Top hTop_dc := by
        ext U x; simp [subOf, hM_eq]
      have : IsIso (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf Top hTop_dc from
          fun _ _ hx ↦ hx.imp_right (fun h ↦ hM.1 h))) := by
        refine ⟨⟨SSet.Subcomplex.homOfLE (le_of_eq hsub_eq.symm), ?_, ?_⟩⟩ <;>
          · first
            | (apply (cancel_mono (subOf M hM).ι).1; simp)
            | (apply (cancel_mono (subOf Top hTop_dc).ι).1; simp)
      exact MorphismProperty.of_isIso SSet.innerAnodyneExtensions _
    | succ k' ih =>
      intro M hM hcard
      have hne : (Top \ M).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨T, hT_diff, hT_min⟩ := Finset.exists_min_image (Top \ M) Finset.card hne
      rcases Finset.mem_sdiff.1 hT_diff with ⟨hT_top, hT_notM⟩
      rcases Finset.mem_filter.1 hT_top with ⟨_, hT_v, hT_P⟩
      let M' : Finset (Finset (Fin (N + 1))) := insert T M
      have hM'_dc : isDownClosed M' := by
        refine ⟨Finset.insert_subset hT_top hM.1, fun T₁ hT₁ T₂ hT₂ hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 hT₂ with rfl | hT₂M
        · refine Finset.mem_insert_of_mem ?_
          by_contra hnotM
          have hge := hT_min T₁ (Finset.mem_sdiff.2 ⟨hT₁, hnotM⟩)
          omega
        · exact Finset.mem_insert_of_mem (hM.2 T₁ hT₁ T₂ hT₂M hlt)
      have hM'_card : (Top \ M').card = k' := by
        have hEq : Top \ M' = (Top \ M).erase T := by
          ext S; simp [M', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hT_diff, hcard]
        simp
      have hle1 : subOf M hM ≤ subOf M' hM'_dc :=
        fun _ _ hx ↦ hx.imp_right (fun h ↦ Finset.mem_insert_of_mem h)
      have hle2 : subOf M' hM'_dc ≤ subOf Top hTop_dc :=
        fun _ _ hx ↦ hx.imp_right (fun h ↦ hM'_dc.1 h)
      have hcomp_eq : SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf Top hTop_dc from
          le_trans hle1 hle2) =
          SSet.Subcomplex.homOfLE hle1 ≫ SSet.Subcomplex.homOfLE hle2 := by
        apply (cancel_mono (subOf Top hTop_dc).ι).1; simp
      rw [hcomp_eq]
      refine SSet.innerAnodyneExtensions.comp_mem _ _ ?_ (ih M' hM'_dc hM'_card)
      obtain ⟨a_lo, ha_lo_T, ha_lo_lt⟩ := hP_lo hT_P
      obtain ⟨b_hi, hb_hi_T, hb_hi_gt⟩ := hP_hi hT_P
      have hT_card_ge2 : 2 ≤ T.card :=
        Finset.one_lt_card.2 ⟨v, hT_v, b_hi, hb_hi_T, ne_of_lt hb_hi_gt⟩
      let m' : ℕ := T.card - 1
      have hm_eq : T.card = m' + 1 := (Nat.sub_add_cancel (by omega)).symm
      let enum : Fin (m' + 1) ↪o Fin (N + 1) := T.orderEmbOfFin hm_eq
      have henum_mem : ∀ i : Fin (m' + 1), enum i ∈ T := T.orderEmbOfFin_mem hm_eq
      have henum_surj : ∀ p ∈ T, ∃ i : Fin (m' + 1), enum i = p := by
        intro p hp
        have : p ∈ Set.range enum := by rw [Finset.range_orderEmbOfFin]; exact hp
        exact this
      obtain ⟨s, hs_eq⟩ := henum_surj v hT_v
      obtain ⟨i_lo, hi_lo_eq⟩ := henum_surj a_lo ha_lo_T
      obtain ⟨i_hi, hi_hi_eq⟩ := henum_surj b_hi hb_hi_T
      have hs_gt_zero : 0 < s := by
        have hlt : i_lo < s := enum.lt_iff_lt.1 (by rw [hi_lo_eq, hs_eq]; exact ha_lo_lt)
        exact lt_of_le_of_lt (Fin.zero_le i_lo) hlt
      have hs_lt_last : s < Fin.last m' := by
        have hlt : s < i_hi := enum.lt_iff_lt.1 (by rw [hs_eq, hi_hi_eq]; exact hb_hi_gt)
        exact lt_of_lt_of_le hlt (Fin.le_last i_hi)
      let tMap : (Δ[m'] : SSet.{u}) ⟶ (Δ[N] : SSet.{u}) :=
        SSet.stdSimplex.map (SimplexCategory.Hom.mk enum.toOrderHom)
      have htMap_img : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) = Finset.univ.image (fun t ↦ enum ((SSet.stdSimplex.objEquiv σ).toOrderHom t)) := by
        intro U σ; ext p; simp only [img, Finset.mem_image, Finset.mem_univ, true_and]; rfl
      have htMap_sub_T : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) ⊆ T := by
        intro U σ p hp
        rw [htMap_img σ] at hp
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact henum_mem _
      have hT_topOf : topOf T = T := Finset.insert_eq_of_mem hT_v
      have htMap_mem_M' : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M' hM'_dc).obj U := by
        intro U σ
        by_cases hP : P (img (tMap.app U σ))
        · right
          have hsub : topOf (img (tMap.app U σ)) ⊆ T := by
            rw [← hT_topOf]; exact htopOf_sub (htMap_sub_T σ)
          rcases eq_or_lt_of_le (Finset.card_le_card hsub) with heq | hlt
          · rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)]
            exact Finset.mem_insert_self T M
          · exact hM'_dc.2 _ (htopOf_mem hP) T (Finset.mem_insert_self T M) hlt
        · exact Or.inl hP
      have htMap_mem_M_iff : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M hM).obj U ↔ σ ∈ (SSet.horn.{u} m' s).obj U := by
        intro U σ; constructor
        · intro hmem
          by_contra hnotH
          have hsurj : ∀ j : Fin (m' + 1), j ≠ s →
              j ∈ Set.range (SSet.stdSimplex.objEquiv σ).toOrderHom := by
            intro j hj; by_contra hnotj
            exact hnotH ((SSet.mem_horn_iff_notMem_range σ s).2 ⟨j, hj, hnotj⟩)
          have herase_sub : T.erase v ⊆ img (tMap.app U σ) := by
            intro p hp
            rcases Finset.mem_erase.1 hp with ⟨hne, hpT⟩
            obtain ⟨j, rfl⟩ := henum_surj p hpT
            have hjs : j ≠ s := fun h ↦ hne (by rw [h, hs_eq])
            obtain ⟨t, ht⟩ := hsurj j hjs
            rw [htMap_img σ]
            exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht]⟩
          have htop_eq : topOf (img (tMap.app U σ)) = T := by
            apply Finset.Subset.antisymm
            · rw [← hT_topOf]; exact htopOf_sub (htMap_sub_T σ)
            · intro p hp
              by_cases hpv : p = v
              · exact hpv ▸ Finset.mem_insert_self v _
              · exact Finset.mem_insert_of_mem (herase_sub (Finset.mem_erase.2 ⟨hpv, hp⟩))
          have hP_s : P (img (tMap.app U σ)) := hP_v.2 (by rw [show insert v (img (tMap.app U σ)) = T from htop_eq]; exact hT_P)
          rcases hmem with hnot | hM_mem
          · exact hnot hP_s
          · rw [htop_eq] at hM_mem; exact hT_notM hM_mem
        · intro hH
          by_cases hP : P (img (tMap.app U σ))
          · right
            obtain ⟨j, hjs, hnotj⟩ := (SSet.mem_horn_iff_notMem_range σ s).1 hH
            have hj_not_top : enum j ∉ topOf (img (tMap.app U σ)) := by
              intro hj_in
              rcases Finset.mem_insert.1 hj_in with hjeq | hj_img
              · exact hjs (enum.injective (hjeq.trans hs_eq.symm))
              · rw [htMap_img σ] at hj_img
                rcases Finset.mem_image.1 hj_img with ⟨t, _, ht⟩
                exact hnotj ⟨t, enum.injective ht⟩
            have hsub : topOf (img (tMap.app U σ)) ⊂ T := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨by rw [← hT_topOf]; exact htopOf_sub (htMap_sub_T σ), ?_⟩
              intro heq; exact hj_not_top (heq.symm ▸ henum_mem j)
            have hlt : (topOf (img (tMap.app U σ))).card < T.card := Finset.card_lt_card hsub
            by_contra hnotM
            have hge := hT_min _ (Finset.mem_sdiff.2 ⟨htopOf_mem hP, hnotM⟩)
            omega
          · exact Or.inl hP
      have htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {σ₁ σ₂ : (Δ[m'] : SSet.{u}).obj U},
          tMap.app U σ₁ = tMap.app U σ₂ → σ₁ = σ₂ := by
        intro U σ₁ σ₂ h
        apply SSet.stdSimplex.ext; intro t
        exact enum.injective (congrArg (fun (α : (Δ[N] : SSet.{u}).obj U) ↦
          (SSet.stdSimplex.objEquiv α).toOrderHom t) h)
      have hinv_ex : ∀ {U : SimplexCategoryᵒᵖ} (x : (subOf M' hM'_dc : SSet.{u}).obj U),
          x.1 ∉ (subOf M hM).obj U → ∃ σ : (Δ[m'] : SSet.{u}).obj U, tMap.app U σ = x.1 := by
        intro U x hnotM
        have hP : P (img x.1) := by
          by_contra hnot; exact hnotM (Or.inl hnot)
        have htop_eq : topOf (img x.1) = T := by
          rcases x.2 with hnot | hM'
          · exact absurd hP hnot
          · rcases Finset.mem_insert.1 hM' with hEq | hM_mem
            · exact hEq
            · exact absurd (Or.inr hM_mem) hnotM
        have hsubT : img x.1 ⊆ T := by
          rw [← htop_eq]; exact Finset.subset_insert _ _
        let idx : Fin (U.unop.len + 1) → Fin (m' + 1) := fun t ↦
          Classical.choose (henum_surj ((SSet.stdSimplex.objEquiv x.1).toOrderHom t)
            (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_spec : ∀ t, enum (idx t) = (SSet.stdSimplex.objEquiv x.1).toOrderHom t := fun t ↦
          Classical.choose_spec (henum_surj _ (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_mono : Monotone idx := fun t₁ t₂ ht ↦
          enum.le_iff_le.1 (by rw [hidx_spec t₁, hidx_spec t₂]; exact (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone ht)
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨idx, hidx_mono⟩), ?_⟩
        apply SSet.stdSimplex.ext; intro t; exact hidx_spec t
      have hpo := isPushout_subcomplex_of_monic_cover hle1 (SSet.horn.{u} m' s) tMap
        htMap_inj htMap_mem_M' htMap_mem_M_iff hinv_ex
      exact SSet.innerAnodyneExtensions.of_isPushout hpo
        (SSet.innerAnodyneExtensions.horn_ι hs_gt_zero hs_lt_last)
  have hEmpty_eq : subOf ∅ hEmpty_dc = K := by
    ext U x; simp [subOf, K, img]
  have hTop_eq : subOf Top hTop_dc = ⊤ := by
    ext U x; constructor
    · intro _; trivial
    · intro _
      by_cases hP : P (img x)
      · exact Or.inr (htopOf_mem hP)
      · exact Or.inl hP
  have hLA := hstep Top.card ∅ hEmpty_dc (by simp)
  let e : Arrow.mk K.ι ≅
      Arrow.mk (SSet.Subcomplex.homOfLE (show subOf ∅ hEmpty_dc ≤ subOf Top hTop_dc from
        fun _ _ hx ↦ hx.imp_right (fun h ↦ hEmpty_dc.1 h))) :=
    Arrow.isoMk
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq)
        hom_inv_id := by apply (cancel_mono K.ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf ∅ hEmpty_dc).ι).1; simp }
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x, by rw [hTop_eq]; trivial⟩
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        inv := (subOf Top hTop_dc).ι
        hom_inv_id := by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        inv_hom_id := by apply (cancel_mono (subOf Top hTop_dc).ι).1; rfl }
      (by apply (cancel_mono (subOf Top hTop_dc).ι).1; rfl)
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).2 hLA

private def simplexHom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f) :
    ⦋a⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.Hom.mk ⟨f, hf⟩

private def simplexApply {a b : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) (t : Fin (a + 1)) : Fin (b + 1) :=
  φ.toOrderHom t

private lemma simplexApply_mono {a b : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) : Monotone (simplexApply φ) :=
  φ.toOrderHom.monotone

private lemma simplexApply_simplexHom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f)
    (t : Fin (a + 1)) : simplexApply (simplexHom f hf) t = f t := rfl

private lemma simplexApply_comp {a b c : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) (ψ : ⦋b⦌ ⟶ ⦋c⦌)
    (t : Fin (a + 1)) : simplexApply (φ ≫ ψ) t = simplexApply ψ (simplexApply φ t) := rfl

private lemma simplexApply_id {a : ℕ} (t : Fin (a + 1)) : simplexApply (𝟙 ⦋a⦌) t = t := rfl

private lemma simplexApply_eqToHom {a b : ℕ} (h : a = b) (t : Fin (a + 1)) :
    (simplexApply (eqToHom (by rw [h] : ⦋a⦌ = ⦋b⦌)) t).1 = t.1 := by
  subst h; rfl

private lemma simplexHom_ext {a b : ℕ} {φ ψ : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ t : Fin (a + 1), (simplexApply φ t).1 = (simplexApply ψ t).1) : φ = ψ := by
  ext t; exact h t

private lemma stdSimplex_map_objEquiv_symm {a b c : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) (ψ : ⦋b⦌ ⟶ ⦋c⦌) :
    (Δ[c] : SSet.{u}).map φ.op (SSet.stdSimplex.objEquiv.symm ψ) =
      SSet.stdSimplex.objEquiv.symm (φ ≫ ψ) := by
  apply SSet.stdSimplex.ext; intro t; rfl

/-- Inclusion `⦋m - i.1⦌ ⟶ ⦋m⦌` sending `t` to `i + t`. -/
private def tailIncl (m : ℕ) (i : Fin (m + 1)) : ⦋m - i.1⦌ ⟶ ⦋m⦌ :=
  simplexHom (fun t ↦ ⟨i.1 + t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 (by omega))

/-- Right inclusion `⦋b⦌ ⟶ ⦋a + 1 + b⦌` sending `t` to `a + 1 + t`. -/
private def rightIncl (a b : ℕ) : ⦋b⦌ ⟶ ⦋a + 1 + b⦌ :=
  simplexHom (fun t ↦ ⟨a + 1 + t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 (by omega))

/-- Left functoriality of the ordinal join `⦋a'⦌ ⋆ ⦋b⦌ ⟶ ⦋a⦌ ⋆ ⦋b⦌`. -/
private def joinMapLeft {a' a : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) : ⦋a' + 1 + b⦌ ⟶ ⦋a + 1 + b⦌ :=
  simplexHom
    (fun t ↦
      if ht : t.1 ≤ a' then
        ⟨(simplexApply φ ⟨t.1, by omega⟩).1, by omega⟩
      else
        ⟨a + 1 + (t.1 - (a' + 1)), by omega⟩)
    (fun t₁ t₂ h ↦ by
      by_cases h1 : t₁.1 ≤ a' <;> by_cases h2 : t₂.1 ≤ a'
      · simp only [h1, h2, ↓reduceDIte]
        exact Fin.mk_le_mk.2 (simplexApply_mono φ (Fin.mk_le_mk.2 h))
      · simp only [h1, h2, ↓reduceDIte]
        have := (simplexApply φ ⟨t₁.1, by omega⟩).2
        exact Fin.mk_le_mk.2 (by omega)
      · exfalso; exact h1 (le_trans h h2)
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega))

private lemma rightIncl_comp_joinMapLeft {a' a : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) :
    rightIncl a' b ≫ joinMapLeft φ b = rightIncl a b := by
  apply simplexHom_ext; intro t
  rw [simplexApply_comp, rightIncl, rightIncl, joinMapLeft,
    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
  have hnot : ¬ (a' + 1 + t.1 ≤ a') := by omega
  simp only [hnot, ↓reduceDIte]; omega

private lemma joinMapLeft_id (a b : ℕ) : joinMapLeft (𝟙 ⦋a⦌) b = 𝟙 ⦋a + 1 + b⦌ := by
  apply simplexHom_ext; intro t
  rw [joinMapLeft, simplexApply_simplexHom, simplexApply_id]
  by_cases ht : t.1 ≤ a
  · simp [ht, simplexApply_id]
  · simp only [ht, ↓reduceDIte]; omega

private lemma joinMapLeft_comp {a'' a' a : ℕ} (ψ : ⦋a''⦌ ⟶ ⦋a'⦌) (φ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) :
    joinMapLeft (ψ ≫ φ) b = joinMapLeft ψ b ≫ joinMapLeft φ b := by
  apply simplexHom_ext; intro t
  rw [simplexApply_comp, joinMapLeft, joinMapLeft, joinMapLeft,
    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
  by_cases ht : t.1 ≤ a''
  · have hlt : (simplexApply ψ ⟨t.1, by omega⟩).1 ≤ a' := by omega
    simp only [ht, ↓reduceDIte, hlt]; rfl
  · have hnot : ¬ (a' + 1 + (t.1 - (a'' + 1)) ≤ a') := by omega
    simp only [ht, ↓reduceDIte, hnot]; omega

/-- The tail over-slice `L_{/σ|_{[i, m]}}` for `σ : Δ[m] ⟶ L` and `i : Fin (m + 1)`. -/
private def tailOverSlice (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) : SSet.{u} where
  obj U :=
    { τ : L _⦋U.unop.len + 1 + (m - i.1)⦌ //
      L.map (rightIncl U.unop.len (m - i.1)).op τ =
        σ.app (op ⦋m - i.1⦌) (SSet.stdSimplex.objEquiv.symm (tailIncl m i)) }
  map {U V} φ := TypeCat.ofHom fun τ ↦
    ⟨L.map (joinMapLeft φ.unop (m - i.1)).op τ.1, by
      rw [sset_map_comp_apply, ← op_comp, rightIncl_comp_joinMapLeft]
      exact τ.2⟩
  map_id U := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map (joinMapLeft (𝟙 U.unop) (m - i.1)).op τ.1 = τ.1
    rw [joinMapLeft_id, op_id, sset_map_id_apply]
  map_comp {U V W} φ ψ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map (joinMapLeft (ψ.unop ≫ φ.unop) (m - i.1)).op τ.1 =
      L.map (joinMapLeft ψ.unop (m - i.1)).op (L.map (joinMapLeft φ.unop (m - i.1)).op τ.1)
    rw [joinMapLeft_comp, op_comp, ← sset_map_comp_apply]

/-- Drop the prefix `[i, j)` in the tail of `tailOverSlice`. -/
private def tailDrop (a m : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    ⦋a + 1 + (m - j.1)⦌ ⟶ ⦋a + 1 + (m - i.1)⦌ :=
  simplexHom
    (fun t ↦
      if ht : t.1 ≤ a then ⟨t.1, by omega⟩
      else ⟨a + 1 + (j.1 - i.1) + (t.1 - (a + 1)), by omega⟩)
    (fun t₁ t₂ h ↦ by
      by_cases h1 : t₁.1 ≤ a <;> by_cases h2 : t₂.1 ≤ a
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
      · exfalso; exact h1 (le_trans h h2)
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega))

private lemma tailDrop_comp_joinMapLeft {a' a m : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    tailDrop a' m hij ≫ joinMapLeft φ (m - i.1) =
      joinMapLeft φ (m - j.1) ≫ tailDrop a m hij := by
  apply simplexHom_ext; intro t
  rw [simplexApply_comp, simplexApply_comp, tailDrop, tailDrop, joinMapLeft, joinMapLeft,
    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
  by_cases ht : t.1 ≤ a'
  · have hlt : (simplexApply φ ⟨t.1, by omega⟩).1 ≤ a := by omega
    simp only [ht, ↓reduceDIte, hlt]
  · have h1 : ¬ (a' + 1 + (j.1 - i.1) + (t.1 - (a' + 1)) ≤ a') := by omega
    have h2 : ¬ (a + 1 + (t.1 - (a' + 1)) ≤ a) := by omega
    simp only [ht, ↓reduceDIte, h1, h2]; omega

/-- Transition map `tailOverSlice L σ i ⟶ tailOverSlice L σ j` for `i ≤ j`. -/
private def tailOverSliceMap (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    tailOverSlice L σ i ⟶ tailOverSlice L σ j where
  app U := TypeCat.ofHom fun τ ↦
    ⟨L.map (tailDrop U.unop.len m hij).op τ.1, by
      let δ : ⦋m - j.1⦌ ⟶ ⦋m - i.1⦌ :=
        simplexHom (fun t ↦ ⟨(j.1 - i.1) + t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 (by omega))
      have hcomm : rightIncl U.unop.len (m - j.1) ≫ tailDrop U.unop.len m hij =
          δ ≫ rightIncl U.unop.len (m - i.1) := by
        apply simplexHom_ext; intro t
        rw [simplexApply_comp, simplexApply_comp, rightIncl, rightIncl, tailDrop,
          simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom,
          simplexApply_simplexHom]
        have hnot : ¬ (U.unop.len + 1 + t.1 ≤ U.unop.len) := by omega
        simp only [hnot, ↓reduceDIte]; omega
      rw [sset_map_comp_apply, ← op_comp, hcomm, op_comp, ← sset_map_comp_apply, τ.2]
      have hnat := ConcreteCategory.congr_hom (σ.naturality δ.op).symm
        (SSet.stdSimplex.objEquiv.symm (tailIncl m i))
      refine hnat.trans (congrArg (σ.app (op ⦋m - j.1⦌)) ?_)
      change (Δ[m] : SSet.{u}).map δ.op (SSet.stdSimplex.objEquiv.symm (tailIncl m i)) = _
      rw [stdSimplex_map_objEquiv_symm]
      congr 1; apply simplexHom_ext; intro t
      dsimp only [δ]
      rw [simplexApply_comp, tailIncl, tailIncl, simplexApply_simplexHom, simplexApply_simplexHom,
        simplexApply_simplexHom]; dsimp; omega⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map (tailDrop V.unop.len m hij).op (L.map (joinMapLeft φ.unop (m - i.1)).op τ.1) =
      L.map (joinMapLeft φ.unop (m - j.1)).op (L.map (tailDrop U.unop.len m hij).op τ.1)
    rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp,
      tailDrop_comp_joinMapLeft]

private lemma tailOverSliceMap_id (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) :
    tailOverSliceMap L σ (le_refl i) = 𝟙 (tailOverSlice L σ i) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
  have hid : tailDrop U.unop.len m (le_refl i) = 𝟙 _ := by
    apply simplexHom_ext; intro t
    rw [tailDrop, simplexApply_simplexHom, simplexApply_id]
    by_cases ht : t.1 ≤ U.unop.len
    · simp [ht]
    · simp only [ht, ↓reduceDIte]; omega
  change L.map (tailDrop U.unop.len m (le_refl i)).op τ.1 = τ.1
  rw [hid, op_id, sset_map_id_apply]

private lemma tailOverSliceMap_comp (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    tailOverSliceMap L σ hij ≫ tailOverSliceMap L σ hjk =
      tailOverSliceMap L σ (le_trans hij hjk) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
  have hcomp : tailDrop U.unop.len m hjk ≫ tailDrop U.unop.len m hij =
      tailDrop U.unop.len m (le_trans hij hjk) := by
    apply simplexHom_ext; intro t
    rw [simplexApply_comp, tailDrop, tailDrop, tailDrop,
      simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
    by_cases ht : t.1 ≤ U.unop.len
    · simp [ht]
    · have h1 : ¬ (U.unop.len + 1 + (k.1 - j.1) + (t.1 - (U.unop.len + 1)) ≤ U.unop.len) := by omega
      simp only [ht, ↓reduceDIte, h1]; omega
  change L.map (tailDrop U.unop.len m hjk).op (L.map (tailDrop U.unop.len m hij).op τ.1) =
    L.map (tailDrop U.unop.len m (le_trans hij hjk)).op τ.1
  rw [sset_map_comp_apply, ← op_comp, hcomp]

/-- Given a subcomplex `A ≤ Δ[R]` and `u : A ⟶ tailOverSlice L σ i`, every simplex
`α : ⦋a⦌ ⟶ ⦋R + 1 + (m - i.1)⦌` whose left part (`≤ R`, when nonempty) lies in `A`
evaluates to a simplex of `L` in a way that is natural in `α`. -/
private def tailOverSliceEval (L : SSet.{u}) {m R : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) (A : SSet.Subcomplex (Δ[R] : SSet.{u}))
    (u : (A : SSet.{u}) ⟶ tailOverSlice L σ i)
    {a : ℕ} (α : ⦋a⦌ ⟶ ⦋R + 1 + (m - i.1)⦌)
    (hA : ∀ (sMax : Fin (a + 1)) (hsMax : (simplexApply α sMax).1 ≤ R),
      SSet.stdSimplex.objEquiv.symm
        (simplexHom
          (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply α ⟨t.1, by omega⟩).1, by
            have hle := simplexApply_mono α (show (⟨t.1, by omega⟩ : Fin (a + 1)) ≤ sMax from
              Fin.mk_le_mk.2 (by omega))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α (Fin.mk_le_mk.2 h)))) ∈
        A.obj (op ⦋sMax.1⦌)) :
    L _⦋a⦌ := by
  classical
  exact
    if hleft : ∃ t : Fin (a + 1), (simplexApply α t).1 ≤ R then
      let S_left : Finset (Fin (a + 1)) := Finset.univ.filter (fun t ↦ (simplexApply α t).1 ≤ R)
      have hS_ne : S_left.Nonempty := by
        rcases hleft with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      let sMax : Fin (a + 1) := S_left.max' hS_ne
      have hsMax_le : (simplexApply α sMax).1 ≤ R := (Finset.mem_filter.1 (Finset.max'_mem _ hS_ne)).2
      let β_hom : ⦋sMax.1⦌ ⟶ ⦋R⦌ :=
        simplexHom
          (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply α ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩).1, by
            have hle := simplexApply_mono α (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩ : Fin (a + 1)) ≤ sMax from
              Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α (Fin.mk_le_mk.2 h)))
      let ψ_hom : ⦋a⦌ ⟶ ⦋sMax.1 + 1 + (m - i.1)⦌ :=
        simplexHom
          (fun t ↦
            if ht : t.1 ≤ sMax.1 then ⟨t.1, by omega⟩
            else ⟨sMax.1 + 1 + ((simplexApply α t).1 - (R + 1)), by
              have := (simplexApply α t).2; omega⟩)
          (fun t₁ t₂ h ↦ by
            by_cases h1 : t₁.1 ≤ sMax.1 <;> by_cases h2 : t₂.1 ≤ sMax.1
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
            · exfalso; exact h1 (le_trans h h2)
            · simp only [h1, h2, ↓reduceDIte]
              have hmono : (simplexApply α t₁).1 ≤ (simplexApply α t₂).1 := simplexApply_mono α h
              exact Fin.mk_le_mk.2 (by omega))
      L.map ψ_hom.op (u.app (op ⦋sMax.1⦌) ⟨SSet.stdSimplex.objEquiv.symm β_hom, hA sMax hsMax_le⟩).1
    else
      let γ_hom : ⦋a⦌ ⟶ ⦋m⦌ :=
        simplexHom
          (fun t ↦ ⟨i.1 + ((simplexApply α t).1 - (R + 1)), by
            have := (simplexApply α t).2; omega⟩)
          (fun t₁ t₂ h ↦ Fin.mk_le_mk.2 (by
            have hmono : (simplexApply α t₁).1 ≤ (simplexApply α t₂).1 := simplexApply_mono α h
            omega))
      σ.app (op ⦋a⦌) (SSet.stdSimplex.objEquiv.symm γ_hom)

private lemma tailOverSliceEval_naturality (L : SSet.{u}) {m R : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) (A : SSet.Subcomplex (Δ[R] : SSet.{u}))
    (u : (A : SSet.{u}) ⟶ tailOverSlice L σ i)
    {a b : ℕ} (φ : ⦋b⦌ ⟶ ⦋a⦌) (α : ⦋a⦌ ⟶ ⦋R + 1 + (m - i.1)⦌)
    (hAα : ∀ (sMax : Fin (a + 1)) (hsMax : (simplexApply α sMax).1 ≤ R),
      SSet.stdSimplex.objEquiv.symm
        (simplexHom
          (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply α ⟨t.1, by omega⟩).1, by
            have hle := simplexApply_mono α (show (⟨t.1, by omega⟩ : Fin (a + 1)) ≤ sMax from
              Fin.mk_le_mk.2 (by omega))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α (Fin.mk_le_mk.2 h)))) ∈
        A.obj (op ⦋sMax.1⦌))
    (hAφα : ∀ (sMax : Fin (b + 1)) (hsMax : (simplexApply (φ ≫ α) sMax).1 ≤ R),
      SSet.stdSimplex.objEquiv.symm
        (simplexHom
          (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply (φ ≫ α) ⟨t.1, by omega⟩).1, by
            have hle := simplexApply_mono (φ ≫ α) (show (⟨t.1, by omega⟩ : Fin (b + 1)) ≤ sMax from
              Fin.mk_le_mk.2 (by omega))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono (φ ≫ α) (Fin.mk_le_mk.2 h)))) ∈
        A.obj (op ⦋sMax.1⦌)) :
    tailOverSliceEval L σ i A u (φ ≫ α) hAφα =
      L.map φ.op (tailOverSliceEval L σ i A u α hAα) := by
  classical
  unfold tailOverSliceEval
  by_cases hleftV : ∃ t : Fin (b + 1), (simplexApply (φ ≫ α) t).1 ≤ R
  · have hleftU : ∃ t : Fin (a + 1), (simplexApply α t).1 ≤ R := by
      rcases hleftV with ⟨t, ht⟩; exact ⟨simplexApply φ t, ht⟩
    simp only [hleftV, hleftU, ↓reduceDIte]
    set S_V : Finset (Fin (b + 1)) := Finset.univ.filter (fun t ↦ (simplexApply (φ ≫ α) t).1 ≤ R)
    set S_U : Finset (Fin (a + 1)) := Finset.univ.filter (fun t ↦ (simplexApply α t).1 ≤ R)
    have hSV_ne : S_V.Nonempty := by
      rcases hleftV with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
    have hSU_ne : S_U.Nonempty := by
      rcases hleftU with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
    set sV := S_V.max' hSV_ne
    set sU := S_U.max' hSU_ne
    have hsV_le : (simplexApply (φ ≫ α) sV).1 ≤ R := (Finset.mem_filter.1 (Finset.max'_mem _ hSV_ne)).2
    have hsU_le : (simplexApply α sU).1 ≤ R := (Finset.mem_filter.1 (Finset.max'_mem _ hSU_ne)).2
    have hφ_sV_le : (simplexApply φ sV).1 ≤ sU.1 :=
      Finset.le_max' S_U (simplexApply φ sV) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsV_le⟩)
    let φ_left : ⦋sV.1⦌ ⟶ ⦋sU.1⦌ :=
      simplexHom
        (fun t : Fin (sV.1 + 1) ↦ ⟨(simplexApply φ ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sV.2⟩).1, by
          have := simplexApply_mono φ (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sV.2⟩ : Fin (b + 1)) ≤ sV from
            Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
          omega⟩)
        (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono φ (Fin.mk_le_mk.2 h)))
    let βU_hom : ⦋sU.1⦌ ⟶ ⦋R⦌ :=
      simplexHom
        (fun t : Fin (sU.1 + 1) ↦ ⟨(simplexApply α ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sU.2⟩).1, by
          have hle := simplexApply_mono α (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sU.2⟩ : Fin (a + 1)) ≤ sU from
            Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
          omega⟩)
        (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α (Fin.mk_le_mk.2 h)))
    have hnat_u := ConcreteCategory.congr_hom (u.naturality φ_left.op)
      ⟨SSet.stdSimplex.objEquiv.symm βU_hom, hAα sU hsU_le⟩
    have hu_eq : (u.app (op ⦋sV.1⦌) ⟨SSet.stdSimplex.objEquiv.symm (simplexHom
          (fun t : Fin (sV.1 + 1) ↦ ⟨(simplexApply (φ ≫ α) ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sV.2⟩).1, by
            have hle := simplexApply_mono (φ ≫ α) (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sV.2⟩ : Fin (b + 1)) ≤ sV from
              Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono (φ ≫ α) (Fin.mk_le_mk.2 h)))),
        hAφα sV hsV_le⟩).1 =
        L.map (joinMapLeft φ_left (m - i.1)).op
          (u.app (op ⦋sU.1⦌) ⟨SSet.stdSimplex.objEquiv.symm βU_hom, hAα sU hsU_le⟩).1 :=
      (congrArg (fun x ↦ (u.app (op ⦋sV.1⦌) x).1)
        (Subtype.ext (by apply SSet.stdSimplex.ext; intro t; rfl))).trans (congrArg Subtype.val hnat_u)
    rw [hu_eq, sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
    congr 2; apply congrArg L.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
    rw [simplexApply_comp, simplexApply_comp, joinMapLeft,
      simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
    by_cases ht : t.1 ≤ sV.1
    · have hφt : (simplexApply φ t).1 ≤ sU.1 := by
        have := simplexApply_mono φ (show t ≤ sV from ht); omega
      dsimp only [sV, sU, S_V, S_U] at ht hφt ⊢
      simp only [ht, hφt, ↓reduceDIte, φ_left, simplexApply_simplexHom]
    · have hgt_r : R < (simplexApply (φ ≫ α) t).1 := by
        by_contra hle
        exact ht (Finset.le_max' S_V t (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt hle⟩))
      have hφt : ¬ ((simplexApply φ t).1 ≤ sU.1) := by
        intro hle
        have := simplexApply_mono α (show simplexApply φ t ≤ sU from hle)
        have hcomp : (simplexApply (φ ≫ α) t).1 = (simplexApply α (simplexApply φ t)).1 := rfl
        omega
      dsimp only [sV, sU, S_V, S_U] at ht hφt ⊢
      simp only [ht, hφt, ↓reduceDIte]
      have hnot2 : ¬ ((S_V.max' hSV_ne).1 + 1 + ((simplexApply (φ ≫ α) t).1 - (R + 1)) ≤ (S_V.max' hSV_ne).1) := by omega
      rw [dite_eq_right hnot2]
      change (S_U.max' hSU_ne).1 + 1 + ((S_V.max' hSV_ne).1 + 1 + ((simplexApply (φ ≫ α) t).1 - (R + 1)) - ((S_V.max' hSV_ne).1 + 1)) =
        (S_U.max' hSU_ne).1 + 1 + ((simplexApply (φ ≫ α) t).1 - (R + 1))
      omega
  · by_cases hleftU : ∃ t : Fin (a + 1), (simplexApply α t).1 ≤ R
    · simp only [hleftV, hleftU, ↓reduceDIte]
      set S_U : Finset (Fin (a + 1)) := Finset.univ.filter (fun t ↦ (simplexApply α t).1 ≤ R)
      have hSU_ne : S_U.Nonempty := by
        rcases hleftU with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      set sU := S_U.max' hSU_ne
      have hsU_le : (simplexApply α sU).1 ≤ R := (Finset.mem_filter.1 (Finset.max'_mem _ hSU_ne)).2
      have hφ_gt : ∀ t : Fin (b + 1), ¬ ((simplexApply φ t).1 ≤ sU.1) := by
        intro t hle
        exact hleftV ⟨t, le_trans (simplexApply_mono α (show simplexApply φ t ≤ sU from hle)) hsU_le⟩
      let δ : ⦋b⦌ ⟶ ⦋m - i.1⦌ :=
        simplexHom
          (fun t ↦ ⟨(simplexApply (φ ≫ α) t).1 - (R + 1), by
            have := (simplexApply (φ ≫ α) t).2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (by
            have := simplexApply_mono (φ ≫ α) h; omega))
      have hfac : φ ≫ (simplexHom
          (fun t ↦ if ht : t.1 ≤ sU.1 then ⟨t.1, by omega⟩
            else ⟨sU.1 + 1 + ((simplexApply α t).1 - (R + 1)), by
              have := (simplexApply α t).2; omega⟩)
          (fun t₁ t₂ h ↦ by
            by_cases h1 : t₁.1 ≤ sU.1 <;> by_cases h2 : t₂.1 ≤ sU.1
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
            · exfalso; exact h1 (le_trans h h2)
            · simp only [h1, h2, ↓reduceDIte]
              have := simplexApply_mono α h; exact Fin.mk_le_mk.2 (by omega)) :
          ⦋a⦌ ⟶ ⦋sU.1 + 1 + (m - i.1)⦌) = δ ≫ rightIncl sU.1 (m - i.1) := by
        apply simplexHom_ext; intro t
        dsimp only [δ]
        rw [simplexApply_comp, simplexApply_comp, rightIncl,
          simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
        simp only [hφ_gt t, ↓reduceDIte]; rfl
      rw [sset_map_comp_apply, ← op_comp, hfac, op_comp, ← sset_map_comp_apply,
        (u.app (op ⦋sU.1⦌) _).2]
      have hnat := ConcreteCategory.congr_hom (σ.naturality δ.op)
        (SSet.stdSimplex.objEquiv.symm (tailIncl m i))
      refine (congrArg (σ.app (op ⦋b⦌)) ?_).trans hnat
      change _ = (Δ[m] : SSet.{u}).map δ.op (SSet.stdSimplex.objEquiv.symm (tailIncl m i))
      rw [stdSimplex_map_objEquiv_symm]; congr 1
    · simp only [hleftV, hleftU, ↓reduceDIte]
      have hnat := ConcreteCategory.congr_hom (σ.naturality φ.op)
        (SSet.stdSimplex.objEquiv.symm (simplexHom
          (fun t ↦ ⟨i.1 + ((simplexApply α t).1 - (R + 1)), by
            have := (simplexApply α t).2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (by have := simplexApply_mono α h; omega))))
      refine (congrArg (σ.app (op ⦋b⦌)) ?_).trans hnat
      change _ = (Δ[m] : SSet.{u}).map φ.op _
      rw [stdSimplex_map_objEquiv_symm]; congr 1

/-- Every `tailOverSlice L σ i` is a quasicategory when `L` is a quasicategory. -/
private instance tailOverSlice_quasicategory (L : SSet.{u}) [SSet.Quasicategory L]
    {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) (i : Fin (m + 1)) :
    SSet.Quasicategory (tailOverSlice L σ i) := by
  classical
  refine ⟨fun {r} j u hj0 hjr ↦ ?_⟩
  let R : ℕ := r + 2
  let N : ℕ := R + 1 + (m - i.1)
  let v : Fin (N + 1) := ⟨j.1, by omega⟩
  let P : Finset (Fin (N + 1)) → Prop := fun S ↦
    ∀ t : Fin (R + 1), t ≠ j → (⟨t.1, by omega⟩ : Fin (N + 1)) ∈ S
  have hP_up : ∀ {S T : Finset (Fin (N + 1))}, S ⊆ T → P S → P T :=
    fun hsub hS t ht ↦ hsub (hS t ht)
  have hP_lo : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ a ∈ S, a < v := by
    intro S hS; exact ⟨⟨0, by omega⟩, hS 0 (ne_of_lt hj0), hj0⟩
  have hP_hi : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ b ∈ S, v < b := by
    intro S hS; exact ⟨⟨R, by omega⟩, hS (Fin.last R) (ne_of_gt hjr), hjr⟩
  have hP_v : ∀ {S : Finset (Fin (N + 1))}, P S ↔ P (insert v S) := by
    intro S; constructor
    · exact hP_up (Finset.subset_insert _ _)
    · intro hS t ht
      rcases Finset.mem_insert.1 (hS t ht) with heq | hmem
      · exfalso; exact ht (Fin.ext (show t.1 = j.1 from congrArg (fun x : Fin (N + 1) ↦ x.1) heq))
      · exact hmem
  let K : SSet.Subcomplex (Δ[N] : SSet.{u}) :=
    { obj := fun U ↦ { α : (Δ[N] : SSet.{u}).obj U |
        ¬ P (Finset.univ.image (fun t ↦ (SSet.stdSimplex.objEquiv α).toOrderHom t)) }
      map := fun {_U _V} φ α hα hP ↦ hα (hP_up (by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨t, _, rfl⟩
        exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩) hP) }
  have hK_anod : SSet.innerAnodyneExtensions K.ι :=
    finsetPairing_innerAnodyne v P hP_up hP_lo hP_hi hP_v
  have hK_horn : ∀ {U : SimplexCategoryᵒᵖ} (α : K.obj U)
      (sMax : Fin (U.unop.len + 1))
      (hsMax : (simplexApply (SSet.stdSimplex.objEquiv α.1) sMax).1 ≤ R),
      SSet.stdSimplex.objEquiv.symm
        (simplexHom
          (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply (SSet.stdSimplex.objEquiv α.1) ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩).1, by
            have hle := simplexApply_mono (SSet.stdSimplex.objEquiv α.1)
              (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩ : Fin (U.unop.len + 1)) ≤ sMax from Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
            omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono (SSet.stdSimplex.objEquiv α.1) (Fin.mk_le_mk.2 h)))) ∈
        (SSet.horn.{u} R j).obj (op ⦋sMax.1⦌) := by
    intro U α sMax _
    apply (SSet.mem_horn_iff_notMem_range _ j).2
    have hnotP : ¬ ∀ t : Fin (R + 1), t ≠ j →
        (⟨t.1, by omega⟩ : Fin (N + 1)) ∈
          Finset.univ.image (fun s ↦ (SSet.stdSimplex.objEquiv α.1).toOrderHom s) := α.2
    push Not at hnotP
    rcases hnotP with ⟨t₀, ht₀_ne, ht₀_not⟩
    refine ⟨t₀, ht₀_ne, ?_⟩
    rintro ⟨s, hs⟩
    apply ht₀_not
    refine Finset.mem_image.2 ⟨⟨s.1, lt_of_le_of_lt (Nat.le_of_lt_succ s.2) sMax.2⟩, Finset.mem_univ _,
      Fin.ext (congrArg (fun x : Fin (R + 1) ↦ x.1) hs)⟩
  let fK : (K : SSet.{u}) ⟶ L :=
    { app := fun U ↦ TypeCat.ofHom fun α ↦
        tailOverSliceEval L σ i (SSet.horn.{u} R j) u (SSet.stdSimplex.objEquiv α.1) (hK_horn α)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro α
        exact tailOverSliceEval_naturality L σ i (SSet.horn.{u} R j) u φ.unop
          (SSet.stdSimplex.objEquiv α.1) (hK_horn α) (hK_horn ((K : SSet.{u}).map φ α)) }
  obtain ⟨g, hg⟩ := exists_extension_of_innerAnodyne hK_anod fK
  let τ : L _⦋N⦌ := SSet.yonedaEquiv g
  have hτ_tail : L.map (rightIncl R (m - i.1)).op τ =
      σ.app (op ⦋m - i.1⦌) (SSet.stdSimplex.objEquiv.symm (tailIncl m i)) := by
    have hmem : SSet.stdSimplex.objEquiv.symm (rightIncl R (m - i.1)) ∈ K.obj (op ⦋m - i.1⦌) := by
      intro hP
      rcases Finset.mem_image.1 (hP 0 (ne_of_lt hj0)) with ⟨t, _, ht⟩
      have hval := congrArg Fin.val ht
      change R + 1 + t.1 = 0 at hval; omega
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋m - i.1⦌))
      ⟨SSet.stdSimplex.objEquiv.symm (rightIncl R (m - i.1)), hmem⟩
    have hleft : (K.ι ≫ g).app (op ⦋m - i.1⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (rightIncl R (m - i.1)), hmem⟩ =
        L.map (rightIncl R (m - i.1)).op τ := by
      change g.app _ ((Δ[N] : SSet.{u}).map (rightIncl R (m - i.1)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))) = _
      exact ConcreteCategory.congr_hom (g.naturality (rightIncl R (m - i.1)).op) _
    rw [← hleft, h1]
    change tailOverSliceEval L σ i (SSet.horn.{u} R j) u (rightIncl R (m - i.1)) _ = _
    unfold tailOverSliceEval
    have hnot : ¬ ∃ t : Fin (m - i.1 + 1), (simplexApply (rightIncl R (m - i.1)) t).1 ≤ R := by
      rintro ⟨t, ht⟩; rw [rightIncl, simplexApply_simplexHom] at ht; dsimp at ht; omega
    simp only [hnot, ↓reduceDIte]
    congr 1; congr 1; apply simplexHom_ext; intro t
    rw [tailIncl, simplexApply_simplexHom, simplexApply_simplexHom]
    have hr : (simplexApply (rightIncl R (m - i.1)) t).1 = R + 1 + t.1 := rfl
    change i.1 + ((simplexApply (rightIncl R (m - i.1)) t).1 - (R + 1)) = i.1 + t.1
    omega
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hτ_tail⟩, ?_⟩
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro β; apply Subtype.ext
  symm
  let α_hom : ⦋U.unop.len + 1 + (m - i.1)⦌ ⟶ ⦋N⦌ :=
    joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1)
  have hα_mem : SSet.stdSimplex.objEquiv.symm α_hom ∈ K.obj (op ⦋U.unop.len + 1 + (m - i.1)⦌) := by
    intro hP
    obtain ⟨t₀, ht₀_ne, ht₀_not⟩ := (SSet.mem_horn_iff_notMem_range β.1 j).1 β.2
    rcases Finset.mem_image.1 (hP t₀ ht₀_ne) with ⟨s, _, hs⟩
    have hs_val : (simplexApply α_hom s).1 = t₀.1 := congrArg Fin.val hs
    rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
      joinMapLeft, simplexApply_simplexHom] at hs_val
    by_cases hle : s.1 ≤ U.unop.len
    · simp only [hle, ↓reduceDIte] at hs_val
      exact ht₀_not ⟨⟨s.1, Nat.lt_succ_of_le hle⟩, Fin.ext hs_val⟩
    · simp only [hle, ↓reduceDIte] at hs_val; omega
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋U.unop.len + 1 + (m - i.1)⦌))
    ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩
  have hleft : (K.ι ≫ g).app (op ⦋U.unop.len + 1 + (m - i.1)⦌)
      ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩ = L.map α_hom.op τ := by
    change g.app _ ((Δ[N] : SSet.{u}).map α_hom.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))) = _
    exact ConcreteCategory.congr_hom (g.naturality α_hom.op) _
  change L.map α_hom.op τ = (u.app U β).1
  rw [← hleft, h1]
  change tailOverSliceEval L σ i (SSet.horn.{u} R j) u α_hom _ = (u.app U β).1
  unfold tailOverSliceEval
  have hleft_ex : ∃ t : Fin (U.unop.len + 1 + (m - i.1) + 1), (simplexApply α_hom t).1 ≤ R := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
      joinMapLeft, simplexApply_simplexHom]
    have h0 : 0 ≤ U.unop.len := Nat.zero_le _
    simp only [h0, ↓reduceDIte]
    have := (simplexApply (SSet.stdSimplex.objEquiv β.1) ⟨0, Nat.zero_lt_succ _⟩).2; omega
  simp only [hleft_ex, ↓reduceDIte]
  set S_L := Finset.univ.filter (fun t : Fin (U.unop.len + 1 + (m - i.1) + 1) ↦ (simplexApply α_hom t).1 ≤ R)
  have hSL_ne : S_L.Nonempty := by
    rcases hleft_ex with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
  have hsMax_eq : (S_L.max' hSL_ne).1 = U.unop.len := by
    apply le_antisymm
    · have hmem := (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2
      by_contra hgt
      have hnot : ¬ ((S_L.max' hSL_ne).1 ≤ U.unop.len) := by omega
      rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
        joinMapLeft, simplexApply_simplexHom] at hmem
      simp only [hnot, ↓reduceDIte] at hmem; omega
    · exact Finset.le_max' S_L ⟨U.unop.len, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
          joinMapLeft, simplexApply_simplexHom]
        simp only [le_refl, ↓reduceDIte]
        have := (simplexApply (SSet.stdSimplex.objEquiv β.1) ⟨U.unop.len, Nat.lt_succ_self _⟩).2; omega⟩)
  cases U with
  | op U' =>
    cases U' with
    | mk len =>
      dsimp at hsMax_eq ⊢
      have hnat_u := ConcreteCategory.congr_hom
        (u.naturality (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌).op) β
      have hu_eq : (u.app (op ⦋(S_L.max' hSL_ne).1⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (simplexHom
            (fun t : Fin ((S_L.max' hSL_ne).1 + 1) ↦
              ⟨(simplexApply α_hom ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) (S_L.max' hSL_ne).2⟩).1, by
                have hle := simplexApply_mono α_hom
                  (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) (S_L.max' hSL_ne).2⟩ :
                    Fin (len + 1 + (m - i.1) + 1)) ≤ S_L.max' hSL_ne from
                    Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
                have hm := (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2
                omega⟩)
            (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α_hom (Fin.mk_le_mk.2 h)))),
           hK_horn ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩ (S_L.max' hSL_ne)
             (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2⟩).1 =
          L.map (joinMapLeft (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌) (m - i.1)).op
            (u.app (op ⦋len⦌) β).1 := by
        refine (congrArg (fun x ↦ (u.app (op ⦋(S_L.max' hSL_ne).1⦌) x).1) ?_).trans
          (congrArg Subtype.val hnat_u)
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
        apply Fin.ext
        change (simplexApply α_hom ⟨t.1, _⟩).1 =
          (simplexApply (eqToHom (by rw [hsMax_eq] : ⦋(S_L.max' hSL_ne).1⦌ = ⦋len⦌) ≫
            SSet.stdSimplex.objEquiv β.1) t).1
        rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
          joinMapLeft, simplexApply_simplexHom, simplexApply_comp]
        have hle : t.1 ≤ len := by omega
        simp only [hle, ↓reduceDIte]
        congr 1; apply congrArg (simplexApply (SSet.stdSimplex.objEquiv β.1))
        apply Fin.ext; exact (simplexApply_eqToHom hsMax_eq t).symm
      change L.map _ (u.app (op ⦋(S_L.max' hSL_ne).1⦌) _).1 = (u.app (op ⦋len⦌) β).1
      rw [hu_eq, sset_map_comp_apply, ← op_comp]
      have hid : (simplexHom
          (fun t ↦ if ht : t.1 ≤ (S_L.max' hSL_ne).1 then ⟨t.1, by omega⟩
            else ⟨(S_L.max' hSL_ne).1 + 1 + ((simplexApply α_hom t).1 - (R + 1)), by
              have := (simplexApply α_hom t).2; omega⟩)
          (fun t₁ t₂ h ↦ by
            by_cases h1 : t₁.1 ≤ (S_L.max' hSL_ne).1 <;> by_cases h2 : t₂.1 ≤ (S_L.max' hSL_ne).1
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
            · exfalso; exact h1 (le_trans h h2)
            · simp only [h1, h2, ↓reduceDIte]; have := simplexApply_mono α_hom h; exact Fin.mk_le_mk.2 (by omega)) :
          ⦋len + 1 + (m - i.1)⦌ ⟶ ⦋(S_L.max' hSL_ne).1 + 1 + (m - i.1)⦌) ≫
          joinMapLeft (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌) (m - i.1) = 𝟙 _ := by
        apply simplexHom_ext; intro t
        rw [simplexApply_comp, joinMapLeft, simplexApply_simplexHom, simplexApply_simplexHom,
          simplexApply_id]
        by_cases ht : t.1 ≤ (S_L.max' hSL_ne).1
        · simp only [ht, ↓reduceDIte]
          exact simplexApply_eqToHom hsMax_eq ⟨t.1, Nat.lt_succ_of_le ht⟩
        · have ht_len : ¬ (t.1 ≤ len) := by omega
          simp only [ht, ↓reduceDIte]
          have hnot : ¬ ((S_L.max' hSL_ne).1 + 1 + ((simplexApply α_hom t).1 - (R + 1)) ≤ (S_L.max' hSL_ne).1) := by omega
          simp only [hnot, ↓reduceDIte]
          have hαt : (simplexApply α_hom t).1 = R + 1 + (t.1 - (len + 1)) := by
            change (simplexApply (joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1)) t).1 = _
            rw [joinMapLeft, simplexApply_simplexHom]
            simp only [ht_len, ↓reduceDIte]; rfl
          change len + 1 + ((S_L.max' hSL_ne).1 + 1 + ((simplexApply α_hom t).1 - (R + 1)) - ((S_L.max' hSL_ne).1 + 1)) = t.1
          omega
      rw [hid, op_id, sset_map_id_apply]

/-!
## Section 2: Contractible Embeddings, Monotone Quasicategory Model, and `relSub`
-/

/-- Contractible simplicial set into which any `C : SSet.{u}` embeds monotonically. -/
private def contractibleEmbed (C : SSet.{u}) : SSet.{u} where
  obj U := ∀ (n : ℕ), (⦋n⦌ ⟶ U.unop) → Option (C _⦋n⦌)
  map {_U _V} φ := TypeCat.ofHom fun f n α ↦ f n (α ≫ φ.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext; intro f; funext n α
    change f n (α ≫ 𝟙 U.unop) = f n α; rw [Category.comp_id]
  map_comp {_U _V _W} φ ψ := by
    apply ConcreteCategory.hom_ext; intro f; funext n α
    change f n (α ≫ (ψ.unop ≫ φ.unop)) = f n ((α ≫ ψ.unop) ≫ φ.unop)
    rw [Category.assoc]

/-- Canonical monomorphism `C ⟶ contractibleEmbed C`. -/
private def contractibleEmbedIncl (C : SSet.{u}) : C ⟶ contractibleEmbed C where
  app U := TypeCat.ofHom fun x n α ↦ some (C.map α.op x)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; intro x; funext n α
    change some (C.map α.op (C.map φ x)) = some (C.map (α ≫ φ.unop).op x)
    rw [op_comp, ← sset_map_comp_apply]; rfl

private instance contractibleEmbedIncl_mono (C : SSet.{u}) : Mono (contractibleEmbedIncl C) := by
  have : ∀ U, Mono ((contractibleEmbedIncl C).app U) := fun U ↦ by
    rw [mono_iff_injective]
    intro x y hxy
    have h0 := congrFun (congrFun hxy U.unop.len) (𝟙 U.unop)
    change some (C.map (𝟙 U.unop).op x) = some (C.map (𝟙 U.unop).op y) at h0
    rw [op_id, sset_map_id_apply, sset_map_id_apply] at h0
    exact Option.some.inj h0
  exact NatTrans.mono_of_mono_app _

/-- Every monomorphism lifts against the unique map `contractibleEmbed C ⟶ Δ[0]`. -/
private lemma contractibleEmbed_hasLift_mono (C : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (f : A ⟶ contractibleEmbed C) :
    ∃ l : B ⟶ contractibleEmbed C, i ≫ l = f := by
  classical
  have hi_inj : ∀ U, Function.Injective (i.app U) := fun U ↦ by
    have : Mono (i.app U) := inferInstance
    exact (mono_iff_injective (i.app U)).1 inferInstance
  let l : B ⟶ contractibleEmbed C :=
    { app := fun U ↦ TypeCat.ofHom fun b n α ↦
        if h : ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map α.op b then
          f.app (op ⦋n⦌) h.choose n (𝟙 ⦋n⦌)
        else none
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro b; funext n α
        change (if h : ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map α.op (B.map φ b) then _ else none) =
          (if h : ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map (α ≫ φ.unop).op b then _ else none)
        have heq : B.map α.op (B.map φ b) = B.map (α ≫ φ.unop).op b := by
          rw [op_comp, ← sset_map_comp_apply]; rfl
        by_cases h : ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map (α ≫ φ.unop).op b
        · have h' : ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map α.op (B.map φ b) := by rwa [heq]
          rw [dite_eq_left h', dite_eq_left h]
          have hch : h'.choose = h.choose :=
            hi_inj (op ⦋n⦌) (h'.choose_spec.trans (heq.trans h.choose_spec.symm))
          rw [hch]
        · have h' : ¬ ∃ a : A _⦋n⦌, i.app (op ⦋n⦌) a = B.map α.op (B.map φ b) := by rwa [heq]
          rw [dite_eq_right h', dite_eq_right h] }
  refine ⟨l, ?_⟩
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a; funext n α
  change (if h : ∃ a' : A _⦋n⦌, i.app (op ⦋n⦌) a' = B.map α.op (i.app U a) then _ else none) =
    f.app U a n α
  have hex : ∃ a' : A _⦋n⦌, i.app (op ⦋n⦌) a' = B.map α.op (i.app U a) :=
    ⟨A.map α.op a, ConcreteCategory.congr_hom (i.naturality α.op) a⟩
  rw [dite_eq_left hex]
  have hch : hex.choose = A.map α.op a :=
    hi_inj (op ⦋n⦌) (hex.choose_spec.trans (ConcreteCategory.congr_hom (i.naturality α.op) a).symm)
  rw [hch]
  have hnat := ConcreteCategory.congr_hom (f.naturality α.op) a
  have h1 := congrFun (congrFun hnat n) (𝟙 ⦋n⦌)
  change f.app (op ⦋n⦌) (A.map α.op a) n (𝟙 ⦋n⦌) = f.app U a n (𝟙 ⦋n⦌ ≫ α) at h1
  rwa [Category.id_comp] at h1

/-- `contractibleEmbed C` is a quasicategory. -/
private instance contractibleEmbed_quasicategory (C : SSet.{u}) :
    SSet.Quasicategory (contractibleEmbed C) := by
  refine ⟨fun {r} j u _ _ ↦ ?_⟩
  obtain ⟨l, hl⟩ := contractibleEmbed_hasLift_mono C (SSet.horn.{u} (r + 2) j).ι u
  exact ⟨l, hl.symm⟩

/-- The product of two quasicategories is a quasicategory. -/
private instance prod_quasicategory (X Y : SSet.{u}) [SSet.Quasicategory X] [SSet.Quasicategory Y] :
    SSet.Quasicategory (X ⊗ Y) := by
  refine ⟨fun {r} j u hj0 hjr ↦ ?_⟩
  obtain ⟨l₁, hl₁⟩ := SSet.Quasicategory.hornFilling (S := X) hj0 hjr
    (u ≫ SemiCartesianMonoidalCategory.fst X Y)
  obtain ⟨l₂, hl₂⟩ := SSet.Quasicategory.hornFilling (S := Y) hj0 hjr
    (u ≫ SemiCartesianMonoidalCategory.snd X Y)
  let l : (Δ[r + 2] : SSet.{u}) ⟶ X ⊗ Y :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦ (l₁.app U σ, l₂.app U σ)
      naturality := fun {_U _V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Prod.ext
        · exact ConcreteCategory.congr_hom (l₁.naturality φ) σ
        · exact ConcreteCategory.congr_hom (l₂.naturality φ) σ }
  refine ⟨l, ?_⟩
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ; apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ U) σ
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ U) σ

/-- Second projection `contractibleEmbed C ⊗ D ⟶ D` is in `(monomorphisms SSet).rlp`. -/
private lemma snd_contractibleEmbed_mem_monoRLP (C D : SSet.{u}) :
    (monomorphisms SSet.{u}).rlp (SemiCartesianMonoidalCategory.snd (contractibleEmbed C) D) := by
  intro A B i hi
  have : Mono i := hi
  constructor
  intro u v sq
  obtain ⟨l₁, hl₁⟩ := contractibleEmbed_hasLift_mono C i
    (u ≫ SemiCartesianMonoidalCategory.fst (contractibleEmbed C) D)
  let l : B ⟶ contractibleEmbed C ⊗ D :=
    { app := fun U ↦ TypeCat.ofHom fun b ↦ (l₁.app U b, v.app U b)
      naturality := fun {_U _V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro b; apply Prod.ext
        · exact ConcreteCategory.congr_hom (l₁.naturality φ) b
        · exact ConcreteCategory.congr_hom (v.naturality φ) b }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a; apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ U) a
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) a).symm
  · rfl

/-- Helper: pairing two morphisms into a product `X ⊗ Y`. -/
private def ssetProdLift {Z X Y : SSet.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X ⊗ Y where
  app U := TypeCat.ofHom fun z ↦ (f.app U z, g.app U z)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; intro z; apply Prod.ext
    · exact ConcreteCategory.congr_hom (f.naturality φ) z
    · exact ConcreteCategory.congr_hom (g.naturality φ) z

private lemma ssetProdLift_fst {Z X Y : SSet.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    ssetProdLift f g ≫ SemiCartesianMonoidalCategory.fst X Y = f := rfl

private lemma ssetProdLift_snd {Z X Y : SSet.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    ssetProdLift f g ≫ SemiCartesianMonoidalCategory.snd X Y = g := rfl

/-- Inductive chain of quasicategories replacing `tailOverSlice L σ i` by a monotone family
of subcomplexes of a single ambient quasicategory. -/
private def tailChainObj (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    (k : ℕ) → k ≤ m → SSet.{u}
  | 0, _ => tailOverSlice L σ ⟨0, by omega⟩
  | k + 1, hk =>
      contractibleEmbed (tailChainObj L σ k (by omega)) ⊗ tailOverSlice L σ ⟨k + 1, by omega⟩

/-- Trivial fibration projection `tailChainObj L σ k hk ⟶ tailOverSlice L σ ⟨k, _⟩`. -/
private def tailChainProj (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    (k : ℕ) → (hk : k ≤ m) → tailChainObj L σ k hk ⟶ tailOverSlice L σ ⟨k, by omega⟩
  | 0, _ => 𝟙 _
  | _ + 1, _ => SemiCartesianMonoidalCategory.snd _ _

private lemma tailChainProj_mem_monoRLP (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    ∀ (k : ℕ) (hk : k ≤ m), (monomorphisms SSet.{u}).rlp (tailChainProj L σ k hk)
  | 0, _ => fun _ _ _ _ ↦ by dsimp [tailChainProj]; infer_instance
  | _ + 1, _ => snd_contractibleEmbed_mem_monoRLP _ _

private instance tailChainObj_quasicategory (L : SSet.{u}) [SSet.Quasicategory L]
    {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    ∀ (k : ℕ) (hk : k ≤ m), SSet.Quasicategory (tailChainObj L σ k hk)
  | 0, _ => inferInstanceAs (SSet.Quasicategory (tailOverSlice L σ ⟨0, by omega⟩))
  | k + 1, _ => by
      have : SSet.Quasicategory (tailChainObj L σ k (by omega)) :=
        tailChainObj_quasicategory L σ k (by omega)
      exact prod_quasicategory _ _

/-- Single step inclusion `tailChainObj L σ k ↪ tailChainObj L σ (k + 1)`. -/
private def tailChainStep (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (k : ℕ) (hk : k + 1 ≤ m) :
    tailChainObj L σ k (by omega) ⟶ tailChainObj L σ (k + 1) hk :=
  ssetProdLift
    (contractibleEmbedIncl (tailChainObj L σ k (by omega)))
    (tailChainProj L σ k (by omega) ≫
      tailOverSliceMap L σ (show (⟨k, by omega⟩ : Fin (m + 1)) ≤ ⟨k + 1, by omega⟩ from
        Fin.mk_le_mk.2 (Nat.le_succ k)))

private instance tailChainStep_mono (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (k : ℕ) (hk : k + 1 ≤ m) : Mono (tailChainStep L σ k hk) := by
  have hcomp : tailChainStep L σ k hk ≫ SemiCartesianMonoidalCategory.fst _ _ =
      contractibleEmbedIncl (tailChainObj L σ k (by omega)) := ssetProdLift_fst _ _
  have : Mono (tailChainStep L σ k hk ≫ SemiCartesianMonoidalCategory.fst _ _) := by
    rw [hcomp]; infer_instance
  exact mono_of_mono (tailChainStep L σ k hk) (SemiCartesianMonoidalCategory.fst _ _)

private lemma tailChainStep_proj (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (k : ℕ) (hk : k + 1 ≤ m) :
    tailChainStep L σ k hk ≫ tailChainProj L σ (k + 1) hk =
      tailChainProj L σ k (by omega) ≫
        tailOverSliceMap L σ (show (⟨k, by omega⟩ : Fin (m + 1)) ≤ ⟨k + 1, by omega⟩ from
          Fin.mk_le_mk.2 (Nat.le_succ k)) :=
  ssetProdLift_snd _ _

/-- Composed transition monomorphism `tailChainObj L σ a ↪ tailChainObj L σ b` for `a ≤ b ≤ m`. -/
private def tailChainTrans (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    ∀ {a b : ℕ} (_ : a ≤ b) (hb : b ≤ m),
      tailChainObj L σ a (by omega) ⟶ tailChainObj L σ b hb
  | a, b, hab, hb =>
      if h : a = b then
        eqToHom (by subst h; rfl)
      else
        match b, hab, hb, h with
        | 0, hab, _, h => absurd (Nat.eq_zero_of_le_zero hab) h
        | b' + 1, hab, hb, h =>
            tailChainTrans L σ (show a ≤ b' by omega) (by omega) ≫ tailChainStep L σ b' hb

private lemma tailChainTrans_refl (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (a : ℕ) (ha : a ≤ m) :
    tailChainTrans L σ (le_refl a) ha = 𝟙 _ := by
  unfold tailChainTrans; simp

private lemma tailChainTrans_succ (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ m) :
    tailChainTrans L σ (Nat.le_succ_of_le hab) hb =
      tailChainTrans L σ hab (by omega) ≫ tailChainStep L σ b hb := by
  conv_lhs => unfold tailChainTrans
  have hne : a ≠ b + 1 := by omega
  simp only [hne, ↓reduceDIte]

private lemma tailChainTrans_comp (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ m) :
    tailChainTrans L σ hab (by omega) ≫ tailChainTrans L σ hbc hc =
      tailChainTrans L σ (le_trans hab hbc) hc := by
  induction c generalizing b with
  | zero =>
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp [tailChainTrans_refl]
  | succ c' ih =>
      by_cases hbc' : b = c' + 1
      · subst hbc'
        rw [tailChainTrans_refl, Category.comp_id]
      · have hle : b ≤ c' := by omega
        rw [tailChainTrans_succ L σ hle hc, ← Category.assoc, ih hab hle (by omega),
          tailChainTrans_succ L σ (le_trans hab hle) hc]

private instance tailChainTrans_mono (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : Mono (tailChainTrans L σ hab hb) := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rw [tailChainTrans_refl]; infer_instance
  | succ b' ih =>
      by_cases h : a = b' + 1
      · subst h; rw [tailChainTrans_refl]; infer_instance
      · rw [tailChainTrans_succ L σ (show a ≤ b' by omega) hb]
        have := ih (show a ≤ b' by omega) (by omega)
        exact mono_comp _ _

private lemma tailChainTrans_proj (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    tailChainTrans L σ hab hb ≫ tailChainProj L σ b hb =
      tailChainProj L σ a (by omega) ≫
        tailOverSliceMap L σ (show (⟨a, by omega⟩ : Fin (m + 1)) ≤ ⟨b, by omega⟩ from
          Fin.mk_le_mk.2 hab) := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rw [tailChainTrans_refl, Category.id_comp, tailOverSliceMap_id, Category.comp_id]
  | succ b' ih =>
      by_cases h : a = b' + 1
      · subst h; rw [tailChainTrans_refl, Category.id_comp, tailOverSliceMap_id, Category.comp_id]
      · have hle : a ≤ b' := by omega
        rw [tailChainTrans_succ L σ hle hb, Category.assoc, tailChainStep_proj, ← Category.assoc,
          ih hle (by omega), Category.assoc, tailOverSliceMap_comp]

/-- The ambient quasicategory `X = tailChainObj L σ m` for the monotone model over `Δ[m]`. -/
private abbrev tailChainAmbient (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) : SSet.{u} :=
  tailChainObj L σ m le_rfl

/-- The monotone family of subcomplexes `A i = range (tailChainObj L σ i ↪ tailChainAmbient L σ)`. -/
private def tailChainSub (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) : SSet.Subcomplex (tailChainAmbient L σ) :=
  SSet.Subcomplex.range (tailChainTrans L σ (Nat.le_of_lt_succ i.2) le_rfl)

private lemma tailChainSub_mono (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    Monotone (tailChainSub L σ) := by
  intro i j hij U x hx
  rcases hx with ⟨y, rfl⟩
  refine ⟨(tailChainTrans L σ hij (Nat.le_of_lt_succ j.2)).app U y, ?_⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (tailChainTrans_comp L σ hij (Nat.le_of_lt_succ j.2) le_rfl) U) y
  exact h

/-- Canonical isomorphism `tailChainObj L σ i.1 _ ≅ (tailChainSub L σ i : SSet.{u})`. -/
private noncomputable def tailChainSubIso (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) :
    tailChainObj L σ i.1 (Nat.le_of_lt_succ i.2) ≅ (tailChainSub L σ i : SSet.{u}) :=
  let f := tailChainTrans L σ (Nat.le_of_lt_succ i.2) le_rfl
  have hf_inj : ∀ U, Function.Injective (f.app U) := fun U ↦ by
    have : Mono (f.app U) := inferInstance
    exact (mono_iff_injective (f.app U)).1 inferInstance
  { hom :=
      { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨f.app U x, ⟨x, rfl⟩⟩
        naturality := fun {_U _V} φ ↦ by
          apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
          exact ConcreteCategory.congr_hom (f.naturality φ) x }
    inv :=
      { app := fun U ↦ TypeCat.ofHom fun y ↦ y.2.choose
        naturality := fun {_U _V} φ ↦ by
          apply ConcreteCategory.hom_ext; intro y
          apply hf_inj
          change f.app _ (((tailChainSub L σ i).map φ y.2).choose) =
            f.app _ ((tailChainObj L σ i.1 (Nat.le_of_lt_succ i.2)).map φ y.2.choose)
          have h1 : f.app _ (y.2.choose) = y.1 := y.2.choose_spec
          have h2 : f.app _ (((tailChainSub L σ i).map φ y.2).choose) =
              (tailChainAmbient L σ).map φ y.1 := ((tailChainSub L σ i).map φ y.2).choose_spec
          rw [h2]
          calc (tailChainAmbient L σ).map φ y.1
              = (tailChainAmbient L σ).map φ (f.app _ y.2.choose) := by rw [h1]
            _ = f.app _ ((tailChainObj L σ i.1 (Nat.le_of_lt_succ i.2)).map φ y.2.choose) :=
                (ConcreteCategory.congr_hom (f.naturality φ) y.2.choose).symm }
    hom_inv_id := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      exact hf_inj U (Exists.choose_spec (⟨x, rfl⟩ : ∃ a, f.app U a = f.app U x))
    inv_hom_id := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
      apply Subtype.ext; exact y.2.choose_spec }

private instance tailChainSub_quasicategory (L : SSet.{u}) [SSet.Quasicategory L]
    {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) (i : Fin (m + 1)) :
    SSet.Quasicategory (tailChainSub L σ i : SSet.{u}) := by
  refine ⟨fun {r} j u hj0 hjr ↦ ?_⟩
  obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling
    (S := tailChainObj L σ i.1 (Nat.le_of_lt_succ i.2)) hj0 hjr (u ≫ (tailChainSubIso L σ i).inv)
  refine ⟨l ≫ (tailChainSubIso L σ i).hom, ?_⟩
  rw [← Category.assoc, ← hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Trivial fibration `(tailChainSub L σ i : SSet.{u}) ⟶ tailOverSlice L σ i`. -/
private noncomputable def tailChainSubProj (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) :
    (tailChainSub L σ i : SSet.{u}) ⟶ tailOverSlice L σ i :=
  (tailChainSubIso L σ i).inv ≫ tailChainProj L σ i.1 (Nat.le_of_lt_succ i.2)

private lemma tailChainSubProj_mem_monoRLP (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) :
    (monomorphisms SSet.{u}).rlp (tailChainSubProj L σ i) := by
  intro A B f hf
  have : HasLiftingProperty f (tailChainSubIso L σ i).inv := inferInstance
  have : HasLiftingProperty f (tailChainProj L σ i.1 (Nat.le_of_lt_succ i.2)) :=
    tailChainProj_mem_monoRLP L σ i.1 (Nat.le_of_lt_succ i.2) f hf
  unfold tailChainSubProj
  exact inferInstance

private lemma tailChainSubProj_comm (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    SSet.Subcomplex.homOfLE (tailChainSub_mono L σ hij) ≫ tailChainSubProj L σ j =
      tailChainSubProj L σ i ≫ tailOverSliceMap L σ hij := by
  rw [← Iso.cancel_iso_hom_left (tailChainSubIso L σ i)]
  unfold tailChainSubProj
  have hfac : (tailChainSubIso L σ i).hom ≫ SSet.Subcomplex.homOfLE (tailChainSub_mono L σ hij) =
      tailChainTrans L σ hij (Nat.le_of_lt_succ j.2) ≫ (tailChainSubIso L σ j).hom := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (tailChainTrans_comp L σ hij (Nat.le_of_lt_succ j.2) le_rfl) U) x).symm
  rw [← Category.assoc, ← Category.assoc, hfac, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, Iso.hom_inv_id_assoc]
  exact tailChainTrans_proj L σ hij (Nat.le_of_lt_succ j.2)

/-- Relative subcomplex `relSub A ⊆ Δ[n] ⊗ X` associated to a family of subcomplexes
`A : Fin (n + 1) → SSet.Subcomplex X`. -/
private def relSub {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
      ∀ (i : Fin (n + 1)) {V : SimplexCategoryᵒᵖ} (φ : U ⟶ V),
        (∀ t : Fin (V.unop.len + 1),
          (SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map φ p.1)).toOrderHom t ≤ i) →
        X.map φ p.2 ∈ (A i).obj V }
  map {U V} φ p hp := by
    intro i W ψ hψ
    change X.map ψ (X.map φ p.2) ∈ (A i).obj W
    rw [sset_map_comp_apply]
    refine hp i (φ ≫ ψ) (fun t ↦ ?_)
    have h1 : (Δ[n] : SSet.{u}).map (φ ≫ ψ) p.1 =
        (Δ[n] : SSet.{u}).map ψ ((Δ[n] : SSet.{u}).map φ p.1) := (sset_map_comp_apply φ ψ p.1).symm
    rw [h1]; exact hψ t

/-- The projection `relSub A ⟶ Δ[n]`. -/
private abbrev relSubProj {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X) :
    (relSub A : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) :=
  (relSub A).ι ≫ SemiCartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) X

/-- If `A : Fin (n + 1) → SSet.Subcomplex X` is monotone and every `A i` is a quasicategory,
then `relSubProj A : relSub A ⟶ Δ[n]` is an `SSet.InnerFibration`. -/
private lemma relSubProj_innerFibration {n : ℕ} {X : SSet.{u}}
    (A : Fin (n + 1) → SSet.Subcomplex X) (hA_mono : Monotone A)
    (hQCat : ∀ i : Fin (n + 1), SSet.Quasicategory (A i : SSet.{u})) :
    SSet.InnerFibration (relSubProj A) := by
  rw [SSet.innerFibration_iff]
  intro K L m hm
  cases hm with
  | @intro d r hr0 hrd =>
  constructor
  intro u v sq
  let α : ⦋d + 2⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v)
  have hv : v = SSet.stdSimplex.map α := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro t; rfl
  let iTop : Fin (n + 1) := α.toOrderHom (Fin.last (d + 2))
  have hu_in_top : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Λ[d + 2, r] : SSet.{u}).obj U),
      (u.app U σ).1.2 ∈ (A iTop).obj U := by
    intro U σ
    have hq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) σ
    have h1 : (u.app U σ).1.1 = v.app U σ.1 := hq
    have hmem := (u.app U σ).2 iTop (𝟙 U) (fun t ↦ by
      rw [sset_map_id_apply, h1, hv]
      exact α.toOrderHom.monotone (Fin.le_last _))
    rwa [sset_map_id_apply] at hmem
  let uTop : (Λ[d + 2, r] : SSet.{u}) ⟶ (A iTop : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦ ⟨(u.app U σ).1.2, hu_in_top σ⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
        exact congrArg (fun p : (relSub A).obj V ↦ p.1.2)
          (ConcreteCategory.congr_hom (u.naturality φ) σ) }
  have := hQCat iTop
  obtain ⟨lTop, hlTop⟩ := SSet.Quasicategory.hornFilling (S := (A iTop : SSet.{u})) hr0 hrd uTop
  have hl_mem : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[d + 2] : SSet.{u}).obj U),
      (v.app U σ, (lTop.app U σ).1) ∈ (relSub A).obj U := by
    intro U σ i V φ hφ
    by_cases hi : iTop ≤ i
    · exact hA_mono hi V ((A iTop).map φ (lTop.app U σ).2)
    · have hlt : i < iTop := lt_of_not_ge hi
      let τ : (Δ[d + 2] : SSet.{u}).obj V := (Δ[d + 2] : SSet.{u}).map φ σ
      have hτ_horn : τ ∈ (SSet.horn.{u} (d + 2) r).obj V := by
        apply (SSet.mem_horn_iff_notMem_range τ r).2
        refine ⟨Fin.last (d + 2), ne_of_gt hrd, ?_⟩
        rintro ⟨t, ht⟩
        have hle := hφ t
        have hmap : (Δ[n] : SSet.{u}).map φ (v.app U σ) = v.app V τ :=
          (ConcreteCategory.congr_hom (v.naturality φ) σ).symm
        rw [hmap, hv] at hle
        change α.toOrderHom ((SSet.stdSimplex.objEquiv τ).toOrderHom t) ≤ i at hle
        have hlast : (SSet.stdSimplex.objEquiv τ).toOrderHom t = Fin.last (d + 2) := ht
        rw [hlast] at hle
        exact not_lt_of_ge hle hlt
      have hnat_l : X.map φ (lTop.app U σ).1 = (lTop.app V τ).1 := by
        have h : (A iTop : SSet.{u}).map φ (lTop.app U σ) = lTop.app V τ :=
          (ConcreteCategory.congr_hom (lTop.naturality φ) σ).symm
        exact congrArg Subtype.val h
      have hfac := congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app hlTop.symm V) ⟨τ, hτ_horn⟩)
      rw [hnat_l, show (lTop.app V τ).1 = (u.app V ⟨τ, hτ_horn⟩).1.2 from hfac]
      have hmem_u := (u.app V ⟨τ, hτ_horn⟩).2 i (𝟙 V) (fun t ↦ by
        rw [sset_map_id_apply]
        have hq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w V) ⟨τ, hτ_horn⟩
        have h1 : (u.app V ⟨τ, hτ_horn⟩).1.1 = v.app V τ := hq
        rw [h1]
        have hmap : (Δ[n] : SSet.{u}).map φ (v.app U σ) = v.app V τ :=
          (ConcreteCategory.congr_hom (v.naturality φ) σ).symm
        rw [← hmap]; exact hφ t)
      rwa [sset_map_id_apply] at hmem_u
  let l : (Δ[d + 2] : SSet.{u}) ⟶ (relSub A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦ ⟨(v.app U σ, (lTop.app U σ).1), hl_mem σ⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom (v.naturality φ) σ
        · exact congrArg Subtype.val (ConcreteCategory.congr_hom (lTop.naturality φ) σ) }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
    apply Subtype.ext; apply Prod.ext
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) σ).symm
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hlTop.symm U) σ)
  · rfl
/-- Vertex over-slice `L_{/y}`: `a`-simplices are `(a + 1)`-simplices of `L` with last vertex `y`. -/
private def vertexOverSlice (L : SSet.{u}) (y : L _⦋0⦌) : SSet.{u} where
  obj U :=
    { τ : L _⦋U.unop.len + 1 + 0⦌ // L.map (rightIncl U.unop.len 0).op τ = y }
  map {U V} φ := TypeCat.ofHom fun τ ↦
    ⟨L.map (joinMapLeft φ.unop 0).op τ.1, by
      rw [sset_map_comp_apply, ← op_comp, rightIncl_comp_joinMapLeft]
      exact τ.2⟩
  map_id U := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map (joinMapLeft (𝟙 U.unop) 0).op τ.1 = τ.1
    rw [joinMapLeft_id, op_id, sset_map_id_apply]
  map_comp {U V W} φ ψ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map (joinMapLeft (ψ.unop ≫ φ.unop) 0).op τ.1 =
      L.map (joinMapLeft ψ.unop 0).op (L.map (joinMapLeft φ.unop 0).op τ.1)
    rw [joinMapLeft_comp, op_comp, ← sset_map_comp_apply]

/-- The `i`-th vertex of `σ : Δ[m] ⟶ L`. -/
private def simplexVertex {L : SSet.{u}} {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) (i : Fin (m + 1)) :
    L _⦋0⦌ :=
  σ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (simplexHom (fun _ ↦ i) (fun _ _ _ ↦ le_rfl)))

/-- Forgetful map `tailOverSlice L σ i ⟶ vertexOverSlice L (simplexVertex σ i)`. -/
private def tailOverSliceToVertex (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (i : Fin (m + 1)) :
    tailOverSlice L σ i ⟶ vertexOverSlice L (simplexVertex σ i) where
  app U := TypeCat.ofHom fun τ ↦
    let inc : ⦋U.unop.len + 1 + 0⦌ ⟶ ⦋U.unop.len + 1 + (m - i.1)⦌ :=
      simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)
    ⟨L.map inc.op τ.1, by
      let z0 : ⦋0⦌ ⟶ ⦋m - i.1⦌ := simplexHom (fun _ ↦ ⟨0, by omega⟩) (fun _ _ _ ↦ le_rfl)
      have hcomm : rightIncl U.unop.len 0 ≫ inc = z0 ≫ rightIncl U.unop.len (m - i.1) := by
        apply simplexHom_ext; intro t
        dsimp only [inc, z0]
        rw [simplexApply_comp, simplexApply_comp, rightIncl, rightIncl,
          simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom,
          simplexApply_simplexHom]; dsimp; omega
      rw [sset_map_comp_apply, ← op_comp, hcomm, op_comp, ← sset_map_comp_apply, τ.2]
      have hnat := ConcreteCategory.congr_hom (σ.naturality z0.op).symm
        (SSet.stdSimplex.objEquiv.symm (tailIncl m i))
      refine hnat.trans (congrArg (σ.app (op ⦋0⦌)) ?_)
      change (Δ[m] : SSet.{u}).map z0.op _ = _
      rw [stdSimplex_map_objEquiv_symm]; congr 1
      ⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change L.map _ (L.map (joinMapLeft φ.unop (m - i.1)).op τ.1) =
      L.map (joinMapLeft φ.unop 0).op (L.map _ τ.1)
    rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
    congr 2; apply congrArg L.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
    rw [simplexApply_comp, simplexApply_comp, joinMapLeft, joinMapLeft,
      simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom,
      simplexApply_simplexHom]
    by_cases ht : t.1 ≤ V.unop.len
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]

/-- For every `i : Fin (m + 1)`, the forgetful map `tailOverSlice L σ i ⟶ vertexOverSlice L (σ(i))`
has the right lifting property against all monomorphisms. -/
private lemma tailOverSliceToVertex_mem_monoRLP (L : SSet.{u}) [SSet.Quasicategory L]
    {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) (i : Fin (m + 1)) :
    (monomorphisms SSet.{u}).rlp (tailOverSliceToVertex L σ i) := by
  classical
  apply markedRestricted_mem_monomorphisms_rlp
  intro r
  constructor
  intro u v sq
  by_cases him : i.1 = m
  · have hzero : m - i.1 = 0 := by omega
    let fIso : vertexOverSlice L (simplexVertex σ i) ⟶ tailOverSlice L σ i :=
      { app := fun U ↦ TypeCat.ofHom fun τ ↦
          let eHom : ⦋U.unop.len + 1 + (m - i.1)⦌ ⟶ ⦋U.unop.len + 1 + 0⦌ :=
            simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)
          ⟨L.map eHom.op τ.1, by
            let e0 : ⦋m - i.1⦌ ⟶ ⦋0⦌ := simplexHom (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)
            have h1 : rightIncl U.unop.len (m - i.1) ≫ eHom = e0 ≫ rightIncl U.unop.len 0 := by
              apply simplexHom_ext; intro t
              dsimp only [eHom, e0]
              rw [simplexApply_comp, simplexApply_comp, rightIncl, rightIncl,
                simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom,
                simplexApply_simplexHom]; dsimp; omega
            rw [sset_map_comp_apply, ← op_comp, h1, op_comp, ← sset_map_comp_apply, τ.2]
            have h2 := ConcreteCategory.congr_hom (σ.naturality e0.op).symm
              (SSet.stdSimplex.objEquiv.symm (simplexHom (fun _ ↦ i) (fun _ _ _ ↦ le_rfl)))
            refine h2.trans (congrArg (σ.app (op ⦋m - i.1⦌)) ?_)
            change (Δ[m] : SSet.{u}).map e0.op _ = _
            rw [stdSimplex_map_objEquiv_symm]; congr 1
            apply simplexHom_ext; intro t
            dsimp only [e0]
            rw [simplexApply_comp, tailIncl, simplexApply_simplexHom, simplexApply_simplexHom]
            dsimp; omega⟩
        naturality := fun {U V} φ ↦ by
          apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
          change L.map _ (L.map (joinMapLeft φ.unop 0).op τ.1) =
            L.map (joinMapLeft φ.unop (m - i.1)).op (L.map _ τ.1)
          rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
          congr 2; apply congrArg L.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, joinMapLeft, joinMapLeft,
            simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom,
            simplexApply_simplexHom]
          by_cases ht : t.1 ≤ V.unop.len
          · simp only [ht, ↓reduceDIte]
          · simp only [ht, ↓reduceDIte] }
    refine ⟨⟨{ l := v ≫ fIso, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
      have hsq : ((tailOverSliceToVertex L σ i).app U (u.app U x)).1 = (v.app U x.1).1 :=
        congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) x)
      change L.map _ (v.app U x.1).1 = (u.app U x).1
      rw [← hsq]
      change L.map _ (L.map _ (u.app U x).1) = (u.app U x).1
      rw [sset_map_comp_apply, ← op_comp]
      have hid : (simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h) :
            ⦋U.unop.len + 1 + (m - i.1)⦌ ⟶ ⦋U.unop.len + 1 + 0⦌) ≫
          (simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h) :
            ⦋U.unop.len + 1 + 0⦌ ⟶ ⦋U.unop.len + 1 + (m - i.1)⦌) = 𝟙 _ := by
        apply simplexHom_ext; intro t; rfl
      rw [hid, op_id, sset_map_id_apply]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
      change L.map _ (L.map _ (v.app U x).1) = (v.app U x).1
      rw [sset_map_comp_apply, ← op_comp]
      have hid : (simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h) :
            ⦋U.unop.len + 1 + 0⦌ ⟶ ⦋U.unop.len + 1 + (m - i.1)⦌) ≫
          (simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h) :
            ⦋U.unop.len + 1 + (m - i.1)⦌ ⟶ ⦋U.unop.len + 1 + 0⦌) = 𝟙 _ := by
        apply simplexHom_ext; intro t; rfl
      rw [hid, op_id, sset_map_id_apply]
  · have him_lt : i.1 < m := by omega
    let N : ℕ := r + 1 + (m - i.1)
    let v₀ : Fin (N + 1) := ⟨r + 1, by omega⟩
    let P : Finset (Fin (N + 1)) → Prop := fun S ↦
      (∀ t : Fin (r + 1), (⟨t.1, by omega⟩ : Fin (N + 1)) ∈ S) ∧
      (∃ w : Fin (N + 1), w ∈ S ∧ v₀ < w)
    have hP_up : ∀ {S T : Finset (Fin (N + 1))}, S ⊆ T → P S → P T := by
      rintro S T hsub ⟨h1, w, hwS, hwgt⟩; exact ⟨fun t ↦ hsub (h1 t), w, hsub hwS, hwgt⟩
    have hP_lo : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ a ∈ S, a < v₀ := by
      rintro S ⟨h1, _⟩; exact ⟨⟨0, by omega⟩, h1 0, by change 0 < r + 1; omega⟩
    have hP_hi : ∀ {S : Finset (Fin (N + 1))}, P S → ∃ b ∈ S, v₀ < b := by
      rintro S ⟨_, w, hwS, hwgt⟩; exact ⟨w, hwS, hwgt⟩
    have hP_v : ∀ {S : Finset (Fin (N + 1))}, P S ↔ P (insert v₀ S) := by
      intro S; constructor
      · exact hP_up (Finset.subset_insert _ _)
      · rintro ⟨h1, w, hw, hwgt⟩
        refine ⟨fun t ↦ ?_, w, ?_, hwgt⟩
        · rcases Finset.mem_insert.1 (h1 t) with heq | hmem
          · exfalso; have := congrArg Fin.val heq; dsimp [v₀] at this; omega
          · exact hmem
        · rcases Finset.mem_insert.1 hw with rfl | hmem
          · exact absurd hwgt (lt_irrefl _)
          · exact hmem
    let K : SSet.Subcomplex (Δ[N] : SSet.{u}) :=
      { obj := fun U ↦ { α : (Δ[N] : SSet.{u}).obj U |
          ¬ P (Finset.univ.image (fun t ↦ (SSet.stdSimplex.objEquiv α).toOrderHom t)) }
        map := fun {_U _V} φ α hα hP ↦ hα (hP_up (by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨t, _, rfl⟩
          exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩) hP) }
    have hK_anod : SSet.innerAnodyneExtensions K.ι :=
      finsetPairing_innerAnodyne v₀ P hP_up hP_lo hP_hi hP_v
    let vTop : L _⦋r + 1 + 0⦌ := (SSet.yonedaEquiv v).1
    have hvTop_vert : L.map (rightIncl r 0).op vTop = simplexVertex σ i := (SSet.yonedaEquiv v).2
    have hK_bd : ∀ {U : SimplexCategoryᵒᵖ} (α : K.obj U)
        (hhi : ∃ t : Fin (U.unop.len + 1), r + 1 < (simplexApply (SSet.stdSimplex.objEquiv α.1) t).1)
        (sMax : Fin (U.unop.len + 1))
        (hsMax : (simplexApply (SSet.stdSimplex.objEquiv α.1) sMax).1 ≤ r),
        SSet.stdSimplex.objEquiv.symm
          (simplexHom
            (fun t : Fin (sMax.1 + 1) ↦ ⟨(simplexApply (SSet.stdSimplex.objEquiv α.1) ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩).1, by
              have hle := simplexApply_mono (SSet.stdSimplex.objEquiv α.1)
                (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sMax.2⟩ : Fin (U.unop.len + 1)) ≤ sMax from Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
              omega⟩)
            (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono (SSet.stdSimplex.objEquiv α.1) (Fin.mk_le_mk.2 h)))) ∈
          (SSet.boundary.{u} r).obj (op ⦋sMax.1⦌) := by
      intro U α hhi sMax _
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra hnot
      push Not at hnot
      apply α.2
      refine ⟨fun t ↦ ?_, ?_⟩
      · rcases hnot t with ⟨s, hs⟩
        have hs_val : (simplexApply (SSet.stdSimplex.objEquiv α.1) ⟨s.1, lt_of_le_of_lt (Nat.le_of_lt_succ s.2) sMax.2⟩).1 = t.1 :=
          congrArg Fin.val hs
        exact Finset.mem_image.2 ⟨⟨s.1, lt_of_le_of_lt (Nat.le_of_lt_succ s.2) sMax.2⟩, Finset.mem_univ _, Fin.ext hs_val⟩
      · rcases hhi with ⟨t, ht⟩
        exact ⟨simplexApply (SSet.stdSimplex.objEquiv α.1) t,
          Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
    let evalB : ∀ {U : SimplexCategoryᵒᵖ} (α : K.obj U), L.obj U := fun {U} α ↦
      if hhi : ∃ t : Fin (U.unop.len + 1), r + 1 < (simplexApply (SSet.stdSimplex.objEquiv α.1) t).1 then
        tailOverSliceEval L σ i (SSet.boundary.{u} r) u (SSet.stdSimplex.objEquiv α.1) (hK_bd α hhi)
      else
        let η_hom : U.unop ⟶ ⦋r + 1 + 0⦌ :=
          simplexHom
            (fun t ↦ ⟨(simplexApply (SSet.stdSimplex.objEquiv α.1) t).1, by
              have hle : (simplexApply (SSet.stdSimplex.objEquiv α.1) t).1 ≤ r + 1 :=
                le_of_not_gt (fun h ↦ hhi ⟨t, h⟩)
              omega⟩)
            (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono (SSet.stdSimplex.objEquiv α.1) h))
        L.map η_hom.op vTop
    let fK : (K : SSet.{u}) ⟶ L :=
      { app := fun U ↦ TypeCat.ofHom (evalB (U := U))
        naturality := fun U V φ ↦ by
          apply ConcreteCategory.hom_ext; intro α
          change evalB ((K : SSet.{u}).map φ α) = L.map φ (evalB α)
          dsimp only [evalB]
          set α_hom : U.unop ⟶ ⦋N⦌ := SSet.stdSimplex.objEquiv α.1
          have hφα_eq : SSet.stdSimplex.objEquiv (((K : SSet.{u}).map φ α).1) = φ.unop ≫ α_hom := rfl
          by_cases hhiV : ∃ t : Fin (V.unop.len + 1), r + 1 < (simplexApply (φ.unop ≫ α_hom) t).1
          · have hhiU : ∃ t : Fin (U.unop.len + 1), r + 1 < (simplexApply α_hom t).1 := by
              rcases hhiV with ⟨t, ht⟩; exact ⟨simplexApply φ.unop t, ht⟩
            have hhiV' : ∃ t : Fin (V.unop.len + 1),
                r + 1 < (simplexApply (SSet.stdSimplex.objEquiv (((K : SSet.{u}).map φ α).1)) t).1 := hhiV
            rw [dite_eq_left hhiV', dite_eq_left hhiU]
            exact tailOverSliceEval_naturality L σ i (SSet.boundary.{u} r) u φ.unop α_hom
              (hK_bd α hhiU) (hK_bd ((K : SSet.{u}).map φ α) hhiV')
          · have hhiV' : ¬ ∃ t : Fin (V.unop.len + 1),
                r + 1 < (simplexApply (SSet.stdSimplex.objEquiv (((K : SSet.{u}).map φ α).1)) t).1 := hhiV
            rw [dite_eq_right hhiV']
            by_cases hhiU : ∃ t : Fin (U.unop.len + 1), r + 1 < (simplexApply α_hom t).1
            · rw [dite_eq_left hhiU]
              unfold tailOverSliceEval
              by_cases hleftU : ∃ t : Fin (U.unop.len + 1), (simplexApply α_hom t).1 ≤ r
              · rw [dite_eq_left hleftU]
                set S_U : Finset (Fin (U.unop.len + 1)) := Finset.univ.filter (fun t ↦ (simplexApply α_hom t).1 ≤ r)
                have hSU_ne : S_U.Nonempty := by
                  rcases hleftU with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
                set sU := S_U.max' hSU_ne
                have hsU_le : (simplexApply α_hom sU).1 ≤ r := (Finset.mem_filter.1 (Finset.max'_mem _ hSU_ne)).2
                let β_hom : ⦋sU.1⦌ ⟶ ⦋r⦌ :=
                  simplexHom
                    (fun t : Fin (sU.1 + 1) ↦ ⟨(simplexApply α_hom ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sU.2⟩).1, by
                      have hle := simplexApply_mono α_hom (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) sU.2⟩ : Fin (U.unop.len + 1)) ≤ sU from
                        Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
                      omega⟩)
                    (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono α_hom (Fin.mk_le_mk.2 h)))
                have hsq_u := congrArg Subtype.val
                  (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋sU.1⦌))
                    ⟨SSet.stdSimplex.objEquiv.symm β_hom, hK_bd α hhiU sU hsU_le⟩)
                have hv_beta : (v.app (op ⦋sU.1⦌) (SSet.stdSimplex.objEquiv.symm β_hom)).1 =
                    L.map (joinMapLeft β_hom 0).op vTop :=
                  congrArg Subtype.val (ConcreteCategory.congr_hom (v.naturality β_hom.op)
                    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌)))
                let η_V : V.unop ⟶ ⦋sU.1 + 1 + 0⦌ :=
                  simplexHom
                    (fun t ↦ if ht : (simplexApply φ.unop t).1 ≤ sU.1 then ⟨(simplexApply φ.unop t).1, by omega⟩
                      else ⟨sU.1 + 1, by omega⟩)
                    (fun t₁ t₂ h ↦ by
                      have hmono := simplexApply_mono φ.unop h
                      by_cases h1 : (simplexApply φ.unop t₁).1 ≤ sU.1 <;>
                      by_cases h2 : (simplexApply φ.unop t₂).1 ≤ sU.1
                      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 hmono
                      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
                      · exfalso; exact h1 (le_trans hmono h2)
                      · simp only [h1, h2, ↓reduceDIte]; exact le_rfl)
                have hfac1 : φ.unop ≫ (simplexHom
                    (fun t ↦ if ht : t.1 ≤ sU.1 then ⟨t.1, by omega⟩
                      else ⟨sU.1 + 1 + ((simplexApply α_hom t).1 - (r + 1)), by
                        have := (simplexApply α_hom t).2; omega⟩)
                    (fun t₁ t₂ h ↦ by
                      by_cases h1 : t₁.1 ≤ sU.1 <;> by_cases h2 : t₂.1 ≤ sU.1
                      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
                      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
                      · exfalso; exact h1 (le_trans h h2)
                      · simp only [h1, h2, ↓reduceDIte]; have := simplexApply_mono α_hom h; exact Fin.mk_le_mk.2 (by omega)) :
                    U.unop ⟶ ⦋sU.1 + 1 + (m - i.1)⦌) =
                    η_V ≫ (simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h) :
                      ⦋sU.1 + 1 + 0⦌ ⟶ ⦋sU.1 + 1 + (m - i.1)⦌) := by
                  apply simplexHom_ext; intro t
                  dsimp only [η_V]
                  rw [simplexApply_comp, simplexApply_comp,
                    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
                  by_cases ht : (simplexApply φ.unop t).1 ≤ sU.1
                  · simp only [ht, ↓reduceDIte]
                  · simp only [ht, ↓reduceDIte]
                    have hle : (simplexApply (φ.unop ≫ α_hom) t).1 ≤ r + 1 :=
                      le_of_not_gt (fun h ↦ hhiV ⟨t, h⟩)
                    have hge : r < (simplexApply (φ.unop ≫ α_hom) t).1 := by
                      by_contra hle'
                      exact ht (Finset.le_max' S_U (simplexApply φ.unop t)
                        (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt hle'⟩))
                    change sU.1 + 1 + ((simplexApply (φ.unop ≫ α_hom) t).1 - (r + 1)) = sU.1 + 1
                    omega
                rw [sset_map_comp_apply]
                change L.map _ vTop = L.map (_ ≫ φ.unop.op) _
                rw [← op_comp, hfac1, op_comp, ← sset_map_comp_apply]
                change L.map _ vTop = L.map η_V.op ((u ≫ tailOverSliceToVertex L σ i).app (op ⦋sU.1⦌)
                  ⟨SSet.stdSimplex.objEquiv.symm β_hom, hK_bd α hhiU sU hsU_le⟩).1
                rw [hsq_u]
                change L.map _ vTop = L.map η_V.op (v.app (op ⦋sU.1⦌) (SSet.stdSimplex.objEquiv.symm β_hom)).1
                rw [hv_beta, sset_map_comp_apply, ← op_comp]
                congr 2; apply congrArg L.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
                dsimp only [η_V, β_hom]
                rw [simplexApply_comp, joinMapLeft,
                  simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
                by_cases ht : (simplexApply φ.unop t).1 ≤ sU.1
                · simp only [ht, ↓reduceDIte, simplexApply_simplexHom]; rfl
                · have hnot : ¬ (sU.1 + 1 ≤ sU.1) := by omega
                  simp only [ht, ↓reduceDIte, hnot]
                  have hle : (simplexApply (φ.unop ≫ α_hom) t).1 ≤ r + 1 := le_of_not_gt (fun h ↦ hhiV ⟨t, h⟩)
                  have hge : r < (simplexApply (φ.unop ≫ α_hom) t).1 := by
                    by_contra hle'
                    exact ht (Finset.le_max' S_U (simplexApply φ.unop t)
                      (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt hle'⟩))
                  change (simplexApply (φ.unop ≫ α_hom) t).1 = r + 1 + (sU.1 + 1 - (sU.1 + 1))
                  omega
              · rw [dite_eq_right hleftU]
                have hg_eq : ∀ t : Fin (V.unop.len + 1), (simplexApply (φ.unop ≫ α_hom) t).1 = r + 1 := by
                  intro t
                  have hle : (simplexApply (φ.unop ≫ α_hom) t).1 ≤ r + 1 := le_of_not_gt (fun h ↦ hhiV ⟨t, h⟩)
                  have hgt : r < (simplexApply (φ.unop ≫ α_hom) t).1 := not_le.1 (fun h ↦ hleftU ⟨simplexApply φ.unop t, h⟩)
                  omega
                let c0 : V.unop ⟶ ⦋0⦌ := simplexHom (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)
                have hfac : (simplexHom
                    (fun t ↦ ⟨(simplexApply (SSet.stdSimplex.objEquiv (((K : SSet.{u}).map φ α).1)) t).1, by
                      have hle : (simplexApply (SSet.stdSimplex.objEquiv (((K : SSet.{u}).map φ α).1)) t).1 ≤ r + 1 :=
                        le_of_not_gt (fun h ↦ hhiV' ⟨t, h⟩)
                      omega⟩)
                    (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono _ h)) :
                    V.unop ⟶ ⦋r + 1 + 0⦌) = c0 ≫ rightIncl r 0 := by
                  apply simplexHom_ext; intro t
                  dsimp only [c0]
                  rw [simplexApply_comp, rightIncl, simplexApply_simplexHom,
                    simplexApply_simplexHom, simplexApply_simplexHom]
                  have := hg_eq t; change (simplexApply (φ.unop ≫ α_hom) t).1 = r + 1 + 0; omega
                rw [hfac, op_comp, ← sset_map_comp_apply, hvTop_vert]
                have hnat := ConcreteCategory.congr_hom (σ.naturality c0.op).symm
                  (SSet.stdSimplex.objEquiv.symm (simplexHom (fun _ ↦ i) (fun _ _ _ ↦ le_rfl)))
                have hnat2 := ConcreteCategory.congr_hom (σ.naturality φ).symm
                  (SSet.stdSimplex.objEquiv.symm (simplexHom
                    (fun t ↦ ⟨i.1 + ((simplexApply α_hom t).1 - (r + 1)), by
                      have := (simplexApply α_hom t).2; omega⟩)
                    (fun _ _ h ↦ Fin.mk_le_mk.2 (by have := simplexApply_mono α_hom h; omega))))
                change (σ.app (op ⦋0⦌) ≫ L.map c0.op) _ = (σ.app U ≫ L.map φ) _
                rw [hnat, hnat2]
                apply congrArg (σ.app V)
                change (Δ[m] : SSet.{u}).map c0.op _ = (Δ[m] : SSet.{u}).map φ.unop.op _
                rw [stdSimplex_map_objEquiv_symm, stdSimplex_map_objEquiv_symm]; congr 1
                apply simplexHom_ext; intro t
                have hval : (simplexApply (φ.unop ≫ α_hom) t).1 = r + 1 := hg_eq t
                change i.1 = i.1 + ((simplexApply (φ.unop ≫ α_hom) t).1 - (r + 1))
                rw [hval]; omega
            · rw [dite_eq_right hhiU]
              rw [sset_map_comp_apply]
              change L.map _ vTop = L.map (_ ≫ φ.unop.op) vTop
              rw [← op_comp]
              congr 2 }
    obtain ⟨g, hg⟩ := exists_extension_of_innerAnodyne hK_anod fK
    let τ : L _⦋N⦌ := SSet.yonedaEquiv g
    have hτ_tail : L.map (rightIncl r (m - i.1)).op τ =
        σ.app (op ⦋m - i.1⦌) (SSet.stdSimplex.objEquiv.symm (tailIncl m i)) := by
      have hmem : SSet.stdSimplex.objEquiv.symm (rightIncl r (m - i.1)) ∈ K.obj (op ⦋m - i.1⦌) := by
        intro hP
        rcases Finset.mem_image.1 (hP.1 0) with ⟨t, _, ht⟩
        have hval := congrArg Fin.val ht
        change r + 1 + t.1 = 0 at hval; omega
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋m - i.1⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (rightIncl r (m - i.1)), hmem⟩
      have hleft : (K.ι ≫ g).app (op ⦋m - i.1⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (rightIncl r (m - i.1)), hmem⟩ =
          L.map (rightIncl r (m - i.1)).op τ := by
        change g.app _ ((Δ[N] : SSet.{u}).map (rightIncl r (m - i.1)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))) = _
        exact ConcreteCategory.congr_hom (g.naturality (rightIncl r (m - i.1)).op) _
      rw [← hleft, h1]
      change evalB ⟨SSet.stdSimplex.objEquiv.symm (rightIncl r (m - i.1)), hmem⟩ = _
      dsimp only [evalB]
      have hhi_ex : ∃ t : Fin (m - i.1 + 1),
          r + 1 < (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (rightIncl r (m - i.1)))) t).1 := by
        refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Equiv.apply_symm_apply, rightIncl, simplexApply_simplexHom]; dsimp; omega
      rw [dite_eq_left hhi_ex]
      unfold tailOverSliceEval
      have hnot_left : ¬ ∃ t : Fin (m - i.1 + 1),
          (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (rightIncl r (m - i.1)))) t).1 ≤ r := by
        rintro ⟨t, ht⟩; rw [Equiv.apply_symm_apply, rightIncl, simplexApply_simplexHom] at ht; dsimp at ht; omega
      rw [dite_eq_right hnot_left]
      apply congrArg (σ.app (op ⦋m - i.1⦌))
      apply congrArg SSet.stdSimplex.objEquiv.symm
      apply simplexHom_ext; intro t
      rw [tailIncl, simplexApply_simplexHom, simplexApply_simplexHom]
      have hr : (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (rightIncl r (m - i.1)))) t).1 = r + 1 + t.1 := rfl
      change i.1 + (_ - (r + 1)) = i.1 + t.1; omega
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm (⟨τ, hτ_tail⟩ : (tailOverSlice L σ i) _⦋r⦌), fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro β; apply Subtype.ext
      cases U with
      | op U' =>
        cases U' with
        | mk len =>
      dsimp at β ⊢
      let α_hom : ⦋len + 1 + (m - i.1)⦌ ⟶ ⦋N⦌ :=
        joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1)
      have hα_mem : SSet.stdSimplex.objEquiv.symm α_hom ∈ K.obj (op ⦋len + 1 + (m - i.1)⦌) := by
        intro hP
        obtain ⟨t₀, ht₀_not⟩ := (SSet.mem_boundary_iff_notMem_range β.1).1 β.2
        rcases Finset.mem_image.1 (hP.1 t₀) with ⟨s, _, hs⟩
        have hs_val : (simplexApply α_hom s).1 = t₀.1 := congrArg Fin.val hs
        rw [show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
          joinMapLeft, simplexApply_simplexHom] at hs_val
        by_cases hle : s.1 ≤ len
        · simp only [hle, ↓reduceDIte] at hs_val
          exact ht₀_not ⟨⟨s.1, Nat.lt_succ_of_le hle⟩, Fin.ext hs_val⟩
        · simp only [hle, ↓reduceDIte] at hs_val; omega
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋len + 1 + (m - i.1)⦌))
        ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩
      have hleft : (K.ι ≫ g).app (op ⦋len + 1 + (m - i.1)⦌)
          ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩ = L.map α_hom.op τ := by
        change g.app _ ((Δ[N] : SSet.{u}).map α_hom.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))) = _
        exact ConcreteCategory.congr_hom (g.naturality α_hom.op) _
      change L.map α_hom.op τ = (u.app (op ⦋len⦌) β).1
      rw [← hleft, h1]
      change evalB ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩ = (u.app (op ⦋len⦌) β).1
      dsimp only [evalB]
      have hhi_ex : ∃ t : Fin (len + 1 + (m - i.1) + 1),
          r + 1 < (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 := by
        refine ⟨⟨len + 2, by omega⟩, ?_⟩
        rw [Equiv.apply_symm_apply, show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
          joinMapLeft, simplexApply_simplexHom]
        have hnot : ¬ (len + 2 ≤ len) := by omega
        simp only [hnot, ↓reduceDIte]; omega
      rw [dite_eq_left hhi_ex]
      unfold tailOverSliceEval
      have hleft_ex : ∃ t : Fin (len + 1 + (m - i.1) + 1),
          (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 ≤ r := by
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [Equiv.apply_symm_apply, show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
          joinMapLeft, simplexApply_simplexHom]
        have h0 : 0 ≤ len := Nat.zero_le _
        simp only [h0, ↓reduceDIte]
        have := (simplexApply (SSet.stdSimplex.objEquiv β.1) ⟨0, Nat.zero_lt_succ _⟩).2; omega
      rw [dite_eq_left hleft_ex]
      set S_L := Finset.univ.filter (fun t : Fin (len + 1 + (m - i.1) + 1) ↦
        (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 ≤ r)
      have hSL_ne : S_L.Nonempty := by
        rcases hleft_ex with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      have hsMax_eq : (S_L.max' hSL_ne).1 = len := by
        apply le_antisymm
        · have hmem := (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2
          by_contra hgt
          have hnot : ¬ ((S_L.max' hSL_ne).1 ≤ len) := by omega
          rw [Equiv.apply_symm_apply, show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
            joinMapLeft, simplexApply_simplexHom] at hmem
          simp only [hnot, ↓reduceDIte] at hmem; omega
        · exact Finset.le_max' S_L ⟨len, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply, show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
              joinMapLeft, simplexApply_simplexHom]
            simp only [le_refl, ↓reduceDIte]
            have := (simplexApply (SSet.stdSimplex.objEquiv β.1) ⟨len, Nat.lt_succ_self _⟩).2; omega⟩)
      have hnat_u := ConcreteCategory.congr_hom
        (u.naturality (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌).op) β
      have hu_eq : (u.app (op ⦋(S_L.max' hSL_ne).1⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (simplexHom
            (fun t : Fin ((S_L.max' hSL_ne).1 + 1) ↦
              ⟨(simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom))
                ⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) (S_L.max' hSL_ne).2⟩).1, by
                have hle := simplexApply_mono (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom))
                  (show (⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) (S_L.max' hSL_ne).2⟩ :
                    Fin (len + 1 + (m - i.1) + 1)) ≤ S_L.max' hSL_ne from
                    Fin.mk_le_mk.2 (Nat.le_of_lt_succ t.2))
                have hm := (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2
                omega⟩)
            (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono _ (Fin.mk_le_mk.2 h)))),
           hK_bd ⟨SSet.stdSimplex.objEquiv.symm α_hom, hα_mem⟩ hhi_ex (S_L.max' hSL_ne)
             (Finset.mem_filter.1 (Finset.max'_mem _ hSL_ne)).2⟩).1 =
              L.map (joinMapLeft (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌) (m - i.1)).op
                (u.app (op ⦋len⦌) β).1 := by
            refine (congrArg (fun x ↦ (u.app (op ⦋(S_L.max' hSL_ne).1⦌) x).1) ?_).trans
              (congrArg Subtype.val hnat_u)
            apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
            change (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) ⟨t.1, _⟩).1 =
              (simplexApply (eqToHom (by rw [hsMax_eq] : ⦋(S_L.max' hSL_ne).1⦌ = ⦋len⦌) ≫
                SSet.stdSimplex.objEquiv β.1) t).1
            rw [Equiv.apply_symm_apply, show α_hom = joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1) from rfl,
              joinMapLeft, simplexApply_simplexHom, simplexApply_comp]
            have hle : t.1 ≤ len := by omega
            simp only [hle, ↓reduceDIte]
            congr 1; apply congrArg (simplexApply (SSet.stdSimplex.objEquiv β.1))
            apply Fin.ext; exact (simplexApply_eqToHom hsMax_eq t).symm
      change L.map _ (u.app (op ⦋(S_L.max' hSL_ne).1⦌) _).1 = (u.app (op ⦋len⦌) β).1
      rw [hu_eq, sset_map_comp_apply, ← op_comp]
      have hid : (simplexHom
              (fun t ↦ if ht : t.1 ≤ (S_L.max' hSL_ne).1 then ⟨t.1, by omega⟩
                else ⟨(S_L.max' hSL_ne).1 + 1 +
                  ((simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 - (r + 1)), by
                  have := (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).2; omega⟩)
              (fun t₁ t₂ h ↦ by
                by_cases h1 : t₁.1 ≤ (S_L.max' hSL_ne).1 <;> by_cases h2 : t₂.1 ≤ (S_L.max' hSL_ne).1
                · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
                · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
                · exfalso; exact h1 (le_trans h h2)
                · simp only [h1, h2, ↓reduceDIte]
                  have := simplexApply_mono (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) h
                  exact Fin.mk_le_mk.2 (by omega)) :
              ⦋len + 1 + (m - i.1)⦌ ⟶ ⦋(S_L.max' hSL_ne).1 + 1 + (m - i.1)⦌) ≫
              joinMapLeft (eqToHom (by rw [hsMax_eq]) : ⦋(S_L.max' hSL_ne).1⦌ ⟶ ⦋len⦌) (m - i.1) = 𝟙 _ := by
            apply simplexHom_ext; intro t
            rw [simplexApply_comp, joinMapLeft, simplexApply_simplexHom, simplexApply_simplexHom,
              simplexApply_id]
            by_cases ht : t.1 ≤ (S_L.max' hSL_ne).1
            · simp only [ht, ↓reduceDIte]
              exact simplexApply_eqToHom hsMax_eq ⟨t.1, Nat.lt_succ_of_le ht⟩
            · have ht_len : ¬ (t.1 ≤ len) := by omega
              simp only [ht, ↓reduceDIte]
              have hnot : ¬ ((S_L.max' hSL_ne).1 + 1 +
                  ((simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 - (r + 1)) ≤
                  (S_L.max' hSL_ne).1) := by omega
              rw [dite_eq_right hnot]
              have hαt : (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 =
                  r + 1 + (t.1 - (len + 1)) := by
                rw [Equiv.apply_symm_apply]
                change (simplexApply (joinMapLeft (SSet.stdSimplex.objEquiv β.1) (m - i.1)) t).1 = _
                rw [joinMapLeft, simplexApply_simplexHom]
                simp only [ht_len, ↓reduceDIte]
              change len + 1 + ((S_L.max' hSL_ne).1 + 1 +
                ((simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α_hom)) t).1 - (r + 1)) -
                ((S_L.max' hSL_ne).1 + 1)) = t.1
              omega
      rw [hid, op_id, sset_map_id_apply]
    · apply SSet.yonedaEquiv.injective; apply Subtype.ext
      let inc : ⦋r + 1 + 0⦌ ⟶ ⦋N⦌ :=
        simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)
      have hmem : SSet.stdSimplex.objEquiv.symm inc ∈ K.obj (op ⦋r + 1 + 0⦌) := by
        intro hP
        rcases hP.2 with ⟨w, hw, hwgt⟩
        rcases Finset.mem_image.1 hw with ⟨t, _, rfl⟩
        have hlt : r + 1 < ((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm inc)).toOrderHom t).1 := hwgt
        have hval : ((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm inc)).toOrderHom t).1 = t.1 := rfl
        have ht : t.1 < r + 1 + 0 + 1 := t.2
        omega
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋r + 1 + 0⦌))
        ⟨SSet.stdSimplex.objEquiv.symm inc, hmem⟩
      have hleft : (K.ι ≫ g).app (op ⦋r + 1 + 0⦌)
          ⟨SSet.stdSimplex.objEquiv.symm inc, hmem⟩ = L.map inc.op τ := by
        change g.app _ ((Δ[N] : SSet.{u}).map inc.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋N⦌))) = _
        exact ConcreteCategory.congr_hom (g.naturality inc.op) _
      have hlhs : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (⟨τ, hτ_tail⟩ : (tailOverSlice L σ i) _⦋r⦌) ≫
          tailOverSliceToVertex L σ i)).1 = L.map inc.op τ := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hlhs, ← hleft, h1]
      change evalB ⟨SSet.stdSimplex.objEquiv.symm inc, hmem⟩ = vTop
      dsimp only [evalB]
      have hnot_hi : ¬ ∃ t : Fin (r + 1 + 0 + 1),
          r + 1 < (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm inc)) t).1 := by
        rintro ⟨t, ht⟩; rw [Equiv.apply_symm_apply] at ht
        have hval : (simplexApply inc t).1 = t.1 := rfl
        omega
      rw [dite_eq_right hnot_hi]
      have hid : (simplexHom
          (fun t ↦ ⟨(simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm inc)) t).1, by
            rw [Equiv.apply_symm_apply]; exact t.2⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (simplexApply_mono _ h)) : ⦋r + 1 + 0⦌ ⟶ ⦋r + 1 + 0⦌) = 𝟙 _ := by
        apply simplexHom_ext; intro t
        change (simplexApply (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm inc)) t).1 = t.1
        rfl
      rw [hid, op_id, sset_map_id_apply]

/-! ## Section 2B: Inner-Anodyneness of `relSubHorn A k ↪ relSub A` -/

/-- Subcomplex of `relSub G` (for `G : Fin (n + 1) → SSet.Subcomplex Δ[m]`) consisting of
simplices `(α, β)` with `α ∈ Λ[n, k]` or `β ∈ ∂Δ[m]`. -/
private def relSubBoundaryOrHorn {n m : ℕ} (G : Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u}))
    (k : Fin (n + 1)) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U |
      p ∈ (relSub G).obj U ∧
      (p.1 ∈ (SSet.horn.{u} n k).obj U ∨ p.2 ∈ (SSet.boundary.{u} m).obj U) }
  map {_U _V} φ _p hp :=
    ⟨(relSub G).map φ hp.1,
      hp.2.imp (fun h ↦ (SSet.horn.{u} n k).map φ h) (fun h ↦ (SSet.boundary.{u} m).map φ h)⟩

/-- For `0 < k < Fin.last n` and any family `G : Fin (n + 1) → SSet.Subcomplex Δ[m]`,
the inclusion `relSubBoundaryOrHorn G k ≤ relSub G` is in `SSet.innerAnodyneExtensions`. -/
private lemma relSub_stdSimplex_horn_mem_innerAnodyneExtensions
    {n m : ℕ} (k : Fin (n + 1)) (hk0 : 0 < k) (hkn : k < Fin.last n)
    (G : Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u})) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} G k ≤ relSub G from
        fun _ _ hp ↦ hp.1)) := by
  classical
  let X : SSet.{u} := (Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})
  let V := Fin (n + 1) × Fin (m + 1)
  let img : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → Finset V := fun {U} x ↦
    Finset.univ.image (fun t : Fin (U.unop.len + 1) ↦
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom t,
       (SSet.stdSimplex.objEquiv x.2).toOrderHom t))
  have himg_mono : ∀ {U V' : SimplexCategoryᵒᵖ} (φ : U ⟶ V') (x : X.obj U),
      img (X.map φ x) ⊆ img x := by
    intro U V' φ x p hp
    rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
    exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩
  let isChain : Finset V → Prop := fun S ↦ ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p
  have himg_chain : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U), isChain (img x) := by
    intro U x p hp q hq
    rcases Finset.mem_image.1 hp with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.1 hq with ⟨t₂, _, rfl⟩
    rcases le_total t₁ t₂ with h | h
    · exact Or.inl ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
                    (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
    · exact Or.inr ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
                    (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
  let inG : Fin (n + 1) → Finset (Fin (m + 1)) → Prop := fun i F ↦
    ∀ {U : SimplexCategoryᵒᵖ} (β : (Δ[m] : SSet.{u}).obj U),
      Finset.univ.image (fun t ↦ (SSet.stdSimplex.objEquiv β).toOrderHom t) ⊆ F →
      β ∈ (G i).obj U
  let inRel : Finset V → Prop := fun S ↦
    ∀ i : Fin (n + 1), inG i ((S.filter (fun p ↦ p.1 ≤ i)).image Prod.snd)
  have hinRel_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → inRel S₂ → inRel S₁ := by
    intro S₁ S₂ hsub h2 i U β hβ
    exact h2 i β (hβ.trans (Finset.image_subset_image (Finset.filter_subset_filter _ hsub)))
  have hmem_relSub : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U),
      x ∈ (relSub G).obj U ↔ inRel (img x) := by
    intro U x; constructor
    · intro hx i W β hβ
      have hex : ∀ t : Fin (W.unop.len + 1),
          ∃ s : Fin (U.unop.len + 1),
            (SSet.stdSimplex.objEquiv x.1).toOrderHom s ≤ i ∧
            (SSet.stdSimplex.objEquiv x.2).toOrderHom s =
              (SSet.stdSimplex.objEquiv β).toOrderHom t := by
        intro t
        have hm := hβ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
        rcases Finset.mem_image.1 hm with ⟨p, hp, hp2⟩
        rcases Finset.mem_filter.1 hp with ⟨hp_img, hp1⟩
        rcases Finset.mem_image.1 hp_img with ⟨s, _, rfl⟩
        exact ⟨s, hp1, hp2⟩
      let idxSet : Fin (W.unop.len + 1) → Finset (Fin (U.unop.len + 1)) := fun t ↦
        Finset.univ.filter (fun s ↦
          (SSet.stdSimplex.objEquiv x.1).toOrderHom s ≤ i ∧
          (SSet.stdSimplex.objEquiv x.2).toOrderHom s =
            (SSet.stdSimplex.objEquiv β).toOrderHom t)
      have hne : ∀ t, (idxSet t).Nonempty := fun t ↦ by
        obtain ⟨s, hs1, hs2⟩ := hex t
        exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1, hs2⟩⟩
      let φFun : Fin (W.unop.len + 1) → Fin (U.unop.len + 1) := fun t ↦ (idxSet t).min' (hne t)
      have hφ_spec : ∀ t,
          (SSet.stdSimplex.objEquiv x.1).toOrderHom (φFun t) ≤ i ∧
          (SSet.stdSimplex.objEquiv x.2).toOrderHom (φFun t) =
            (SSet.stdSimplex.objEquiv β).toOrderHom t := fun t ↦
        (Finset.mem_filter.1 (Finset.min'_mem _ (hne t))).2
      have hφ_mono : Monotone φFun := by
        intro t₁ t₂ ht
        by_cases heq : (SSet.stdSimplex.objEquiv β).toOrderHom t₁ =
            (SSet.stdSimplex.objEquiv β).toOrderHom t₂
        · have hset : idxSet t₁ = idxSet t₂ := by
            ext s; simp only [idxSet, Finset.mem_filter, heq]
          exact le_of_eq (by dsimp only [φFun]; congr 1)
        · have hlt : (SSet.stdSimplex.objEquiv β).toOrderHom t₁ <
              (SSet.stdSimplex.objEquiv β).toOrderHom t₂ :=
            lt_of_le_of_ne ((SSet.stdSimplex.objEquiv β).toOrderHom.monotone ht) heq
          by_contra hgt
          have hle := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (le_of_not_ge hgt)
          rw [(hφ_spec t₂).2, (hφ_spec t₁).2] at hle
          exact not_lt_of_ge hle hlt
      let φ : W.unop ⟶ U.unop := SimplexCategory.Hom.mk ⟨φFun, hφ_mono⟩
      have hβ_eq : (Δ[m] : SSet.{u}).map φ.op x.2 = β := by
        apply SSet.stdSimplex.ext; intro t; exact (hφ_spec t).2
      rw [← hβ_eq]
      exact hx i φ.op (fun t ↦ (hφ_spec t).1)
    · intro hRel i W φ hφ
      refine hRel i ((Δ[m] : SSet.{u}).map φ x.2) (fun v hv ↦ ?_)
      rcases Finset.mem_image.1 hv with ⟨t, _, rfl⟩
      refine Finset.mem_image.2 ⟨((SSet.stdSimplex.objEquiv x.1).toOrderHom (φ.unop.toOrderHom t),
        (SSet.stdSimplex.objEquiv x.2).toOrderHom (φ.unop.toOrderHom t)), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩, hφ t⟩
  let inC : Finset V → Prop := fun S ↦
    (∃ j : Fin (n + 1), j ≠ k ∧ j ∉ S.image Prod.fst) ∨
    (∃ v : Fin (m + 1), v ∉ S.image Prod.snd)
  have hinC_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → inC S₂ → inC S₁ := by
    intro S₁ S₂ hsub h
    rcases h with ⟨j, hj, hnot⟩ | ⟨v, hnot⟩
    · exact Or.inl ⟨j, hj, fun hm ↦ hnot (Finset.image_subset_image hsub hm)⟩
    · exact Or.inr ⟨v, fun hm ↦ hnot (Finset.image_subset_image hsub hm)⟩
  have hmem_C : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U),
      (x.1 ∈ (SSet.horn.{u} n k).obj U ∨ x.2 ∈ (SSet.boundary.{u} m).obj U) ↔ inC (img x) := by
    intro U x; constructor
    · rintro (hx | hx)
      · obtain ⟨j, hj, hnot⟩ := (SSet.mem_horn_iff_notMem_range x.1 k).1 hx
        refine Or.inl ⟨j, hj, fun hm ↦ hnot ?_⟩
        rcases Finset.mem_image.1 hm with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact ⟨t, rfl⟩
      · obtain ⟨v, hnot⟩ := (SSet.mem_boundary_iff_notMem_range x.2).1 hx
        refine Or.inr ⟨v, fun hm ↦ hnot ?_⟩
        rcases Finset.mem_image.1 hm with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact ⟨t, rfl⟩
    · rintro (⟨j, hj, hnot⟩ | ⟨v, hnot⟩)
      · refine Or.inl ((SSet.mem_horn_iff_notMem_range x.1 k).2 ⟨j, hj, ?_⟩)
        rintro ⟨t, ht⟩; apply hnot
        exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
      · refine Or.inr ((SSet.mem_boundary_iff_notMem_range x.2).2 ⟨v, ?_⟩)
        rintro ⟨t, ht⟩; apply hnot
        exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
  let belowS : Finset V → Finset (Fin (m + 1)) := fun S ↦ (S.filter (fun p ↦ p.1 < k)).image Prod.snd
  let aboveS : Finset V → Finset (Fin (m + 1)) := fun S ↦ (S.filter (fun p ↦ k < p.1)).image Prod.snd
  let c_val : Finset V → Fin (m + 1) := fun S ↦
    if h : (belowS S).Nonempty then (belowS S).max' h else 0
  let c_pt : Finset V → V := fun S ↦ (k, c_val S)
  let numKey : Finset V → ℕ := fun S ↦ S.card * (m + 2) + (c_val S).1
  have hbelow_ne : ∀ {S : Finset V}, ¬ inC S → (belowS S).Nonempty := by
    intro S hnot
    have h0_in : (0 : Fin (n + 1)) ∈ S.image Prod.fst := by
      by_contra h; exact hnot (Or.inl ⟨0, ne_of_lt hk0, h⟩)
    rcases Finset.mem_image.1 h0_in with ⟨p, hpS, hp1⟩
    exact ⟨p.2, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1.symm ▸ hk0⟩, rfl⟩⟩
  have habove_ne : ∀ {S : Finset V}, ¬ inC S → (aboveS S).Nonempty := by
    intro S hnot
    have hlast_in : Fin.last n ∈ S.image Prod.fst := by
      by_contra h; exact hnot (Or.inl ⟨Fin.last n, ne_of_gt hkn, h⟩)
    rcases Finset.mem_image.1 hlast_in with ⟨p, hpS, hp1⟩
    exact ⟨p.2, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1.symm ▸ hkn⟩, rfl⟩⟩
  have hinsert_chain : ∀ {S : Finset V}, isChain S → ¬ inC S → isChain (insert (c_pt S) S) := by
    intro S hch hnot p hp q hq
    have hb : (belowS S).Nonempty := hbelow_ne hnot
    have hcmp : ∀ x ∈ S, c_pt S ≤ x ∨ x ≤ c_pt S := by
      intro x hxS
      rcases lt_trichotomy x.1 k with hlt | heq | hgt
      · right
        refine ⟨le_of_lt hlt, ?_⟩
        have hx_mem : x.2 ∈ belowS S :=
          Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hlt⟩, rfl⟩
        dsimp only [c_pt, c_val]; simp only [hb, ↓reduceDIte]
        exact Finset.le_max' _ _ hx_mem
      · rcases le_total (c_val S) x.2 with h | h
        · exact Or.inl ⟨le_of_eq heq.symm, h⟩
        · exact Or.inr ⟨le_of_eq heq, h⟩
      · left
        refine ⟨le_of_lt hgt, ?_⟩
        dsimp only [c_pt, c_val]; simp only [hb, ↓reduceDIte]
        rcases Finset.mem_image.1 (Finset.max'_mem _ hb) with ⟨p₀, hp₀, hp₀2⟩
        rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
        rw [← hp₀2]
        rcases hch p₀ hp₀S x hxS with hle | hle
        · exact hle.2
        · exact absurd (lt_trans hp₀1 hgt) (not_lt_of_ge hle.1)
    rcases Finset.mem_insert.1 hp with rfl | hpS <;>
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact Or.inl le_rfl
    · exact hcmp q hqS
    · exact (hcmp p hpS).symm
    · exact hch p hpS q hqS
  have hinsert_rel : ∀ {S : Finset V}, inRel S → ¬ inC S → inRel (insert (c_pt S) S) := by
    intro S hRel hnot i U β hβ
    refine hRel i β (hβ.trans ?_)
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hp_ins, hp1⟩
    rcases Finset.mem_insert.1 hp_ins with rfl | hpS
    · have hb : (belowS S).Nonempty := hbelow_ne hnot
      have hc_mem : c_val S ∈ belowS S := by
        dsimp only [c_val]; simp only [hb, ↓reduceDIte]; exact Finset.max'_mem _ hb
      rcases Finset.mem_image.1 hc_mem with ⟨p₀, hp₀, hp₀2⟩
      rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
      refine Finset.mem_image.2 ⟨p₀, Finset.mem_filter.2 ⟨hp₀S, le_trans (le_of_lt hp₀1) hp1⟩, hp₀2⟩
    · exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1⟩, rfl⟩
  have hbelow_insert_c : ∀ (S : Finset V) (a : Fin (m + 1)),
      belowS (insert (k, a) S) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨p, ⟨rfl | hpS, hlt⟩, rfl⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩; exact ⟨p, ⟨Or.inr hpS, hlt⟩, rfl⟩
  have hbelow_erase_c : ∀ (S : Finset V) (a : Fin (m + 1)),
      belowS (S.erase (k, a)) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨⟨_, hpS⟩, hlt⟩, rfl⟩; exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩
      exact ⟨p, ⟨⟨fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt, hpS⟩, hlt⟩, rfl⟩
  have hc_insert : ∀ (S : Finset V), c_val (insert (c_pt S) S) = c_val S := fun S ↦ by
    dsimp only [c_val, c_pt]; rw [hbelow_insert_c]
  have hc_erase : ∀ (S : Finset V), c_val (S.erase (c_pt S)) = c_val S := fun S ↦ by
    dsimp only [c_val, c_pt]; rw [hbelow_erase_c]
  have herase_not_inC : ∀ {S : Finset V}, ¬ inC S → c_pt S ∈ S → ¬ inC (S.erase (c_pt S)) := by
    intro S hnot hc_in hC
    rcases hC with ⟨j, hj, hnotj⟩ | ⟨v, hnotv⟩
    · apply hnot; refine Or.inl ⟨j, hj, fun hj' ↦ hnotj ?_⟩
      rcases Finset.mem_image.1 hj' with ⟨p, hp, rfl⟩
      refine Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, rfl⟩
      intro h; rw [h] at hj; exact hj rfl
    · apply hnot; refine Or.inr ⟨v, fun hv' ↦ hnotv ?_⟩
      rcases Finset.mem_image.1 hv' with ⟨p, hp, rfl⟩
      by_cases hpeq : p = c_pt S
      · subst hpeq
        have hb : (belowS S).Nonempty := hbelow_ne hnot
        have hc_mem : c_val S ∈ belowS S := by
          dsimp only [c_val]; simp only [hb, ↓reduceDIte]; exact Finset.max'_mem _ hb
        rcases Finset.mem_image.1 hc_mem with ⟨p₀, hp₀, hp₀2⟩
        rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
        refine Finset.mem_image.2 ⟨p₀, Finset.mem_erase.2 ⟨fun h ↦ by rw [h] at hp₀1; exact lt_irrefl _ hp₀1, hp₀S⟩, hp₀2⟩
      · exact Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨hpeq, hp⟩, rfl⟩
  have hc_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ¬ inC S₁ → c_val S₁ ≤ c_val S₂ := by
    intro S₁ S₂ hsub hnot1
    have hb1 : (belowS S₁).Nonempty := hbelow_ne hnot1
    have hb2 : (belowS S₂).Nonempty :=
      hb1.mono (Finset.image_subset_image (Finset.filter_subset_filter _ hsub))
    dsimp only [c_val]; simp only [hb1, hb2, ↓reduceDIte]
    exact Finset.max'_le _ _ _ (fun x hx ↦
      Finset.le_max' _ _ (Finset.image_subset_image (Finset.filter_subset_filter _ hsub) hx))
  let topOf : Finset V → Finset V := fun S ↦
    if c_pt S ∈ S then S else insert (c_pt S) S
  let TopChains : Finset (Finset V) :=
    Finset.univ.filter (fun T ↦ isChain T ∧ inRel T ∧ ¬ inC T ∧ c_pt T ∈ T)
  have htopOf_mem : ∀ {S : Finset V}, isChain S → inRel S → ¬ inC S → topOf S ∈ TopChains := by
    intro S hch hRel hnot
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · dsimp only [topOf]; split_ifs with h
      · exact hch
      · exact hinsert_chain hch hnot
    · dsimp only [topOf]; split_ifs with h
      · exact hRel
      · exact hinsert_rel hRel hnot
    · dsimp only [topOf]; split_ifs with h
      · exact hnot
      · exact fun hC ↦ hnot (hinC_sub (Finset.subset_insert _ _) hC)
    · dsimp only [topOf]; split_ifs with h
      · exact h
      · dsimp only [c_pt]; rw [hc_insert S]; exact Finset.mem_insert_self _ _
  have htopOf_sub_key : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ¬ inC S₁ →
      topOf S₁ = topOf S₂ ∨ numKey (topOf S₁) < numKey (topOf S₂) := by
    intro S₁ S₂ hsub hnot1
    by_cases hEq : S₁ = S₂
    · exact Or.inl (by rw [hEq])
    · have hcard_lt : S₁.card < S₂.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hEq⟩)
      have hc_top : ∀ (S : Finset V), c_val (topOf S) = c_val S := fun S ↦ by
        dsimp only [topOf]; split_ifs <;> simp [hc_insert]
      have hcard_top2 : S₂.card ≤ (topOf S₂).card := by
        dsimp only [topOf]; split_ifs
        · exact le_rfl
        · exact Finset.card_le_card (Finset.subset_insert _ _)
      by_cases hc1 : c_pt S₁ ∈ S₁
      · right
        have hcard1 : (topOf S₁).card = S₁.card := by simp [topOf, hc1]
        have hlt : (topOf S₁).card < (topOf S₂).card := lt_of_lt_of_le (hcard1 ▸ hcard_lt) hcard_top2
        dsimp only [numKey]
        have h1 : (c_val (topOf S₁)).1 < m + 2 := Nat.lt_trans (c_val _).2 (Nat.lt_succ_self _)
        have hmul : (topOf S₁).card * (m + 2) + (m + 2) ≤ (topOf S₂).card * (m + 2) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 2) hlt
        omega
      · have hcard1 : (topOf S₁).card = S₁.card + 1 := by
          dsimp only [topOf]; simp only [hc1, ↓reduceIte]; exact Finset.card_insert_of_notMem hc1
        by_cases hlt : (topOf S₁).card < (topOf S₂).card
        · right
          dsimp only [numKey]
          have h1 : (c_val (topOf S₁)).1 < m + 2 := Nat.lt_trans (c_val _).2 (Nat.lt_succ_self _)
          have hmul : (topOf S₁).card * (m + 2) + (m + 2) ≤ (topOf S₂).card * (m + 2) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 2) hlt
          omega
        · have hcard_eq : (topOf S₁).card = (topOf S₂).card := by omega
          have hc2 : c_pt S₂ ∈ S₂ := by
            by_contra hnotc2
            have hcard2 : (topOf S₂).card = S₂.card + 1 := by
              dsimp only [topOf]; simp only [hnotc2, ↓reduceIte]
              exact Finset.card_insert_of_notMem hnotc2
            omega
          have htop2 : topOf S₂ = S₂ := by simp [topOf, hc2]
          have hcard_s : S₁.card + 1 = S₂.card := by omega
          have hdiff_card : (S₂ \ S₁).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdiff_card
          have hxS2 : x ∈ S₂ := (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)).1
          have hS1_eq : S₁ = S₂.erase x := by
            ext y; constructor
            · intro hy
              refine Finset.mem_erase.2 ⟨fun hyx ↦ ?_, hsub hy⟩
              have : y ∈ S₂ \ S₁ := by rw [hyx, hx]; exact Finset.mem_singleton_self x
              exact (Finset.mem_sdiff.1 this).2 hy
            · intro hy
              rcases Finset.mem_erase.1 hy with ⟨hyx, hy2⟩
              by_contra hy1
              have : y ∈ S₂ \ S₁ := Finset.mem_sdiff.2 ⟨hy2, hy1⟩
              rw [hx] at this
              exact hyx (Finset.mem_singleton.1 this)
          by_cases hx_c : x = c_pt S₂
          · left
            rw [hx_c] at hS1_eq
            have hc_eq : c_pt S₁ = c_pt S₂ := by
              dsimp only [c_pt]; rw [hS1_eq, hc_erase]
            rw [htop2]; dsimp only [topOf]; simp only [hc1, ↓reduceIte]
            rw [hc_eq, hS1_eq, Finset.insert_erase hc2]
          · right
            have hc2_in_S1 : c_pt S₂ ∈ S₁ := by
              rw [hS1_eq]; exact Finset.mem_erase.2 ⟨Ne.symm hx_c, hc2⟩
            have hne_c : c_val S₁ ≠ c_val S₂ := by
              intro h; apply hc1
              have : c_pt S₁ = c_pt S₂ := by dsimp only [c_pt]; rw [h]
              rw [this]; exact hc2_in_S1
            have hc_lt : (c_val S₁).1 < (c_val S₂).1 :=
              lt_of_le_of_ne (hc_sub hsub hnot1) (fun h ↦ hne_c (Fin.ext h))
            dsimp only [numKey]
            rw [hcard_eq, hc_top S₁, hc_top S₂]
            omega
  let isDownClosed : Finset (Finset V) → Prop := fun M ↦
    M ⊆ TopChains ∧ ∀ T₁ ∈ TopChains, ∀ T₂ ∈ M, numKey T₁ < numKey T₂ → T₁ ∈ M
  let subOf : ∀ (M : Finset (Finset V)), isDownClosed M → SSet.Subcomplex X := fun M hM ↦
    { obj := fun U ↦ { x : X.obj U | inRel (img x) ∧ (inC (img x) ∨ topOf (img x) ∈ M) }
      map := fun {U V'} φ x hx ↦ by
        have hsub : img (X.map φ x) ⊆ img x := himg_mono φ x
        refine ⟨hinRel_sub hsub hx.1, ?_⟩
        by_cases hC' : inC (img (X.map φ x))
        · exact Or.inl hC'
        · right
          have hnotC : ¬ inC (img x) := fun h ↦ hC' (hinC_sub hsub h)
          have htopM : topOf (img x) ∈ M := hx.2.resolve_left hnotC
          rcases htopOf_sub_key hsub hC' with hEq | hlt
          · rw [hEq]; exact htopM
          · exact hM.2 _ (htopOf_mem (himg_chain _) (hinRel_sub hsub hx.1) hC') _ htopM hlt }
  have hTop_dc : isDownClosed TopChains := ⟨Finset.Subset.refl _, fun T₁ hT₁ _ _ _ ↦ hT₁⟩
  have hEmpty_dc : isDownClosed ∅ := ⟨Finset.empty_subset _, fun _ _ _ h _ ↦ absurd h (Finset.notMem_empty _)⟩
  have hstep : ∀ (k' : ℕ) (M : Finset (Finset V)) (hM : isDownClosed M),
      (TopChains \ M).card = k' →
      SSet.innerAnodyneExtensions
        (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM.1 h)⟩)) := by
    intro k'
    induction k' with
    | zero =>
      intro M hM hcard
      have hM_eq : M = TopChains := by
        apply Finset.Subset.antisymm hM.1
        intro T hT
        by_contra hnot
        have hne : (TopChains \ M).Nonempty := ⟨T, Finset.mem_sdiff.2 ⟨hT, hnot⟩⟩
        have hpos : 0 < (TopChains \ M).card := Finset.card_pos.2 hne
        omega
      have hsub_eq : subOf M hM = subOf TopChains hTop_dc := by
        ext U x; simp [subOf, hM_eq]
      have : IsIso (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM.1 h)⟩)) := by
        refine ⟨⟨SSet.Subcomplex.homOfLE (le_of_eq hsub_eq.symm), ?_, ?_⟩⟩ <;>
          · first
            | (apply (cancel_mono (subOf M hM).ι).1; simp)
            | (apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp)
      exact MorphismProperty.of_isIso SSet.innerAnodyneExtensions _
    | succ k' ih =>
      intro M hM hcard
      have hne : (TopChains \ M).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨T, hT_diff, hT_min⟩ := Finset.exists_min_image (TopChains \ M) numKey hne
      rcases Finset.mem_sdiff.1 hT_diff with ⟨hT_top, hT_notM⟩
      rcases Finset.mem_filter.1 hT_top with ⟨_, hT_ch, hT_rel, hT_notC, hT_c⟩
      let M' : Finset (Finset V) := insert T M
      have hM'_dc : isDownClosed M' := by
        refine ⟨Finset.insert_subset hT_top hM.1, fun T₁ hT₁ T₂ hT₂ hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 hT₂ with rfl | hT₂M
        · refine Finset.mem_insert_of_mem ?_
          by_contra hnotM
          have hge := hT_min T₁ (Finset.mem_sdiff.2 ⟨hT₁, hnotM⟩)
          omega
        · exact Finset.mem_insert_of_mem (hM.2 T₁ hT₁ T₂ hT₂M hlt)
      have hM'_card : (TopChains \ M').card = k' := by
        have hEq : TopChains \ M' = (TopChains \ M).erase T := by
          ext S; simp [M', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hT_diff, hcard]
        simp
      have hle1 : subOf M hM ≤ subOf M' hM'_dc :=
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ Finset.mem_insert_of_mem h)⟩
      have hle2 : subOf M' hM'_dc ≤ subOf TopChains hTop_dc :=
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM'_dc.1 h)⟩
      have hcomp_eq : SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          le_trans hle1 hle2) =
          SSet.Subcomplex.homOfLE hle1 ≫ SSet.Subcomplex.homOfLE hle2 := by
        apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp
      rw [hcomp_eq]
      refine SSet.innerAnodyneExtensions.comp_mem _ _ ?_ (ih M' hM'_dc hM'_card)
      obtain ⟨a_lo, ha_lo⟩ := hbelow_ne hT_notC
      rcases Finset.mem_image.1 ha_lo with ⟨p_lo, hp_lo, _⟩
      rcases Finset.mem_filter.1 hp_lo with ⟨hp_lo_T, hp_lo_lt⟩
      obtain ⟨a_hi, ha_hi⟩ := habove_ne hT_notC
      rcases Finset.mem_image.1 ha_hi with ⟨p_hi, hp_hi, _⟩
      rcases Finset.mem_filter.1 hp_hi with ⟨hp_hi_T, hp_hi_gt⟩
      have hT_card_ge2 : 2 ≤ T.card := by
        have hne_pt : c_pt T ≠ p_hi := by
          intro h; have := congrArg Prod.fst h; exact ne_of_lt hp_hi_gt this
        exact Finset.one_lt_card.2 ⟨c_pt T, hT_c, p_hi, hp_hi_T, hne_pt⟩
      let m' : ℕ := T.card - 1
      have hm_eq : m' + 1 = T.card := Nat.sub_add_cancel (by omega)
      let Tlex : Finset (Fin (n + 1) ×ₗ Fin (m + 1)) := T.image toLex
      have hTlex_card : Tlex.card = m' + 1 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hm_eq]
      let enumLex : Fin (m' + 1) ↪o Fin (n + 1) ×ₗ Fin (m + 1) := Tlex.orderEmbOfFin hTlex_card
      let enumV : Fin (m' + 1) → V := fun i ↦ ofLex (enumLex i)
      have henumV_mem : ∀ i : Fin (m' + 1), enumV i ∈ T := by
        intro i
        have hmem : enumLex i ∈ Tlex := Tlex.orderEmbOfFin_mem hTlex_card i
        rcases Finset.mem_image.1 hmem with ⟨p, hp, hp_eq⟩
        have : enumV i = p := by dsimp only [enumV]; rw [← hp_eq]; rfl
        rw [this]; exact hp
      have henumV_surj : ∀ p ∈ T, ∃ i : Fin (m' + 1), enumV i = p := by
        intro p hp
        have hmem : toLex p ∈ Tlex := Finset.mem_image.2 ⟨p, hp, rfl⟩
        have hmem' : toLex p ∈ Set.range enumLex := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases hmem' with ⟨i, hi⟩
        exact ⟨i, by dsimp only [enumV]; rw [hi]; rfl⟩
      have henumV_mono : ∀ {i j : Fin (m' + 1)}, i ≤ j → enumV i ≤ enumV j := by
        intro i j hij
        have hlex : enumLex i ≤ enumLex j := enumLex.monotone hij
        rcases hT_ch (enumV i) (henumV_mem i) (enumV j) (henumV_mem j) with h | h
        · exact h
        · have hle_lex : enumLex j ≤ enumLex i := by
            rcases eq_or_lt_of_le h.1 with h1 | h1
            · exact Prod.Lex.le_iff.2 (Or.inr ⟨h1, h.2⟩)
            · exact Prod.Lex.le_iff.2 (Or.inl h1)
          have heq : i = j := enumLex.injective (le_antisymm hlex hle_lex)
          rw [heq]
      have henumV_inj : Function.Injective enumV := by
        intro i j h
        exact enumLex.injective (by apply ofLex.injective; exact h)
      obtain ⟨s, hs_eq⟩ := henumV_surj (c_pt T) hT_c
      obtain ⟨i_lo, hi_lo_eq⟩ := henumV_surj p_lo hp_lo_T
      obtain ⟨i_hi, hi_hi_eq⟩ := henumV_surj p_hi hp_hi_T
      have hs_gt_zero : 0 < s := by
        have hlt : i_lo < s := by
          by_contra hge
          have hle : enumV s ≤ enumV i_lo := henumV_mono (le_of_not_gt hge)
          rw [hs_eq, hi_lo_eq] at hle
          exact not_lt_of_ge hle.1 hp_lo_lt
        exact lt_of_le_of_lt (Fin.zero_le i_lo) hlt
      have hs_lt_last : s < Fin.last m' := by
        have hlt : s < i_hi := by
          by_contra hge
          have hle : enumV i_hi ≤ enumV s := henumV_mono (le_of_not_gt hge)
          rw [hs_eq, hi_hi_eq] at hle
          exact not_lt_of_ge hle.1 hp_hi_gt
        exact lt_of_lt_of_le hlt (Fin.le_last i_hi)
      let t1 : ⦋m'⦌ ⟶ ⦋n⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).1, fun _ _ h ↦ (henumV_mono h).1⟩
      let t2 : ⦋m'⦌ ⟶ ⦋m⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).2, fun _ _ h ↦ (henumV_mono h).2⟩
      let tMap : (Δ[m'] : SSet.{u}) ⟶ X :=
        CartesianMonoidalCategory.lift (SSet.stdSimplex.map t1) (SSet.stdSimplex.map t2)
      have htMap_img : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) = Finset.univ.image (fun t ↦ enumV ((SSet.stdSimplex.objEquiv σ).toOrderHom t)) := by
        intro U σ
        have h1 : (tMap.app U σ).1 = (SSet.stdSimplex.map t1).app U σ := rfl
        have h2 : (tMap.app U σ).2 = (SSet.stdSimplex.map t2).app U σ := rfl
        ext p; simp only [img, Finset.mem_image, Finset.mem_univ, true_and, h1, h2]; rfl
      have htMap_sub_T : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) ⊆ T := by
        intro U σ p hp
        rw [htMap_img σ] at hp
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact henumV_mem _
      have htMap_mem_M' : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M' hM'_dc).obj U := by
        intro U σ
        refine ⟨hinRel_sub (htMap_sub_T σ) hT_rel, ?_⟩
        by_cases hC : inC (img (tMap.app U σ))
        · exact Or.inl hC
        · right
          rcases htopOf_sub_key (htMap_sub_T σ) hC with hEq | hlt
          · have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            rw [hEq, hT_topOf]; exact Finset.mem_insert_self T M
          · have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            rw [hT_topOf] at hlt
            exact hM'_dc.2 _ (htopOf_mem (himg_chain _) (hinRel_sub (htMap_sub_T σ) hT_rel) hC) T
              (Finset.mem_insert_self T M) hlt
      have htMap_mem_M_iff : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M hM).obj U ↔ σ ∈ (SSet.horn.{u} m' s).obj U := by
        intro U σ; constructor
        · intro hmem
          by_contra hnotH
          have hsurj : ∀ j : Fin (m' + 1), j ≠ s → j ∈ Set.range (SSet.stdSimplex.objEquiv σ).toOrderHom := by
            intro j hj
            by_contra hnotj
            exact hnotH ((SSet.mem_horn_iff_notMem_range σ s).2 ⟨j, hj, hnotj⟩)
          have herase_sub : T.erase (c_pt T) ⊆ img (tMap.app U σ) := by
            intro p hp
            rcases Finset.mem_erase.1 hp with ⟨hne, hpT⟩
            obtain ⟨j, rfl⟩ := henumV_surj p hpT
            have hjs : j ≠ s := fun h ↦ hne (by rw [h, hs_eq])
            obtain ⟨t, ht⟩ := hsurj j hjs
            rw [htMap_img σ]
            exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht]⟩
          have hnotC_s : ¬ inC (img (tMap.app U σ)) :=
            fun hC ↦ herase_not_inC hT_notC hT_c (hinC_sub herase_sub hC)
          have htop_eq : topOf (img (tMap.app U σ)) = T := by
            by_cases hs_in : c_pt T ∈ img (tMap.app U σ)
            · have hEqT : img (tMap.app U σ) = T := by
                apply Finset.Subset.antisymm (htMap_sub_T σ)
                intro p hp
                by_cases hpc : p = c_pt T
                · exact hpc ▸ hs_in
                · exact herase_sub (Finset.mem_erase.2 ⟨hpc, hp⟩)
              rw [hEqT]; simp [topOf, hT_c]
            · have hEqE : img (tMap.app U σ) = T.erase (c_pt T) := by
                apply Finset.Subset.antisymm _ herase_sub
                intro p hp
                exact Finset.mem_erase.2 ⟨fun h ↦ hs_in (h ▸ hp), htMap_sub_T σ hp⟩
              rw [hEqE]
              have hc_eq : c_pt (T.erase (c_pt T)) = c_pt T := by
                dsimp only [c_pt]; rw [hc_erase]
              dsimp only [topOf]; rw [hc_eq]
              simp only [Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hT_c]
          rcases hmem.2 with hC | hM_mem
          · exact hnotC_s hC
          · rw [htop_eq] at hM_mem; exact hT_notM hM_mem
        · intro hH
          refine ⟨hinRel_sub (htMap_sub_T σ) hT_rel, ?_⟩
          by_cases hC : inC (img (tMap.app U σ))
          · exact Or.inl hC
          · right
            obtain ⟨j, hjs, hnotj⟩ := (SSet.mem_horn_iff_notMem_range σ s).1 hH
            have hsub_er : img (tMap.app U σ) ⊆ T.erase (enumV j) := by
              intro p hp
              rw [htMap_img σ] at hp
              rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
              exact Finset.mem_erase.2 ⟨fun h ↦ hnotj ⟨t, henumV_inj h⟩, henumV_mem _⟩
            have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            have hne_top : topOf (img (tMap.app U σ)) ≠ T := by
              intro hEq
              have hj_in_top : enumV j ∈ topOf (img (tMap.app U σ)) := hEq ▸ henumV_mem j
              dsimp only [topOf] at hj_in_top
              split_ifs at hj_in_top with hc_in
              · exact (Finset.mem_erase.1 (hsub_er hj_in_top)).1 rfl
              · rcases Finset.mem_insert.1 hj_in_top with hjeq | hj_in
                · have hc_eq : c_pt (img (tMap.app U σ)) = c_pt T := by
                    have : c_val (img (tMap.app U σ)) = c_val (topOf (img (tMap.app U σ))) := by
                      dsimp only [topOf]; simp only [hc_in, ↓reduceIte]; exact (hc_insert _).symm
                    dsimp only [c_pt]; rw [this, hEq]
                  rw [hc_eq, ← hs_eq] at hjeq
                  exact hjs (henumV_inj hjeq)
                · exact (Finset.mem_erase.1 (hsub_er hj_in)).1 rfl
            rcases htopOf_sub_key (htMap_sub_T σ) hC with hEq | hlt
            · exact absurd (hEq.trans hT_topOf) hne_top
            · rw [hT_topOf] at hlt
              by_contra hnotM
              have hge := hT_min _
                (Finset.mem_sdiff.2 ⟨htopOf_mem (himg_chain _) (hinRel_sub (htMap_sub_T σ) hT_rel) hC, hnotM⟩)
              omega
      have htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {σ₁ σ₂ : (Δ[m'] : SSet.{u}).obj U},
          tMap.app U σ₁ = tMap.app U σ₂ → σ₁ = σ₂ := by
        intro U σ₁ σ₂ h
        apply SSet.stdSimplex.ext; intro t
        apply henumV_inj
        exact Prod.ext
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.1).toOrderHom t) h)
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.2).toOrderHom t) h)
      have hinv_ex : ∀ {U : SimplexCategoryᵒᵖ} (x : (subOf M' hM'_dc : SSet.{u}).obj U),
          x.1 ∉ (subOf M hM).obj U → ∃ σ : (Δ[m'] : SSet.{u}).obj U, tMap.app U σ = x.1 := by
        intro U x hnotM
        have hnotC : ¬ inC (img x.1) := fun h ↦ hnotM ⟨x.2.1, Or.inl h⟩
        have htop_eq : topOf (img x.1) = T := by
          rcases x.2.2 with hC | hM'
          · exact absurd hC hnotC
          · rcases Finset.mem_insert.1 hM' with hEq | hM_mem
            · exact hEq
            · exact absurd ⟨x.2.1, Or.inr hM_mem⟩ hnotM
        have hsubT : img x.1 ⊆ T := by
          rw [← htop_eq]; dsimp only [topOf]; split_ifs
          · exact Finset.Subset.refl _
          · exact Finset.subset_insert _ _
        let idx : Fin (U.unop.len + 1) → Fin (m' + 1) := fun t ↦
          Classical.choose (henumV_surj
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t)
            (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_spec : ∀ t, enumV (idx t) =
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t) := fun t ↦
          Classical.choose_spec (henumV_surj _ (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_mono : Monotone idx := by
          intro t₁ t₂ ht
          by_contra hgt
          have hle : enumV (idx t₂) ≤ enumV (idx t₁) := henumV_mono (le_of_not_ge hgt)
          have hge : enumV (idx t₁) ≤ enumV (idx t₂) := by
            rw [hidx_spec t₁, hidx_spec t₂]
            exact ⟨(SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone ht,
                   (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone ht⟩
          have heq : idx t₁ = idx t₂ := henumV_inj (le_antisymm hge hle)
          exact hgt (le_of_eq heq)
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨idx, hidx_mono⟩), ?_⟩
        apply Prod.ext
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.fst (hidx_spec t)
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.snd (hidx_spec t)
      have hpo := isPushout_subcomplex_of_monic_cover hle1 (SSet.horn.{u} m' s) tMap
        htMap_inj htMap_mem_M' htMap_mem_M_iff hinv_ex
      exact SSet.innerAnodyneExtensions.of_isPushout hpo
        (SSet.innerAnodyneExtensions.horn_ι hs_gt_zero hs_lt_last)
  have hEmpty_eq : subOf ∅ hEmpty_dc = relSubBoundaryOrHorn.{u} G k := by
    ext U x; simp [subOf, relSubBoundaryOrHorn, hmem_relSub, hmem_C]; rfl
  have hTop_eq : subOf TopChains hTop_dc = relSub G := by
    ext U x; constructor
    · intro hx; exact (hmem_relSub x).2 hx.1
    · intro hx
      have hRel := (hmem_relSub x).1 hx
      refine ⟨hRel, ?_⟩
      by_cases hC : inC (img x)
      · exact Or.inl hC
      · exact Or.inr (htopOf_mem (himg_chain x) hRel hC)
  have hLA := hstep TopChains.card ∅ hEmpty_dc (by simp)
  let e : Arrow.mk (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} G k ≤ relSub G from
        fun _ _ hp ↦ hp.1)) ≅
      Arrow.mk (SSet.Subcomplex.homOfLE (show subOf ∅ hEmpty_dc ≤ subOf TopChains hTop_dc from
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hEmpty_dc.1 h)⟩)) :=
    Arrow.isoMk
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq)
        hom_inv_id := by apply (cancel_mono (relSubBoundaryOrHorn.{u} G k).ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf ∅ hEmpty_dc).ι).1; simp }
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hTop_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hTop_eq)
        hom_inv_id := by apply (cancel_mono (relSub G).ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp }
      (by apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp)
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).2 hLA

/-- Subcomplex of `relSub A` consisting of simplices `(α, x)` with `α ∈ Λ[n, k]`. -/
private def relSubHorn {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X)
    (k : Fin (n + 1)) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
      p ∈ (relSub A).obj U ∧ p.1 ∈ (SSet.horn.{u} n k).obj U }
  map {_U _V} φ _p hp := ⟨(relSub A).map φ hp.1, (SSet.horn.{u} n k).map φ hp.2⟩

/-- Any morphism in `SimplexCategory` factors as an epimorphism followed by a morphism
from a simplex of dimension at most the codomain dimension (and strictly smaller if not epi). -/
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

/-- For `0 < k < Fin.last n` and any `X : SSet.{u}` and `A : Fin (n + 1) → SSet.Subcomplex X`,
the inclusion `relSubHorn A k ≤ relSub A` is in `SSet.innerAnodyneExtensions`. -/
private lemma relSub_horn_mem_innerAnodyneExtensions
    {n : ℕ} {X : SSet.{u}} (k : Fin (n + 1)) (hk0 : 0 < k) (hkn : k < Fin.last n)
    (A : Fin (n + 1) → SSet.Subcomplex X) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (show relSubHorn.{u} A k ≤ relSub A from
        fun _ _ hp ↦ hp.1)) := by
  classical
  intro Y Z p hp
  constructor
  intro u v sq
  -- Skeletal filtration of `relSub A` by the dimension of the `X`-coordinate.
  let skSub : ℕ → SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) := fun m ↦
    { obj := fun U ↦
        { q : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
          q ∈ (relSub A).obj U ∧
          (q.1 ∈ (SSet.horn.{u} n k).obj U ∨
            ∃ (d : ℕ) (_ : d < m) (f : U.unop ⟶ ⦋d⦌) (y : X _⦋d⦌),
              q.2 = X.map f.op y) }
      map := fun {_U _V} φ _q hq ↦
        ⟨(relSub A).map φ hq.1,
          hq.2.imp (fun h ↦ (SSet.horn.{u} n k).map φ h) (by
            rintro ⟨d, hd, f, y, hy⟩
            refine ⟨d, hd, φ.unop ≫ f, y, ?_⟩
            change X.map φ _q.2 = _
            rw [hy]
            simp)⟩ }
  have hsk_mono : ∀ m, skSub m ≤ skSub (m + 1) := fun m _ _ hq ↦
    ⟨hq.1, hq.2.imp id (fun ⟨d, hd, f, y, hy⟩ ↦ ⟨d, Nat.lt_succ_of_lt hd, f, y, hy⟩)⟩
  have hsk_le : ∀ m, skSub m ≤ relSub A := fun _ _ _ hq ↦ hq.1
  have hsk_zero : skSub 0 = relSubHorn.{u} A k := by
    ext U q; simp [skSub, relSubHorn]
  -- A simplex `x : X _⦋a⦌` that factors through some `d < m` has non-degenerate dimension `< m`.
  have hnondeg_lt : ∀ {a m : ℕ} (x : X _⦋a⦌),
      (∃ (d : ℕ) (_ : d < m) (f : ⦋a⦌ ⟶ ⦋d⦌) (y : X _⦋d⦌), x = X.map f.op y) →
      ∀ {d' : ℕ} (f' : ⦋a⦌ ⟶ ⦋d'⦌) [Epi f'] (y' : X.nonDegenerate d'),
        x = X.map f'.op y'.1 → d' < m := by
    rintro a m x ⟨d, hd, f, y, rfl⟩ d' f' hf' y' hy'
    obtain ⟨c, hc_le, e, he_epi, m_f, rfl, _⟩ := simplex_epi_factor f
    have : Epi e := he_epi
    obtain ⟨d'', g, hg_epi, z, hz⟩ := X.exists_nonDegenerate (X.map m_f.op y)
    have : Epi g := hg_epi
    have hle_c : d'' ≤ c := by
      have hsurj := SimplexCategory.epi_iff_surjective.1 hg_epi
      have hcard := Fintype.card_le_of_surjective g.toOrderHom hsurj
      simp only [Fintype.card_fin] at hcard; omega
    have hx_eq : X.map (e ≫ m_f).op y = X.map (e ≫ g).op z.1 := by
      have h1 : X.map (e ≫ m_f).op y = X.map e.op (X.map m_f.op y) := by simp
      have h2 : X.map (e ≫ g).op z.1 = X.map e.op (X.map g.op z.1) := by simp
      rw [h1, hz, h2]
    have heq : d' = d'' :=
      X.unique_nonDegenerate_dim (X.map (e ≫ m_f).op y) f' y' hy' (e ≫ g) z hx_eq
    omega
  -- Construct compatible lifts `L m : skSub m ⟶ Y` by recursion on `m`.
  let LiftAt (m : ℕ) :=
    { L : (skSub m : SSet.{u}) ⟶ Y //
      L ≫ p = SSet.Subcomplex.homOfLE (hsk_le m) ≫ v ∧
      SSet.Subcomplex.homOfLE (show relSubHorn.{u} A k ≤ skSub m from
        fun _ _ hq ↦ ⟨hq.1, Or.inl hq.2⟩) ≫ L = u }
  let baseLift : LiftAt 0 :=
    let L0 : (skSub 0 : SSet.{u}) ⟶ Y :=
      SSet.Subcomplex.homOfLE (show skSub 0 ≤ relSubHorn.{u} A k from le_of_eq hsk_zero) ≫ u
    ⟨L0, by rw [Category.assoc, sq.w]; rfl, by rw [← Category.assoc]; exact Category.id_comp u⟩
  let extendStep : ∀ (m : ℕ) (ih : LiftAt m),
      { ih' : LiftAt (m + 1) //
        ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub m).obj U),
          ih'.1.app U ⟨q.1, hsk_mono m U q.2⟩ = ih.1.app U q } := fun m ih ↦ by
        obtain ⟨Lm, hLm_v, hLm_u⟩ := ih
        -- For each non-degenerate `m`-simplex `y` of `X`, pull back `A` along `σ_y : Δ[m] ⟶ X`
        -- and lift `relSubBoundaryOrHorn G_y k ↪ relSub G_y` against `p`.
        let σy : X.nonDegenerate m → ((Δ[m] : SSet.{u}) ⟶ X) :=
          fun y ↦ SSet.yonedaEquiv.symm y.1
        let Gy : X.nonDegenerate m → Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u}) :=
          fun y i ↦
            { obj := fun U ↦ { β : (Δ[m] : SSet.{u}).obj U | (σy y).app U β ∈ (A i).obj U }
              map := fun {_U _V} φ β hβ ↦ by
                change (σy y).app _V ((Δ[m] : SSet.{u}).map φ β) ∈ (A i).obj _V
                have hnat : (σy y).app _V ((Δ[m] : SSet.{u}).map φ β) =
                    X.map φ ((σy y).app _U β) := by
                  simp
                rw [hnat]; exact (A i).map φ hβ }
        have hιy_mem : ∀ (y : X.nonDegenerate m) {U : SimplexCategoryᵒᵖ}
            (q : (relSub (Gy y)).obj U),
            (q.1.1, (σy y).app U q.1.2) ∈ (skSub (m + 1)).obj U := by
          intro y U q
          refine ⟨?_, Or.inr ⟨m, Nat.lt_succ_self m, SSet.stdSimplex.objEquiv q.1.2, y.1, ?_⟩⟩
          · intro i V φ hφ
            have hq := q.2 i φ hφ
            change X.map φ ((σy y).app U q.1.2) ∈ (A i).obj V
            have hnat : (σy y).app V ((Δ[m] : SSet.{u}).map φ q.1.2) =
                X.map φ ((σy y).app U q.1.2) := by
              simp
            rw [← hnat]; exact hq
          · change ((SSet.yonedaEquiv.symm y.1).app U q.1.2) = _
            rfl
        have hιy_bd : ∀ (y : X.nonDegenerate m) {U : SimplexCategoryᵒᵖ}
            (q : (relSubBoundaryOrHorn.{u} (Gy y) k).obj U),
            (q.1.1, (σy y).app U q.1.2) ∈ (skSub m).obj U := by
          intro y U q
          refine ⟨(hιy_mem y ⟨q.1, q.2.1⟩).1, ?_⟩
          rcases q.2.2 with h1 | h2
          · exact Or.inl h1
          · right
            obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range q.1.2).1 h2
            have hne : ¬ Epi (SSet.stdSimplex.objEquiv q.1.2) := by
              rw [SimplexCategory.epi_iff_surjective]
              intro hsurj; obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
            obtain ⟨c, _, e, _, g, hfac, hc_lt⟩ :=
              simplex_epi_factor (SSet.stdSimplex.objEquiv q.1.2)
            refine ⟨c, hc_lt hne, e, X.map g.op y.1, ?_⟩
            change X.map (SSet.stdSimplex.objEquiv q.1.2).op y.1 = _
            rw [hfac]
            simp
        let Ly : ∀ (y : X.nonDegenerate m),
            { L : (relSub (Gy y) : SSet.{u}) ⟶ Y //
              SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1) ≫ L =
                ({ app := fun U ↦ TypeCat.ofHom fun q ↦ ⟨(q.1.1, (σy y).app U q.1.2), hιy_bd y q⟩
                   naturality := fun U V φ ↦ by
                     apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                     · rfl
                     · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 } :
                  (relSubBoundaryOrHorn.{u} (Gy y) k : SSet.{u}) ⟶ (skSub m : SSet.{u})) ≫ Lm ∧
              L ≫ p =
                ({ app := fun U ↦ TypeCat.ofHom fun q ↦
                     ⟨(q.1.1, (σy y).app U q.1.2), (hιy_mem y q).1⟩
                   naturality := fun U V φ ↦ by
                     apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                     · rfl
                     · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 } :
                  (relSub (Gy y) : SSet.{u}) ⟶ (relSub A : SSet.{u})) ≫ v } := fun y ↦ by
          have hIA := relSub_stdSimplex_horn_mem_innerAnodyneExtensions k hk0 hkn (Gy y)
          haveI : HasLiftingProperty
              (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1)) p := hIA p hp
          let topMap : (relSubBoundaryOrHorn.{u} (Gy y) k : SSet.{u}) ⟶ (skSub m : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun q ↦ ⟨(q.1.1, (σy y).app U q.1.2), hιy_bd y q⟩
              naturality := fun U V φ ↦ by
                apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                · rfl
                · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 }
          let botMap : (relSub (Gy y) : SSet.{u}) ⟶ (relSub A : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun q ↦
                ⟨(q.1.1, (σy y).app U q.1.2), (hιy_mem y q).1⟩
              naturality := fun U V φ ↦ by
                apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                · rfl
                · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 }
          have hsqy : CommSq (topMap ≫ Lm)
              (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1)) p (botMap ≫ v) := by
            constructor
            rw [Category.assoc, hLm_v, ← Category.assoc, ← Category.assoc]
            congr 1
          exact ⟨hsqy.lift, hsqy.fac_left, hsqy.fac_right⟩
        -- Every simplex in `skSub (m + 1) \ skSub m` has non-degenerate dimension exactly `m`.
        have hdim_eq : ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub (m + 1)).obj U),
            q.1 ∉ (skSub m).obj U →
            ∃ (f : U.unop ⟶ ⦋m⦌) (_ : Epi f) (y : X.nonDegenerate m),
              q.1.2 = X.map f.op y.1 := by
          intro U q hnot
          obtain ⟨d', f', hf', y', hy'⟩ := X.exists_nonDegenerate q.1.2
          have : Epi f' := hf'
          have hd'_lt : d' < m + 1 := by
            rcases q.2.2 with h1 | h2
            · exact absurd ⟨q.2.1, Or.inl h1⟩ hnot
            · exact hnondeg_lt q.1.2 h2 f' y' hy'
          have hd'_not_lt : ¬ d' < m := fun hlt ↦
            hnot ⟨q.2.1, Or.inr ⟨d', hlt, f', y'.1, hy'⟩⟩
          have hd'_eq : d' = m := by omega
          subst hd'_eq
          exact ⟨f', hf', y', hy'⟩
        have hmem_Gy : ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub (m + 1)).obj U)
            (f : U.unop ⟶ ⦋m⦌) (y : X.nonDegenerate m),
            q.1.2 = X.map f.op y.1 →
            (q.1.1, SSet.stdSimplex.objEquiv.symm f) ∈ (relSub (Gy y)).obj U := by
          intro U q f y hy i V φ hφ
          have hq := q.2.1 i φ hφ
          change (σy y).app V ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) ∈ (A i).obj V
          have hnat : (σy y).app V ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) =
              X.map φ ((σy y).app U (SSet.stdSimplex.objEquiv.symm f)) := by
            simp
          rw [hnat]
          have hσf : (σy y).app U (SSet.stdSimplex.objEquiv.symm f) = q.1.2 := by
            rw [hy]; rfl
          rw [hσf]; exact hq
        let Lm1_app : ∀ (U : SimplexCategoryᵒᵖ), (skSub (m + 1)).obj U → Y.obj U := fun U q ↦
          if hq : q.1 ∈ (skSub m).obj U then
            Lm.app U ⟨q.1, hq⟩
          else
            let h := hdim_eq q hq
            let f := h.choose
            let y := h.choose_spec.choose_spec.choose
            let hy := h.choose_spec.choose_spec.choose_spec
            (Ly y).1.app U ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩
        let Lm1 : (skSub (m + 1) : SSet.{u}) ⟶ Y :=
          { app := fun U ↦ TypeCat.ofHom (Lm1_app U)
            naturality := fun U V φ ↦ by
              apply ConcreteCategory.hom_ext; intro q
              apply Eq.symm
              let q' : (skSub (m + 1)).obj V := (skSub (m + 1) : SSet.{u}).map φ q
              change Y.map φ (Lm1_app U q) = Lm1_app V q'
              dsimp only [Lm1_app]
              by_cases hq : q.1 ∈ (skSub m).obj U
              · have hq' : q'.1 ∈ (skSub m).obj V :=
                  (skSub m).map φ hq
                rw [dite_eq_left hq, dite_eq_left hq']
                have hnat := ConcreteCategory.congr_hom (Lm.naturality φ) ⟨q.1, hq⟩
                simp only [types_comp_apply] at hnat
                exact hnat.symm
              · rw [dite_eq_right hq]
                let h := hdim_eq q hq
                let f := h.choose
                have hf_epi : Epi f := h.choose_spec.choose
                let y := h.choose_spec.choose_spec.choose
                have hy : q.1.2 = X.map f.op y.1 := h.choose_spec.choose_spec.choose_spec
                have hnat_Ly : Y.map φ ((Ly y).1.app U
                    ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩) =
                    (Ly y).1.app V ((relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩) := by
                  simpa using (ConcreteCategory.congr_hom ((Ly y).1.naturality φ)
                    ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩).symm
                rw [hnat_Ly]
                have hmap_f : ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) =
                    SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f) := by
                  apply SSet.stdSimplex.ext; intro t; rfl
                have hq'2 : q'.1.2 = X.map (φ.unop ≫ f).op y.1 := by
                  change X.map φ q.1.2 = _
                  rw [hy]
                  simp
                by_cases hq' : q'.1 ∈ (skSub m).obj V
                · rw [dite_eq_left hq']
                  have hbd : (q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)) ∈
                      (relSubBoundaryOrHorn.{u} (Gy y) k).obj V := by
                    refine ⟨hmem_Gy q' (φ.unop ≫ f) y hq'2, ?_⟩
                    rcases hq'.2 with h1 | h2
                    · exact Or.inl h1
                    · right
                      have hne : ¬ Epi (φ.unop ≫ f) := fun he ↦ by
                        have : Epi (φ.unop ≫ f) := he
                        exact lt_irrefl m (hnondeg_lt q'.1.2 h2 (φ.unop ≫ f) y hq'2)
                      rw [SimplexCategory.epi_iff_surjective] at hne
                      unfold Function.Surjective at hne
                      push Not at hne
                      obtain ⟨j, hj⟩ := hne
                      exact (SSet.mem_boundary_iff_notMem_range _).2
                        ⟨j, fun ⟨t, ht⟩ ↦ hj t ht⟩
                  have hfac := ConcreteCategory.congr_hom
                    (NatTrans.congr_app (Ly y).2.1 V)
                    ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)), hbd⟩
                  have heq_arg : (relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩ =
                      ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)), hbd.1⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hmap_f
                  rw [heq_arg]
                  have hq'_eq : (⟨(q'.1.1, (σy y).app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f))),
                      hιy_bd y ⟨_, hbd⟩⟩ : (skSub m).obj V) = ⟨q'.1, hq'⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hq'2.symm
                  exact hfac.trans (congrArg (Lm.app V) hq'_eq)
                · rw [dite_eq_right hq']
                  let h' := hdim_eq q' hq'
                  let f' := h'.choose
                  have hf'_epi : Epi f' := h'.choose_spec.choose
                  let y' := h'.choose_spec.choose_spec.choose
                  have hy' : q'.1.2 = X.map f'.op y'.1 := h'.choose_spec.choose_spec.choose_spec
                  have hφf_epi : Epi (φ.unop ≫ f) := by
                    by_contra hne
                    obtain ⟨c, _, e, _, g, hfac, hc_lt⟩ := simplex_epi_factor (φ.unop ≫ f)
                    apply hq'
                    refine ⟨q'.2.1, Or.inr ⟨c, hc_lt hne, e, X.map g.op y.1, ?_⟩⟩
                    rw [hq'2, hfac]
                    simp
                  have : Epi (φ.unop ≫ f) := hφf_epi
                  have : Epi f' := hf'_epi
                  have hy_eq : y = y' :=
                    X.unique_nonDegenerate_simplex q'.1.2 (φ.unop ≫ f) y hq'2 f' y' hy'
                  have hf_eq : φ.unop ≫ f = f' :=
                    X.unique_nonDegenerate_map q'.1.2 (φ.unop ≫ f) y hq'2 f' y' hy'
                  have heq_arg : (relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩ =
                      ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)),
                        hmem_Gy q' (φ.unop ≫ f) y hq'2⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hmap_f
                  rw [heq_arg]
                  have hLy_eq : ∀ (y₁ y₂ : X.nonDegenerate m) (_ : y₁ = y₂)
                      (f₁ f₂ : V.unop ⟶ ⦋m⦌) (_ : f₁ = f₂)
                      (h₁ : q'.1.2 = X.map f₁.op y₁.1) (h₂ : q'.1.2 = X.map f₂.op y₂.1),
                      (Ly y₁).1.app V ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm f₁), hmem_Gy q' f₁ y₁ h₁⟩ =
                        (Ly y₂).1.app V ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm f₂), hmem_Gy q' f₂ y₂ h₂⟩ := by
                    rintro y₁ _ rfl f₁ _ rfl _ _; rfl
                  exact hLy_eq y y' hy_eq (φ.unop ≫ f) f' hf_eq hq'2 hy' }
        refine ⟨⟨Lm1, ?_, ?_⟩, ?_⟩
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
          change p.app U (Lm1_app U q) = v.app U ⟨q.1, q.2.1⟩
          dsimp only [Lm1_app]
          by_cases hq : q.1 ∈ (skSub m).obj U
          · simp only [hq, ↓reduceDIte]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hLm_v U) ⟨q.1, hq⟩
          · simp only [hq, ↓reduceDIte]
            let h := hdim_eq q hq
            let f := h.choose
            let y := h.choose_spec.choose_spec.choose
            have hy : q.1.2 = X.map f.op y.1 := h.choose_spec.choose_spec.choose_spec
            have hfac := ConcreteCategory.congr_hom
              (NatTrans.congr_app (Ly y).2.2 U)
              ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩
            have hq_eq : (⟨(q.1.1, (σy y).app U (SSet.stdSimplex.objEquiv.symm f)),
                (hιy_mem y ⟨_, hmem_Gy q f y hy⟩).1⟩ : (relSub A).obj U) = ⟨q.1, q.2.1⟩ := by
              apply Subtype.ext; apply Prod.ext
              · rfl
              · exact hy.symm
            exact hfac.trans (congrArg (v.app U) hq_eq)
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
          have hq : q.1 ∈ (skSub m).obj U := ⟨q.2.1, Or.inl q.2.2⟩
          change Lm1_app U ⟨q.1, hsk_mono m U hq⟩ = _
          dsimp only [Lm1_app]
          simp only [hq, ↓reduceDIte]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hLm_u U) q
        · intro U q
          change Lm1_app U ⟨q.1, hsk_mono m U q.2⟩ = _
          dsimp only [Lm1_app]
          simp only [q.2, ↓reduceDIte]
  let tower : ∀ m : ℕ, LiftAt m := Nat.rec baseLift (fun m ih ↦ (extendStep m ih).1)
  have hsk_le_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → skSub m₁ ≤ skSub m₂ := by
    intro m₁ m₂ hle U q hq
    exact ⟨hq.1, hq.2.imp id (fun ⟨d, hd, f, y, hy⟩ ↦ ⟨d, lt_of_lt_of_le hd hle, f, y, hy⟩)⟩
  have htower_compat : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {U : SimplexCategoryᵒᵖ}
      (q : (skSub m₁).obj U),
      (tower m₂).1.app U ⟨q.1, hsk_le_le hle U q.2⟩ = (tower m₁).1.app U q := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro U q; rfl
    | @step m₂ hle ih =>
      intro U q
      exact ((extendStep m₂ (tower m₂)).2 ⟨q.1, hsk_le_le hle U q.2⟩).trans (ih q)
  have hmem_self : ∀ {U : SimplexCategoryᵒᵖ} (q : (relSub A).obj U),
      q.1 ∈ (skSub (U.unop.len + 1)).obj U := fun {U} q ↦
    ⟨q.2, Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, q.1.2, by simp⟩⟩
  let L : (relSub A : SSet.{u}) ⟶ Y :=
    { app := fun U ↦ TypeCat.ofHom fun q ↦
        (tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro q
        let M := max (U.unop.len + 1) (V.unop.len + 1)
        have hU : U.unop.len + 1 ≤ M := le_max_left _ _
        have hV : V.unop.len + 1 ≤ M := le_max_right _ _
        have h1 : (tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩ =
            (tower M).1.app U ⟨q.1, hsk_le_le hU U (hmem_self q)⟩ :=
          (htower_compat hU ⟨q.1, hmem_self q⟩).symm
        have h2 : (tower (V.unop.len + 1)).1.app V
              ⟨((relSub A : SSet.{u}).map φ q).1, hmem_self ((relSub A : SSet.{u}).map φ q)⟩ =
            (tower M).1.app V ⟨((relSub A : SSet.{u}).map φ q).1,
              hsk_le_le hV V (hmem_self ((relSub A : SSet.{u}).map φ q))⟩ :=
          (htower_compat hV ⟨((relSub A : SSet.{u}).map φ q).1,
            hmem_self ((relSub A : SSet.{u}).map φ q)⟩).symm
        apply Eq.symm
        change Y.map φ ((tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩) =
          (tower (V.unop.len + 1)).1.app V
            ⟨((relSub A : SSet.{u}).map φ q).1, hmem_self ((relSub A : SSet.{u}).map φ q)⟩
        rw [h1, h2]
        exact (ConcreteCategory.congr_hom ((tower M).1.naturality φ)
          ⟨q.1, hsk_le_le hU U (hmem_self q)⟩).symm }
  refine ⟨⟨{
    l := L
    fac_left := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower (U.unop.len + 1)).2.2 U) q
    fac_right := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower (U.unop.len + 1)).2.1 U)
        ⟨q.1, hmem_self q⟩
  }⟩⟩


/-! ## Section 3: Special Outer-Horn Shuffle Filling for `qcatArrowCod`-coCartesian Edges -/

private lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- Generic extension step across a single horn pushout subcomplex inclusion `A ≤ B`. -/
private lemma extend_subcomplex_of_horn_pushout
    {X L : SSet.{u}} {A B : SSet.Subcomplex X} (hle : A ≤ B)
    {d : ℕ} (j : Fin (d + 3)) (tMap : (Δ[d + 2] : SSet.{u}) ⟶ X)
    (htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (Δ[d + 2] : SSet.{u}).obj U},
      tMap.app U y₁ = tMap.app U y₂ → y₁ = y₂)
    (htMap_mem_B : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[d + 2] : SSet.{u}).obj U),
      tMap.app U y ∈ B.obj U)
    (htMap_mem_A_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[d + 2] : SSet.{u}).obj U),
      tMap.app U y ∈ A.obj U ↔ y ∈ (SSet.horn.{u} (d + 2) j).obj U)
    (hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : B.obj U),
      x.1 ∉ A.obj U → ∃ y : (Δ[d + 2] : SSet.{u}).obj U, tMap.app U y = x.1)
    (u : (A : SSet.{u}) ⟶ L)
    (l : (Δ[d + 2] : SSet.{u}) ⟶ L)
    (hl : (SSet.horn.{u} (d + 2) j).ι ≫ l =
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
         naturality := fun {_U _V} φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } :
        (Λ[d + 2, j] : SSet.{u}) ⟶ (A : SSet.{u})) ≫ u) :
    ∃ u' : (B : SSet.{u}) ⟶ L, SSet.Subcomplex.homOfLE hle ≫ u' = u := by
  have hpo := isPushout_subcomplex_of_monic_cover hle (SSet.horn.{u} (d + 2) j) tMap
    htMap_inj htMap_mem_B htMap_mem_A_iff hsurj
  exact ⟨hpo.isColimit.desc (PushoutCocone.mk u l hl.symm),
    hpo.isColimit.fac (PushoutCocone.mk u l hl.symm) WalkingSpan.left⟩

/-- The subcomplex `(Λ[r + 2, 0] ⊗ Δ[1]) ∪ (Δ[r + 2] ⊗ {1})` of `Δ[r + 2] ⊗ Δ[1]`. -/
private def hornLeftProdSubcomplex (r : ℕ) :
    SSet.Subcomplex ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p | p.1 ∈ (SSet.horn.{u} (r + 2) 0).obj U ∨
          ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1 }
  map {_U _V} φ p hp := by
    rcases hp with h1 | h2
    · exact Or.inl ((SSet.horn.{u} (r + 2) 0).map φ h1)
    · exact Or.inr (fun t ↦ h2 (φ.unop.toOrderHom t))

/-- The leading edge `(0, 0) → (1, 0)` inside `hornLeftProdSubcomplex r`. -/
private def hornLeftProdLeadingEdge (r : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (hornLeftProdSubcomplex.{u} r : SSet.{u}) where
  app U := TypeCat.ofHom fun α ↦
    let p₁ : (Δ[r + 2] : SSet.{u}).obj U := (stdSimplexEdgeZeroOne r).app U α
    let p₂ : (Δ[1] : SSet.{u}).obj U :=
      SSet.stdSimplex.objEquiv.symm (simplexHom (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl))
    ⟨(p₁, p₂), Or.inl (by
      apply (SSet.mem_horn_iff_notMem_range p₁ 0).2
      refine ⟨Fin.last (r + 2), by simp, ?_⟩
      rintro ⟨t, ht⟩
      have hv := congrArg Fin.val ht
      have hlt : ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 < 2 :=
        ((SSet.stdSimplex.objEquiv α).toOrderHom t).2
      change ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 = r + 2 at hv
      omega)⟩
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext; apply Prod.ext
    · exact ConcreteCategory.congr_hom ((stdSimplexEdgeZeroOne r).naturality φ) α
    · apply SSet.stdSimplex.ext; intro t; rfl

/-- Helper: simplex `B_k : Δ[r + 2] ⟶ Δ[r + 2] ⊗ Δ[1]` (`1 ≤ k ≤ r + 1`) with image
`{(1, 0), ..., (k, 0), (k, 1), ..., (r + 2, 1)}`. -/
private def prismSimplexB (r k : ℕ) (hkr : k ≤ r + 1) :
    (Δ[r + 2] : SSet.{u}) ⟶ (Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  ssetProdLift
    (SSet.stdSimplex.map (simplexHom
      (fun t : Fin (r + 3) ↦ if h : t.1 < k then ⟨t.1 + 1, by omega⟩ else t)
      (fun t₁ t₂ h ↦ by
        by_cases h1 : t₁.1 < k <;> by_cases h2 : t₂.1 < k
        · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
        · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
        · exfalso; exact h1 (lt_of_le_of_lt h h2)
        · simp only [h1, h2, ↓reduceDIte]; exact h)))
    (SSet.stdSimplex.map (simplexHom
      (fun t : Fin (r + 3) ↦ if t.1 < k then (0 : Fin 2) else (1 : Fin 2))
      (fun t₁ t₂ h ↦ by
        by_cases h1 : t₁.1 < k <;> by_cases h2 : t₂.1 < k
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl
        · simp only [h1, h2, ↓reduceIte]; decide
        · exfalso; exact h1 (lt_of_le_of_lt h h2)
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl)))

private lemma prismSimplexB_fst_val (r k : ℕ) (hkr : k ≤ r + 1)
    {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) :
    ((SSet.stdSimplex.objEquiv ((prismSimplexB r k hkr).app U y).1).toOrderHom t).1 =
      if ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < k then
        ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 + 1
      else ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 := by
  change (if h : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < k then
    (⟨((SSet.stdSimplex.objEquiv y).toOrderHom t).1 + 1, by omega⟩ : Fin (r + 3))
    else (SSet.stdSimplex.objEquiv y).toOrderHom t).1 = _
  split_ifs <;> rfl

private lemma prismSimplexB_snd (r k : ℕ) (hkr : k ≤ r + 1)
    {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv ((prismSimplexB r k hkr).app U y).2).toOrderHom t =
      if ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < k then (0 : Fin 2) else 1 := rfl

/-- Helper: simplex `T_k : Δ[r + 3] ⟶ Δ[r + 2] ⊗ Δ[1]` (`k ≤ r + 2`) with image
`{(0, 0), ..., (k, 0), (k, 1), ..., (r + 2, 1)}`. -/
private def prismSimplexT (r k : ℕ) (hkr : k ≤ r + 2) :
    (Δ[r + 3] : SSet.{u}) ⟶ (Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  ssetProdLift
    (SSet.stdSimplex.map (simplexHom
      (fun t : Fin (r + 4) ↦ if h : t.1 ≤ k then ⟨t.1, by omega⟩ else ⟨t.1 - 1, by omega⟩)
      (fun t₁ t₂ h ↦ by
        by_cases h1 : t₁.1 ≤ k <;> by_cases h2 : t₂.1 ≤ k
        · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
        · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
        · exfalso; exact h1 (le_trans h h2)
        · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega))))
    (SSet.stdSimplex.map (simplexHom
      (fun t : Fin (r + 4) ↦ if t.1 ≤ k then (0 : Fin 2) else (1 : Fin 2))
      (fun t₁ t₂ h ↦ by
        by_cases h1 : t₁.1 ≤ k <;> by_cases h2 : t₂.1 ≤ k
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl
        · simp only [h1, h2, ↓reduceIte]; decide
        · exfalso; exact h1 (le_trans h h2)
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl)))

private lemma prismSimplexT_fst_val (r k : ℕ) (hkr : k ≤ r + 2)
    {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) :
    ((SSet.stdSimplex.objEquiv ((prismSimplexT r k hkr).app U y).1).toOrderHom t).1 =
      if ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ k then
        ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
      else ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 - 1 := by
  change (if h : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ k then
    (⟨((SSet.stdSimplex.objEquiv y).toOrderHom t).1, by omega⟩ : Fin (r + 3))
    else ⟨((SSet.stdSimplex.objEquiv y).toOrderHom t).1 - 1, by
      have := ((SSet.stdSimplex.objEquiv y).toOrderHom t).2; change _ < r + 4 at this; omega⟩).1 = _
  split_ifs <;> rfl

private lemma prismSimplexT_snd (r k : ℕ) (hkr : k ≤ r + 2)
    {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U) (t : Fin (U.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv ((prismSimplexT r k hkr).app U y).2).toOrderHom t =
      if ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ k then (0 : Fin 2) else 1 := rfl

/-- Helper: simplex `M_N : Δ[r + 2] ⟶ Δ[r + 2] ⊗ Δ[1]` sending `t ↦ (t, 0)`. -/
private def prismSimplexMN (r : ℕ) :
    (Δ[r + 2] : SSet.{u}) ⟶ (Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  ssetProdLift
    (𝟙 (Δ[r + 2] : SSet.{u}))
    (SSet.stdSimplex.map (simplexHom (fun _ ↦ (0 : Fin 2)) (fun _ _ _ ↦ le_rfl)))

private lemma prismSimplexB_inj (r k : ℕ) (hkr : k ≤ r + 1)
    {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (Δ[r + 2] : SSet.{u}).obj U}
    (h : (prismSimplexB r k hkr).app U y₁ = (prismSimplexB r k hkr).app U y₂) : y₁ = y₂ := by
  apply SSet.stdSimplex.ext; intro t
  have h1 := congrArg (fun p : ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U ↦
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1) h
  have h2 := congrArg (fun p : ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U ↦
    (SSet.stdSimplex.objEquiv p.2).toOrderHom t) h
  rw [prismSimplexB_fst_val, prismSimplexB_fst_val] at h1
  rw [prismSimplexB_snd, prismSimplexB_snd] at h2
  apply Fin.ext
  change ((SSet.stdSimplex.objEquiv y₁).toOrderHom t).1 = ((SSet.stdSimplex.objEquiv y₂).toOrderHom t).1
  by_cases ha : ((SSet.stdSimplex.objEquiv y₁).toOrderHom t).1 < k <;>
    by_cases hb : ((SSet.stdSimplex.objEquiv y₂).toOrderHom t).1 < k <;>
    simp only [ha, hb, ↓reduceIte] at h1 h2
  · omega
  · exact absurd h2 Fin.zero_ne_one
  · exact absurd h2.symm Fin.zero_ne_one
  · exact h1

private lemma prismSimplexT_inj (r k : ℕ) (hkr : k ≤ r + 2)
    {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (Δ[r + 3] : SSet.{u}).obj U}
    (h : (prismSimplexT r k hkr).app U y₁ = (prismSimplexT r k hkr).app U y₂) : y₁ = y₂ := by
  apply SSet.stdSimplex.ext; intro t
  have h1 := congrArg (fun p : ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U ↦
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1) h
  have h2 := congrArg (fun p : ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U ↦
    (SSet.stdSimplex.objEquiv p.2).toOrderHom t) h
  rw [prismSimplexT_fst_val, prismSimplexT_fst_val] at h1
  rw [prismSimplexT_snd, prismSimplexT_snd] at h2
  apply Fin.ext
  change ((SSet.stdSimplex.objEquiv y₁).toOrderHom t).1 = ((SSet.stdSimplex.objEquiv y₂).toOrderHom t).1
  by_cases ha : ((SSet.stdSimplex.objEquiv y₁).toOrderHom t).1 ≤ k <;>
    by_cases hb : ((SSet.stdSimplex.objEquiv y₂).toOrderHom t).1 ≤ k <;>
    simp only [ha, hb, ↓reduceIte] at h1 h2
  · exact h1
  · exact absurd h2 Fin.zero_ne_one
  · exact absurd h2.symm Fin.zero_ne_one
  · omega

private lemma prismSimplexMN_inj (r : ℕ)
    {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (Δ[r + 2] : SSet.{u}).obj U}
    (h : (prismSimplexMN r).app U y₁ = (prismSimplexMN r).app U y₂) : y₁ = y₂ :=
  congrArg Prod.fst h

/-- Stage 1 filtration: `prismSub1 r q` adds `B_1, ..., B_q` to `hornLeftProdSubcomplex r`. -/
private def prismSub1 (r q : ℕ) :
    SSet.Subcomplex ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p | p ∈ (hornLeftProdSubcomplex.{u} r).obj U ∨
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ∧
            ∀ t : Fin (U.unop.len + 1),
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1 ≠ 0 ∧
              ((SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 →
                ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1 ≤ k) ∧
              ((SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1 →
                k ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1) }
  map {_U _V} φ p hp := by
    rcases hp with h | ⟨k, hk1, hk2, hall⟩
    · exact Or.inl ((hornLeftProdSubcomplex.{u} r).map φ h)
    · exact Or.inr ⟨k, hk1, hk2, fun t ↦ hall (φ.unop.toOrderHom t)⟩

/-- Stage 2 filtration: `prismSub2 r q` adds `T_0, ..., T_{q-1}` to `prismSub1 r (r + 1)`. -/
private def prismSub2 (r q : ℕ) :
    SSet.Subcomplex ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p | p ∈ (prismSub1.{u} r (r + 1)).obj U ∨
          ∃ k : ℕ, k < q ∧
            ∀ t : Fin (U.unop.len + 1),
              ((SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 →
                ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1 ≤ k) ∧
              ((SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1 →
                k ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).1) }
  map {_U _V} φ p hp := by
    rcases hp with h | ⟨k, hk, hall⟩
    · exact Or.inl ((prismSub1.{u} r (r + 1)).map φ h)
    · exact Or.inr ⟨k, hk, fun t ↦ hall (φ.unop.toOrderHom t)⟩

/-- Stage 3 subcomplex: `prismSub2 r (r + 2) ∪ im(M_N)`. -/
private def prismSub3 (r : ℕ) :
    SSet.Subcomplex ((Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p | p ∈ (prismSub2.{u} r (r + 2)).obj U ∨
          ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 }
  map {_U _V} φ p hp := by
    rcases hp with h | h0
    · exact Or.inl ((prismSub2.{u} r (r + 2)).map φ h)
    · exact Or.inr (fun t ↦ h0 (φ.unop.toOrderHom t))

/-- Main theorem of Section 3: any map `(Λ[r + 2, 0] ⊗ Δ[1]) ∪ (Δ[r + 2] ⊗ {1}) ⟶ L`
into a quasicategory whose `(0, 0) → (1, 0)` edge is an equivalence extends to `Δ[r + 2] ⊗ Δ[1]`. -/
private lemma hornLeftProd_extension_of_edgeIsEquivalence
    {L : SSet.{u}} [SSet.Quasicategory L] (r : ℕ)
    (u : (hornLeftProdSubcomplex.{u} r : SSet.{u}) ⟶ L)
    (heq : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (hornLeftProdLeadingEdge r ≫ u)))) :
    ∃ H : (Δ[r + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ L,
      (hornLeftProdSubcomplex.{u} r).ι ≫ H = u := by
  -- Step 1: extend from `hornLeftProdSubcomplex r = prismSub1 r 0` to `prismSub1 r (r + 1)`.
  have h1 : ∀ (q : ℕ), q ≤ r + 1 →
      ∃ u₁ : (prismSub1.{u} r q : SSet.{u}) ⟶ L,
        SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub1.{u} r q from
          fun _ _ h ↦ Or.inl h) ≫ u₁ = u := by
    intro q
    induction q with
    | zero =>
        intro _
        have hle0 : prismSub1.{u} r 0 ≤ hornLeftProdSubcomplex.{u} r := by
          rintro U p (h | ⟨k, hk1, hk2, _⟩)
          · exact h
          · omega
        refine ⟨SSet.Subcomplex.homOfLE hle0 ≫ u, ?_⟩
        rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp, SSet.Subcomplex.homOfLE_refl,
          Category.id_comp]
    | succ q ih =>
        intro hq
        obtain ⟨uq, huq⟩ := ih (by omega)
        have hle : prismSub1.{u} r q ≤ prismSub1.{u} r (q + 1) := by
          rintro U p (h | ⟨k, hk1, hk2, hall⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k, hk1, by omega, hall⟩
        let j : Fin (r + 3) := ⟨q + 1, by omega⟩
        have hj0 : (0 : Fin (r + 3)) < j := Fin.lt_def.2 (by dsimp [j]; omega)
        have hjN : j < Fin.last (r + 2) := Fin.lt_def.2 (by dsimp [j]; omega)
        have hmemB : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U),
            (prismSimplexB r (q + 1) hq).app U y ∈ (prismSub1.{u} r (q + 1)).obj U := by
          intro U y
          refine Or.inr ⟨q + 1, by omega, le_rfl, fun t ↦ ?_⟩
          rw [prismSimplexB_fst_val, prismSimplexB_snd]
          set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
          by_cases ha : a < q + 1
          · simp only [ha, ↓reduceIte]
            exact ⟨by omega, fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
          · simp only [ha, ↓reduceIte]
            exact ⟨by omega, fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
        have hmemA : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U),
            (prismSimplexB r (q + 1) hq).app U y ∈ (prismSub1.{u} r q).obj U ↔
              y ∈ (SSet.horn.{u} (r + 2) j).obj U := by
          intro U y; constructor
          · intro hy
            apply (SSet.mem_horn_iff_notMem_range y j).2
            by_contra hall; push Not at hall
            rcases hy with (hhorn | h1) | ⟨k, hk1, hk2, hkall⟩
            · obtain ⟨i, hi0, hnot⟩ := (SSet.mem_horn_iff_notMem_range _ 0).1 hhorn
              have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
              by_cases hik : i.1 ≤ q + 1
              · obtain ⟨t, ht⟩ := hall ⟨i.1 - 1, by omega⟩ (by
                  intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
                apply hnot; refine ⟨t, Fin.ext ?_⟩
                change ((SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).1).toOrderHom t).1 = i.1
                rw [prismSimplexB_fst_val]
                have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 - 1 := congrArg Fin.val ht
                rw [ht1]; simp only [show i.1 - 1 < q + 1 by omega, ↓reduceIte]; omega
              · obtain ⟨t, ht⟩ := hall i (by
                  intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
                apply hnot; refine ⟨t, Fin.ext ?_⟩
                change ((SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).1).toOrderHom t).1 = i.1
                rw [prismSimplexB_fst_val]
                have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 := congrArg Fin.val ht
                rw [ht1]; simp only [show ¬ i.1 < q + 1 by omega, ↓reduceIte]
            · obtain ⟨t, ht⟩ := hall ⟨q, by omega⟩ (by
                intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
              have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = q := congrArg Fin.val ht
              have h0 := h1 t; rw [prismSimplexB_snd, ht1] at h0
              simp only [show q < q + 1 by omega, ↓reduceIte] at h0
              exact Fin.zero_ne_one h0
            · obtain ⟨t, ht⟩ := hall ⟨q, by omega⟩ (by
                intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
              have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = q := congrArg Fin.val ht
              have hle_k := (hkall t).2.1 (by
                rw [prismSimplexB_snd, ht1]; simp only [show q < q + 1 by omega, ↓reduceIte])
              rw [prismSimplexB_fst_val, ht1] at hle_k
              simp only [show q < q + 1 by omega, ↓reduceIte] at hle_k; omega
          · intro hy
            obtain ⟨i, hij, hnot⟩ := (SSet.mem_horn_iff_notMem_range y j).1 hy
            have hij' : i.1 ≠ q + 1 := fun h ↦ hij (Fin.ext h)
            by_cases hi_lt : i.1 < q
            · left; left
              apply (SSet.mem_horn_iff_notMem_range _ 0).2
              refine ⟨⟨i.1 + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
              rintro ⟨t, ht⟩
              have hv : ((SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).1).toOrderHom t).1 =
                  i.1 + 1 := congrArg Fin.val ht
              rw [prismSimplexB_fst_val] at hv
              by_cases ha : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < q + 1
              · simp only [ha, ↓reduceIte] at hv; exact hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
              · simp only [ha, ↓reduceIte] at hv; omega
            · by_cases hi_eq : i.1 = q
              · by_cases hq0 : q = 0
                · left; right; intro t
                  rw [prismSimplexB_snd]
                  have hne0 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ 0 := fun h ↦
                    hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
                  simp only [show ¬ ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < q + 1 by omega,
                    ↓reduceIte]
                · right; refine ⟨q, by omega, le_rfl, fun t ↦ ?_⟩
                  have hne : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ q := fun h ↦
                    hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
                  rw [prismSimplexB_fst_val, prismSimplexB_snd]
                  set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
                  by_cases ha : a < q + 1
                  · simp only [ha, ↓reduceIte]
                    exact ⟨by omega, fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
                  · simp only [ha, ↓reduceIte]
                    exact ⟨by omega, fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
              · left; left
                apply (SSet.mem_horn_iff_notMem_range _ 0).2
                refine ⟨i, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
                rintro ⟨t, ht⟩
                have hv : ((SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).1).toOrderHom t).1 =
                    i.1 := congrArg Fin.val ht
                rw [prismSimplexB_fst_val] at hv
                by_cases ha : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 < q + 1
                · simp only [ha, ↓reduceIte] at hv; omega
                · simp only [ha, ↓reduceIte] at hv; exact hnot ⟨t, Fin.ext hv⟩
        have hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : (prismSub1.{u} r (q + 1)).obj U),
            x.1 ∉ (prismSub1.{u} r q).obj U →
              ∃ y : (Δ[r + 2] : SSet.{u}).obj U, (prismSimplexB r (q + 1) hq).app U y = x.1 := by
          intro U x hnotA
          have hspec : ∀ t : Fin (U.unop.len + 1),
              ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 ≠ 0 ∧
              ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 →
                ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 ≤ q + 1) ∧
              ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 1 →
                q + 1 ≤ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1) := by
            rcases x.2 with h | ⟨k, hk1, hk2, hall⟩
            · exact absurd (Or.inl h) hnotA
            · by_cases hkq : k ≤ q
              · exact absurd (Or.inr ⟨k, hk1, hkq, hall⟩) hnotA
              · have hkeq : k = q + 1 := by omega
                subst hkeq; exact hall
          let y : (Δ[r + 2] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm (simplexHom
            (fun t ↦ if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
              ⟨((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 - 1, by
                have hlt := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
                change _ < r + 3 at hlt; omega⟩
            else (SSet.stdSimplex.objEquiv x.1.1).toOrderHom t)
            (fun t₁ t₂ h ↦ by
              have hm1 := (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone h
              have hm2 := (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone h
              have hs1 := hspec t₁; have hs2 := hspec t₂
              by_cases h1 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₁ = 0 <;>
                by_cases h2 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₂ = 0
              · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 (by omega)
              · have h2' := fin2_eq_one_of_ne_zero h2
                simp only [h1, h2, ↓reduceIte]
                have hle1 := hs1.2.1 h1; have hge2 := hs2.2.2 h2'
                exact Fin.mk_le_mk.2 (show ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t₁).1 - 1 ≤ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t₂).1 by omega)
              · exfalso
                have h1' := fin2_eq_one_of_ne_zero h1
                rw [h1', h2] at hm2; exact absurd hm2 (by decide)
              · simp only [h1, h2, ↓reduceIte]; exact hm1))
          refine ⟨y, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
            change ((SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).1).toOrderHom t).1 =
              ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1
            rw [prismSimplexB_fst_val]
            have hs := hspec t
            have hy_val : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 =
                if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
                  ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 - 1
                else ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 := by
              dsimp only [y]; rw [Equiv.apply_symm_apply]; change (if _ then _ else _ : Fin (r + 3)).1 = _; split_ifs <;> rfl
            rw [hy_val]
            by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
            · have hle1 := hs.2.1 h0; have hne0 := hs.1
              simp only [h0, ↓reduceIte, show ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 - 1 < q + 1 by omega]
              omega
            · have h1' := fin2_eq_one_of_ne_zero h0
              have hge1 := hs.2.2 h1'
              simp only [h0, ↓reduceIte, show ¬ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 < q + 1 by omega]
          · apply SSet.stdSimplex.ext; intro t
            change (SSet.stdSimplex.objEquiv ((prismSimplexB r (q + 1) hq).app U y).2).toOrderHom t =
              (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t
            rw [prismSimplexB_snd]
            have hs := hspec t
            have hy_val : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 =
                if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
                  ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 - 1
                else ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 := by
              dsimp only [y]; rw [Equiv.apply_symm_apply]; change (if _ then _ else _ : Fin (r + 3)).1 = _; split_ifs <;> rfl
            rw [hy_val]
            by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
            · have hle1 := hs.2.1 h0; have hne0 := hs.1
              simp only [h0, ↓reduceIte, show ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 - 1 < q + 1 by omega]
            · have h1' := fin2_eq_one_of_ne_zero h0
              have hge1 := hs.2.2 h1'
              simp only [h0, ↓reduceIte, show ¬ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 < q + 1 by omega]
              exact h1'.symm
        let topMap : (Λ[r + 2, j] : SSet.{u}) ⟶ (prismSub1.{u} r q : SSet.{u}) :=
          { app := fun U ↦ TypeCat.ofHom fun y ↦
              ⟨(prismSimplexB r (q + 1) hq).app U y.1, (hmemA y.1).2 y.2⟩
            naturality := fun {_U _V} φ ↦ by
              apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
              exact ConcreteCategory.congr_hom ((prismSimplexB r (q + 1) hq).naturality φ) y.1 }
        obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling (S := L) hj0 hjN (topMap ≫ uq)
        obtain ⟨u', hu'⟩ := extend_subcomplex_of_horn_pushout hle j (prismSimplexB r (q + 1) hq)
          (prismSimplexB_inj r (q + 1) hq) hmemB hmemA hsurj uq l hl.symm
        refine ⟨u', ?_⟩
        have hcomp : SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub1.{u} r (q + 1) from
            fun _ _ h ↦ Or.inl h) =
          SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub1.{u} r q from
            fun _ _ h ↦ Or.inl h) ≫ SSet.Subcomplex.homOfLE hle := rfl
        rw [hcomp, Category.assoc, hu', huq]
  obtain ⟨u₁, hu₁⟩ := h1 (r + 1) le_rfl
  -- Step 2: extend from `prismSub1 r (r + 1) = prismSub2 r 0` to `prismSub2 r (r + 2)`.
  have h2 : ∀ (q : ℕ), q ≤ r + 2 →
      ∃ u₂ : (prismSub2.{u} r q : SSet.{u}) ⟶ L,
        SSet.Subcomplex.homOfLE (show prismSub1.{u} r (r + 1) ≤ prismSub2.{u} r q from
          fun _ _ h ↦ Or.inl h) ≫ u₂ = u₁ := by
    intro q
    induction q with
    | zero =>
        intro _
        have hle0 : prismSub2.{u} r 0 ≤ prismSub1.{u} r (r + 1) := by
          rintro U p (h | ⟨k, hk, _⟩)
          · exact h
          · omega
        refine ⟨SSet.Subcomplex.homOfLE hle0 ≫ u₁, ?_⟩
        rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp, SSet.Subcomplex.homOfLE_refl,
          Category.id_comp]
    | succ q ih =>
        intro hq
        obtain ⟨uq, huq⟩ := ih (by omega)
        have hle : prismSub2.{u} r q ≤ prismSub2.{u} r (q + 1) := by
          rintro U p (h | ⟨k, hk, hall⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k, by omega, hall⟩
        let j : Fin (r + 4) := ⟨q + 1, by omega⟩
        have hj0 : (0 : Fin (r + 4)) < j := Fin.lt_def.2 (by dsimp [j]; omega)
        have hjN : j < Fin.last (r + 3) := Fin.lt_def.2 (by dsimp [j]; omega)
        have hq' : q ≤ r + 2 := by omega
        have hmemB : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U),
            (prismSimplexT r q hq').app U y ∈ (prismSub2.{u} r (q + 1)).obj U := by
          intro U y
          refine Or.inr ⟨q, Nat.lt_succ_self q, fun t ↦ ?_⟩
          rw [prismSimplexT_fst_val, prismSimplexT_snd]
          set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
          by_cases ha : a ≤ q
          · simp only [ha, ↓reduceIte]
            exact ⟨fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
          · simp only [ha, ↓reduceIte]
            exact ⟨fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
        have hmemA : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U),
            (prismSimplexT r q hq').app U y ∈ (prismSub2.{u} r q).obj U ↔
              y ∈ (SSet.horn.{u} (r + 3) j).obj U := by
          intro U y; constructor
          · intro hy
            apply (SSet.mem_horn_iff_notMem_range y j).2
            by_contra hall; push Not at hall
            rcases hy with ((hhorn | h1) | ⟨k, hk1, hk2, hkall⟩) | ⟨k, hk, hkall⟩
            · obtain ⟨i, hi0, hnot⟩ := (SSet.mem_horn_iff_notMem_range _ 0).1 hhorn
              by_cases hik : i.1 ≤ q
              · obtain ⟨t, ht⟩ := hall ⟨i.1, by omega⟩ (by
                  intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
                apply hnot; refine ⟨t, Fin.ext ?_⟩
                change ((SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).1).toOrderHom t).1 = i.1
                rw [prismSimplexT_fst_val]
                have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 := congrArg Fin.val ht
                rw [ht1]; simp only [hik, ↓reduceIte]
              · obtain ⟨t, ht⟩ := hall ⟨i.1 + 1, by omega⟩ (by
                  intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
                apply hnot; refine ⟨t, Fin.ext ?_⟩
                change ((SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).1).toOrderHom t).1 = i.1
                rw [prismSimplexT_fst_val]
                have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 + 1 := congrArg Fin.val ht
                rw [ht1]; simp only [show ¬ i.1 + 1 ≤ q by omega, ↓reduceIte]; omega
            · obtain ⟨t, ht⟩ := hall 0 (Fin.ne_of_val_ne (by dsimp [j]; omega))
              have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = 0 := congrArg Fin.val ht
              have h0 := h1 t; rw [prismSimplexT_snd, ht1] at h0
              simp only [Nat.zero_le, ↓reduceIte] at h0; exact Fin.zero_ne_one h0
            · obtain ⟨t, ht⟩ := hall 0 (Fin.ne_of_val_ne (by dsimp [j]; omega))
              have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = 0 := congrArg Fin.val ht
              have hne0 := (hkall t).1; rw [prismSimplexT_fst_val, ht1] at hne0
              simp only [Nat.zero_le, ↓reduceIte] at hne0; exact hne0 rfl
            · obtain ⟨t, ht⟩ := hall ⟨q, by omega⟩ (by
                intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega)
              have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = q := congrArg Fin.val ht
              have hle_k := (hkall t).1 (by
                rw [prismSimplexT_snd, ht1]; simp only [le_refl, ↓reduceIte])
              rw [prismSimplexT_fst_val, ht1] at hle_k
              simp only [le_refl, ↓reduceIte] at hle_k; omega
          · intro hy
            obtain ⟨i, hij, hnot⟩ := (SSet.mem_horn_iff_notMem_range y j).1 hy
            have hij' : i.1 ≠ q + 1 := fun h ↦ hij (Fin.ext h)
            by_cases hi0 : i.1 = 0
            · by_cases hq0 : q = 0
              · left; left; right; intro t
                rw [prismSimplexT_snd]
                have hne0 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ 0 := fun h ↦
                  hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
                simp only [show ¬ ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ q by omega,
                  ↓reduceIte]
              · left; right; refine ⟨q, by omega, by omega, fun t ↦ ?_⟩
                have hne0 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ 0 := fun h ↦
                  hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
                rw [prismSimplexT_fst_val, prismSimplexT_snd]
                set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
                by_cases ha : a ≤ q
                · simp only [ha, ↓reduceIte]
                  exact ⟨by omega, fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
                · simp only [ha, ↓reduceIte]
                  exact ⟨by omega, fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
            · by_cases hi_lt : i.1 < q
              · left; left; left
                apply (SSet.mem_horn_iff_notMem_range _ 0).2
                refine ⟨⟨i.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
                rintro ⟨t, ht⟩
                have hv : ((SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).1).toOrderHom t).1 =
                    i.1 := congrArg Fin.val ht
                rw [prismSimplexT_fst_val] at hv
                by_cases ha : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ q
                · simp only [ha, ↓reduceIte] at hv; exact hnot ⟨t, Fin.ext hv⟩
                · simp only [ha, ↓reduceIte] at hv; omega
              · by_cases hi_eq : i.1 = q
                · right; refine ⟨q - 1, by omega, fun t ↦ ?_⟩
                  have hne : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ q := fun h ↦
                    hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
                  rw [prismSimplexT_fst_val, prismSimplexT_snd]
                  set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
                  by_cases ha : a ≤ q
                  · simp only [ha, ↓reduceIte]
                    exact ⟨fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
                  · simp only [ha, ↓reduceIte]
                    exact ⟨fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
                · left; left; left
                  apply (SSet.mem_horn_iff_notMem_range _ 0).2
                  refine ⟨⟨i.1 - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
                  rintro ⟨t, ht⟩
                  have hv : ((SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).1).toOrderHom t).1 =
                      i.1 - 1 := congrArg Fin.val ht
                  rw [prismSimplexT_fst_val] at hv
                  by_cases ha : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ q
                  · simp only [ha, ↓reduceIte] at hv; omega
                  · simp only [ha, ↓reduceIte] at hv; exact hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
        have hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : (prismSub2.{u} r (q + 1)).obj U),
            x.1 ∉ (prismSub2.{u} r q).obj U →
              ∃ y : (Δ[r + 3] : SSet.{u}).obj U, (prismSimplexT r q hq').app U y = x.1 := by
          intro U x hnotA
          have hspec : ∀ t : Fin (U.unop.len + 1),
              ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 →
                ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 ≤ q) ∧
              ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 1 →
                q ≤ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1) := by
            rcases x.2 with h | ⟨k, hk, hall⟩
            · exact absurd (Or.inl h) hnotA
            · by_cases hkq : k < q
              · exact absurd (Or.inr ⟨k, hkq, hall⟩) hnotA
              · have hkeq : k = q := by omega
                subst hkeq; exact hall
          let y : (Δ[r + 3] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm (simplexHom
            (fun t ↦ if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
              ⟨((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1, by
                have hlt := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
                change _ < r + 3 at hlt; omega⟩
            else ⟨((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 + 1, by
              have hlt := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
              change _ < r + 3 at hlt; omega⟩)
            (fun t₁ t₂ h ↦ by
              have hm1 := (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone h
              have hm2 := (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone h
              have hs1 := hspec t₁; have hs2 := hspec t₂
              by_cases h1 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₁ = 0 <;>
                by_cases h2 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₂ = 0
              · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 hm1
              · have h2' := fin2_eq_one_of_ne_zero h2
                simp only [h1, h2, ↓reduceIte]
                have := hs1.1 h1; have := hs2.2 h2'; exact Fin.mk_le_mk.2 (by omega)
              · exfalso
                have h1' := fin2_eq_one_of_ne_zero h1
                rw [h1', h2] at hm2; exact absurd hm2 (by decide)
              · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 (by omega)))
          have hy_val : ∀ t, ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 =
              if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
                ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1
              else ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 + 1 := fun t ↦ by
            dsimp only [y]; rw [Equiv.apply_symm_apply]; change (if _ then _ else _ : Fin (r + 4)).1 = _; split_ifs <;> rfl
          refine ⟨y, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
            change ((SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).1).toOrderHom t).1 =
              ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1
            rw [prismSimplexT_fst_val, hy_val]
            have hs := hspec t
            by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
            · have hle1 := hs.1 h0; simp only [h0, ↓reduceIte, hle1]
            · have h1' := fin2_eq_one_of_ne_zero h0
              have hge1 := hs.2 h1'
              simp only [h0, ↓reduceIte, show ¬ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 + 1 ≤ q by omega]
              omega
          · apply SSet.stdSimplex.ext; intro t
            change (SSet.stdSimplex.objEquiv ((prismSimplexT r q hq').app U y).2).toOrderHom t =
              (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t
            rw [prismSimplexT_snd, hy_val]
            have hs := hspec t
            by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
            · have hle1 := hs.1 h0; simp only [h0, ↓reduceIte, hle1]
            · have h1' := fin2_eq_one_of_ne_zero h0
              have hge1 := hs.2 h1'
              simp only [h0, ↓reduceIte, show ¬ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 + 1 ≤ q by omega]
              exact h1'.symm
        let topMap : (Λ[r + 3, j] : SSet.{u}) ⟶ (prismSub2.{u} r q : SSet.{u}) :=
          { app := fun U ↦ TypeCat.ofHom fun y ↦
              ⟨(prismSimplexT r q hq').app U y.1, (hmemA y.1).2 y.2⟩
            naturality := fun {_U _V} φ ↦ by
              apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
              exact ConcreteCategory.congr_hom ((prismSimplexT r q hq').naturality φ) y.1 }
        obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling (S := L) hj0 hjN (topMap ≫ uq)
        obtain ⟨u', hu'⟩ := extend_subcomplex_of_horn_pushout hle j (prismSimplexT r q hq')
          (prismSimplexT_inj r q hq') hmemB hmemA hsurj uq l hl.symm
        refine ⟨u', ?_⟩
        have hcomp : SSet.Subcomplex.homOfLE (show prismSub1.{u} r (r + 1) ≤ prismSub2.{u} r (q + 1) from
            fun _ _ h ↦ Or.inl h) =
          SSet.Subcomplex.homOfLE (show prismSub1.{u} r (r + 1) ≤ prismSub2.{u} r q from
            fun _ _ h ↦ Or.inl h) ≫ SSet.Subcomplex.homOfLE hle := rfl
        rw [hcomp, Category.assoc, hu', huq]
  obtain ⟨u₂, hu₂⟩ := h2 (r + 2) le_rfl
  have hu₂_base : SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub2.{u} r (r + 2) from
      fun _ _ h ↦ Or.inl (Or.inl h)) ≫ u₂ = u := by
    have hcomp : SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub2.{u} r (r + 2) from
        fun _ _ h ↦ Or.inl (Or.inl h)) =
      SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub1.{u} r (r + 1) from
        fun _ _ h ↦ Or.inl h) ≫
      SSet.Subcomplex.homOfLE (show prismSub1.{u} r (r + 1) ≤ prismSub2.{u} r (r + 2) from
        fun _ _ h ↦ Or.inl h) := rfl
    rw [hcomp, Category.assoc, hu₂, hu₁]
  -- Step 3: first special left outer horn `M_N : Δ[r + 2] ⟶ Δ[r + 2] ⊗ Δ[1]`.
  have hle3 : prismSub2.{u} r (r + 2) ≤ prismSub3.{u} r := fun _ _ h ↦ Or.inl h
  have hmemB3 : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U),
      (prismSimplexMN r).app U y ∈ (prismSub3.{u} r).obj U :=
    fun {_} _ ↦ Or.inr (fun _ ↦ rfl)
  have hmemA3 : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 2] : SSet.{u}).obj U),
      (prismSimplexMN r).app U y ∈ (prismSub2.{u} r (r + 2)).obj U ↔
        y ∈ (SSet.horn.{u} (r + 2) 0).obj U := by
    intro U y; constructor
    · intro hy
      apply (SSet.mem_horn_iff_notMem_range y 0).2
      by_contra hall; push Not at hall
      rcases hy with ((hhorn | h1) | ⟨k, _, hk2, hkall⟩) | ⟨k, hk, hkall⟩
      · obtain ⟨i, hi0, hnot⟩ := (SSet.mem_horn_iff_notMem_range _ 0).1 hhorn
        exact hnot (hall i hi0)
      · obtain ⟨t, _⟩ := hall (Fin.last (r + 2)) (by simp)
        exact Fin.zero_ne_one (h1 t)
      · obtain ⟨t, ht⟩ := hall (Fin.last (r + 2)) (by simp)
        have hle_k := (hkall t).2.1 rfl
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = r + 2 := congrArg Fin.val ht
        change ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ k at hle_k
        omega
      · obtain ⟨t, ht⟩ := hall (Fin.last (r + 2)) (by simp)
        have hle_k := (hkall t).1 rfl
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = r + 2 := congrArg Fin.val ht
        change ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ k at hle_k
        omega
    · intro hy; exact Or.inl (Or.inl (Or.inl hy))
  have hsurj3 : ∀ {U : SimplexCategoryᵒᵖ} (x : (prismSub3.{u} r).obj U),
      x.1 ∉ (prismSub2.{u} r (r + 2)).obj U →
        ∃ y : (Δ[r + 2] : SSet.{u}).obj U, (prismSimplexMN r).app U y = x.1 := by
    intro U x hnot
    rcases x.2 with h | h0
    · exact absurd h hnot
    · refine ⟨x.1.1, Prod.ext rfl ?_⟩
      apply SSet.stdSimplex.ext; intro t; exact (h0 t).symm
  let topMap3 : (Λ[r + 2, 0] : SSet.{u}) ⟶ (prismSub2.{u} r (r + 2) : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨(prismSimplexMN r).app U y.1, (hmemA3 y.1).2 y.2⟩
      naturality := fun {_U _V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((prismSimplexMN r).naturality φ) y.1 }
  have hedge3 : specialLeftHornEdge (topMap3 ≫ u₂) =
      SSet.yonedaEquiv (hornLeftProdLeadingEdge r ≫ u) := by
    unfold specialLeftHornEdge
    rw [← hu₂_base, ← Category.assoc, ← Category.assoc]
    have hlead : specialLeftHornLeadingEdge r ≫ topMap3 =
        hornLeftProdLeadingEdge r ≫ SSet.Subcomplex.homOfLE
          (show hornLeftProdSubcomplex.{u} r ≤ prismSub2.{u} r (r + 2) from
            fun _ _ h ↦ Or.inl (Or.inl h)) := by
      apply (cancel_mono (prismSub2.{u} r (r + 2)).ι).1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro α
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro t <;> rfl
    rw [hlead]
  obtain ⟨l3, hl3⟩ := hasAllSpecialLeftHornFillers_direct L r (topMap3 ≫ u₂) (by rw [hedge3]; exact heq)
  obtain ⟨u₃, hu₃⟩ := extend_subcomplex_of_horn_pushout hle3 0 (prismSimplexMN r)
    (prismSimplexMN_inj r) hmemB3 hmemA3 hsurj3 u₂ l3 hl3
  have hu₃_base : SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub3.{u} r from
      fun _ _ h ↦ Or.inl (Or.inl (Or.inl h))) ≫ u₃ = u := by
    have hcomp : SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub3.{u} r from
        fun _ _ h ↦ Or.inl (Or.inl (Or.inl h))) =
      SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub2.{u} r (r + 2) from
        fun _ _ h ↦ Or.inl (Or.inl h)) ≫ SSet.Subcomplex.homOfLE hle3 := rfl
    rw [hcomp, Category.assoc, hu₃, hu₂_base]
  -- Step 4: second special left outer horn `T_N : Δ[r + 3] ⟶ Δ[r + 2] ⊗ Δ[1]`.
  have hle4 : prismSub3.{u} r ≤ (⊤ : SSet.Subcomplex _) := fun _ _ _ ↦ trivial
  have hmemB4 : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U),
      (prismSimplexT r (r + 2) le_rfl).app U y ∈ (⊤ : SSet.Subcomplex _).obj U :=
    fun {_} _ ↦ trivial
  have hmemA4 : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r + 3] : SSet.{u}).obj U),
      (prismSimplexT r (r + 2) le_rfl).app U y ∈ (prismSub3.{u} r).obj U ↔
        y ∈ (SSet.horn.{u} (r + 3) 0).obj U := by
    intro U y; constructor
    · intro hy
      apply (SSet.mem_horn_iff_notMem_range y 0).2
      by_contra hall; push Not at hall
      rcases hy with (((hhorn | h1) | ⟨k, _, hk2, hkall⟩) | ⟨k, hk, hkall⟩) | h0
      · obtain ⟨i, hi0, hnot⟩ := (SSet.mem_horn_iff_notMem_range _ 0).1 hhorn
        obtain ⟨t, ht⟩ := hall ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by
          intro h; exact hi0 (Fin.ext h)))
        apply hnot; refine ⟨t, Fin.ext ?_⟩
        change ((SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U y).1).toOrderHom t).1 = i.1
        rw [prismSimplexT_fst_val]
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 := congrArg Fin.val ht
        rw [ht1]; simp only [show i.1 ≤ r + 2 by omega, ↓reduceIte]
      · obtain ⟨t, ht⟩ := hall ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = 1 := congrArg Fin.val ht
        have h' := h1 t; rw [prismSimplexT_snd, ht1] at h'
        simp only [show 1 ≤ r + 2 by omega, ↓reduceIte] at h'
        exact Fin.zero_ne_one h'
      · obtain ⟨t, ht⟩ := hall ⟨r + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = r + 2 := congrArg Fin.val ht
        have hle_k := (hkall t).2.1 (by
          rw [prismSimplexT_snd, ht1]; simp only [le_refl, ↓reduceIte])
        rw [prismSimplexT_fst_val, ht1] at hle_k
        simp only [le_refl, ↓reduceIte] at hle_k; omega
      · obtain ⟨t, ht⟩ := hall ⟨r + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = r + 2 := congrArg Fin.val ht
        have hle_k := (hkall t).1 (by
          rw [prismSimplexT_snd, ht1]; simp only [le_refl, ↓reduceIte])
        rw [prismSimplexT_fst_val, ht1] at hle_k
        simp only [le_refl, ↓reduceIte] at hle_k; omega
      · obtain ⟨t, ht⟩ := hall (Fin.last (r + 3)) (by simp)
        have ht1 : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = r + 3 := congrArg Fin.val ht
        have h' := h0 t; rw [prismSimplexT_snd, ht1] at h'
        simp only [show ¬ r + 3 ≤ r + 2 by omega, ↓reduceIte] at h'
        exact Fin.zero_ne_one h'.symm
    · intro hy
      obtain ⟨i, hi0, hnot⟩ := (SSet.mem_horn_iff_notMem_range y 0).1 hy
      have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      by_cases hi_last : i.1 = r + 3
      · right; intro t
        rw [prismSimplexT_snd]
        have hne : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ r + 3 := fun h ↦
          hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
        have hlt : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ r + 2 := by
          have h2 := ((SSet.stdSimplex.objEquiv y).toOrderHom t).2
          change _ < r + 4 at h2; omega
        simp only [hlt, ↓reduceIte]
      · by_cases hi_pen : i.1 = r + 2
        · left; right; refine ⟨r + 1, Nat.lt_succ_self (r + 1), fun t ↦ ?_⟩
          have hne : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≠ r + 2 := fun h ↦
            hnot ⟨t, Fin.ext (show ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 = i.1 by omega)⟩
          rw [prismSimplexT_fst_val, prismSimplexT_snd]
          set a := ((SSet.stdSimplex.objEquiv y).toOrderHom t).1
          by_cases ha : a ≤ r + 2
          · simp only [ha, ↓reduceIte]
            exact ⟨fun _ ↦ by omega, fun h ↦ absurd h Fin.zero_ne_one⟩
          · simp only [ha, ↓reduceIte]
            exact ⟨fun h ↦ absurd h.symm Fin.zero_ne_one, fun _ ↦ by omega⟩
        · left; left; left; left
          apply (SSet.mem_horn_iff_notMem_range _ 0).2
          refine ⟨⟨i.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          rintro ⟨t, ht⟩
          have hv : ((SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U y).1).toOrderHom t).1 =
              i.1 := congrArg Fin.val ht
          rw [prismSimplexT_fst_val] at hv
          by_cases ha : ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 ≤ r + 2
          · simp only [ha, ↓reduceIte] at hv; exact hnot ⟨t, Fin.ext hv⟩
          · simp only [ha, ↓reduceIte] at hv
            have h2 := ((SSet.stdSimplex.objEquiv y).toOrderHom t).2
            change _ < r + 4 at h2; omega
  have hsurj4 : ∀ {U : SimplexCategoryᵒᵖ} (x : (⊤ : SSet.Subcomplex _).obj U),
      x.1 ∉ (prismSub3.{u} r).obj U →
        ∃ y : (Δ[r + 3] : SSet.{u}).obj U, (prismSimplexT r (r + 2) le_rfl).app U y = x.1 := by
    intro U x hnot
    have hspec : ∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 1 →
          ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 = r + 2 := by
      have hex0 : ∃ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 := by
        by_contra hall; push Not at hall
        apply hnot; left; left; left; right; intro t
        exact fin2_eq_one_of_ne_zero (hall t)
      let S0 := Finset.univ.filter (fun t : Fin (U.unop.len + 1) ↦
        (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0)
      have hS0_ne : S0.Nonempty := by
        obtain ⟨t, ht⟩ := hex0; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      let tMax := S0.max' hS0_ne
      have htMax0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom tMax = 0 :=
        (Finset.mem_filter.1 (Finset.max'_mem S0 hS0_ne)).2
      let kMax := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom tMax).1
      have hkMax_eq : kMax = r + 2 := by
        by_contra hne
        have hlt : kMax < r + 2 := by
          have h2 := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom tMax).2
          change _ < r + 3 at h2; omega
        apply hnot; left; right; refine ⟨kMax, hlt, fun t ↦ ⟨?_, ?_⟩⟩
        · intro ht0
          have hle : t ≤ tMax := Finset.le_max' S0 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0⟩)
          exact (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone hle
        · intro ht1
          have hge : tMax ≤ t := by
            by_contra hlt'
            have hm := (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone (le_of_not_ge hlt')
            rw [ht1, htMax0] at hm; exact absurd hm (by decide)
          exact (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone hge
      intro t ht1
      have hge : tMax ≤ t := by
        by_contra hlt'
        have hm := (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone (le_of_not_ge hlt')
        rw [ht1, htMax0] at hm; exact absurd hm (by decide)
      have hle := (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone hge
      have hlt2 := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
      change _ < r + 3 at hlt2
      change kMax ≤ ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 at hle
      omega
    let y : (Δ[r + 3] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm (simplexHom
      (fun t ↦ if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
        ⟨((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1, by
          have hlt := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
          change _ < r + 3 at hlt; omega⟩
      else Fin.last (r + 3))
      (fun t₁ t₂ h ↦ by
        have hm1 := (SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone h
        have hm2 := (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone h
        by_cases h1 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₁ = 0 <;>
          by_cases h2 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t₂ = 0
        · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 hm1
        · simp only [h1, h2, ↓reduceIte]; exact Fin.le_last _
        · exfalso
          have h1' := fin2_eq_one_of_ne_zero h1
          rw [h1', h2] at hm2; exact absurd hm2 (by decide)
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl))
    have hy_val : ∀ t, ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 =
        if (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0 then
          ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1
        else r + 3 := fun t ↦ by
      dsimp only [y]; rw [Equiv.apply_symm_apply]; change (if _ then _ else _ : Fin (r + 4)).1 = _; split_ifs <;> rfl
    refine ⟨y, Prod.ext ?_ ?_⟩
    · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
      change ((SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U y).1).toOrderHom t).1 =
        ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1
      rw [prismSimplexT_fst_val, hy_val]
      by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
      · have hle : ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 ≤ r + 2 := by
          have h2 := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
          change _ < r + 3 at h2; omega
        simp only [h0, ↓reduceIte, hle]
      · have h1' := fin2_eq_one_of_ne_zero h0
        have heq := hspec t h1'
        simp only [h0, ↓reduceIte, show ¬ r + 3 ≤ r + 2 by omega]; omega
    · apply SSet.stdSimplex.ext; intro t
      change (SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U y).2).toOrderHom t =
        (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t
      rw [prismSimplexT_snd, hy_val]
      by_cases h0 : (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t = 0
      · have hle : ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).1 ≤ r + 2 := by
          have h2 := ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t).2
          change _ < r + 3 at h2; omega
        simp only [h0, ↓reduceIte, hle]
      · have h1' := fin2_eq_one_of_ne_zero h0
        simp only [h0, ↓reduceIte, show ¬ r + 3 ≤ r + 2 by omega]
        exact h1'.symm
  let topMap4 : (Λ[r + 3, 0] : SSet.{u}) ⟶ (prismSub3.{u} r : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦
        ⟨(prismSimplexT r (r + 2) le_rfl).app U y.1, (hmemA4 y.1).2 y.2⟩
      naturality := fun {_U _V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((prismSimplexT r (r + 2) le_rfl).naturality φ) y.1 }
  have hedge4 : specialLeftHornEdge (topMap4 ≫ u₃) =
      SSet.yonedaEquiv (hornLeftProdLeadingEdge r ≫ u) := by
    unfold specialLeftHornEdge
    rw [← hu₃_base, ← Category.assoc, ← Category.assoc]
    have hlead : specialLeftHornLeadingEdge (r + 1) ≫ topMap4 =
        hornLeftProdLeadingEdge r ≫ SSet.Subcomplex.homOfLE
          (show hornLeftProdSubcomplex.{u} r ≤ prismSub3.{u} r from
            fun _ _ h ↦ Or.inl (Or.inl (Or.inl h))) := by
      apply (cancel_mono (prismSub3.{u} r).ι).1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro α
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro t
      · apply Fin.ext
        change ((SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U
          ((stdSimplexEdgeZeroOne (r + 1)).app U α)).1).toOrderHom t).1 = _
        rw [prismSimplexT_fst_val]
        have hlt : ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 < 2 :=
          ((SSet.stdSimplex.objEquiv α).toOrderHom t).2
        have h01 : ((SSet.stdSimplex.objEquiv ((stdSimplexEdgeZeroOne (r + 1)).app U α)).toOrderHom t).1 =
            ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 := rfl
        rw [h01]; simp only [show ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 ≤ r + 2 by omega, ↓reduceIte]; rfl
      · change (SSet.stdSimplex.objEquiv ((prismSimplexT r (r + 2) le_rfl).app U
          ((stdSimplexEdgeZeroOne (r + 1)).app U α)).2).toOrderHom t = _
        rw [prismSimplexT_snd]
        have hlt : ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 < 2 :=
          ((SSet.stdSimplex.objEquiv α).toOrderHom t).2
        have h01 : ((SSet.stdSimplex.objEquiv ((stdSimplexEdgeZeroOne (r + 1)).app U α)).toOrderHom t).1 =
            ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 := rfl
        rw [h01]; simp only [show ((SSet.stdSimplex.objEquiv α).toOrderHom t).1 ≤ r + 2 by omega, ↓reduceIte]; rfl
    rw [hlead]
  obtain ⟨l4, hl4⟩ := hasAllSpecialLeftHornFillers_direct L (r + 1) (topMap4 ≫ u₃)
    (by rw [hedge4]; exact heq)
  obtain ⟨u₄, hu₄⟩ := extend_subcomplex_of_horn_pushout hle4 0 (prismSimplexT r (r + 2) le_rfl)
    (prismSimplexT_inj r (r + 2) le_rfl) hmemB4 hmemA4 hsurj4 u₃ l4 hl4
  refine ⟨(SSet.Subcomplex.topIso _).inv ≫ u₄, ?_⟩
  have hfac : (hornLeftProdSubcomplex.{u} r).ι ≫ (SSet.Subcomplex.topIso _).inv =
      SSet.Subcomplex.homOfLE (show hornLeftProdSubcomplex.{u} r ≤ prismSub3.{u} r from
        fun _ _ h ↦ Or.inl (Or.inl (Or.inl h))) ≫ SSet.Subcomplex.homOfLE hle4 := rfl
  rw [← Category.assoc, hfac, Category.assoc, hu₄, hu₃_base]

/-! ## Section 4: The Strict Comparison Map `ψ : relSub (tailChainSub L σ) ⟶ E` and Base-Change
Bicategorical Equivalence -/

private lemma qcatArrowCod_eq_internalHomEdgeEval₁ (L : SSet.QCat.{u}) :
    (qcatArrowCod L).hom = internalHomEdgeEval₁ L.obj := by
  have hpre : ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app L.obj) ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj =
      (EnrichedMappingCylinder.standardIntervalOne ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have h1 := congrArg (fun ψ ↦ ψ.app U (PUnit.unit, f)) hpre
  change ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app L.obj ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj).app U (PUnit.unit, f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, f)
  rw [h1]
  change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, f) = _
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U) (Prod.ext ?_ rfl)
  apply SSet.stdSimplex.ext; intro t; rfl

private lemma curry_comp_qcatArrowCod (L : SSet.QCat.{u}) {A : SSet.{u}}
    (φ : (Δ[1] : SSet.{u}) ⊗ A ⟶ L.obj) :
    MonoidalClosed.curry φ ≫ (qcatArrowCod L).hom =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A) ≫ φ := by
  rw [qcatArrowCod_eq_internalHomEdgeEval₁]
  have h := MonoidalClosed.uncurry_curry φ
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  exact congrArg (fun ψ ↦ ψ.app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, a)
    ) h

private def tailChainArrowTheta {m : ℕ} {u : SimplexCategory}
    (β : (Δ[m] : SSet.{u}).obj (op u)) (tMax : Fin (u.len + 1)) :
    u ⟶ ⦋tMax.1 + 1 + (m - ((SSet.stdSimplex.objEquiv β).toOrderHom tMax).1)⦌ :=
  simplexHom
    (fun t ↦ if h : t.1 ≤ tMax.1 then ⟨t.1, by omega⟩
      else ⟨tMax.1 + 1 + (((SSet.stdSimplex.objEquiv β).toOrderHom t).1 -
        ((SSet.stdSimplex.objEquiv β).toOrderHom tMax).1), by
        have hlt := ((SSet.stdSimplex.objEquiv β).toOrderHom t).2
        change _ < m + 1 at hlt; omega⟩)
    (fun t₁ t₂ h ↦ by
      by_cases h1 : t₁.1 ≤ tMax.1 <;> by_cases h2 : t₂.1 ≤ tMax.1
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
      · exfalso; have : t₁.1 ≤ t₂.1 := h; omega
      · simp only [h1, h2, ↓reduceDIte]
        have hm := (SSet.stdSimplex.objEquiv β).toOrderHom.monotone h
        have h1' : ((SSet.stdSimplex.objEquiv β).toOrderHom tMax).1 ≤
            ((SSet.stdSimplex.objEquiv β).toOrderHom t₁).1 :=
          (SSet.stdSimplex.objEquiv β).toOrderHom.monotone (Fin.mk_le_mk.2 (by omega))
        change ((SSet.stdSimplex.objEquiv β).toOrderHom t₁).1 ≤
          ((SSet.stdSimplex.objEquiv β).toOrderHom t₂).1 at hm
        exact Fin.mk_le_mk.2 (by omega))

private def tailChainArrowPrismNonempty (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    {u : SimplexCategory}
    (ε : (Δ[1] : SSet.{u}).obj (op u))
    (p : (relSub (tailChainSub L σ)).obj (op u))
    (hex0 : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0) :
    L.obj (op u) :=
  let S0 : Finset (Fin (u.len + 1)) :=
    Finset.univ.filter (fun t ↦ (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0)
  have hS0 : S0.Nonempty := by
    obtain ⟨t, ht⟩ := hex0; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
  let tMax : Fin (u.len + 1) := S0.max' hS0
  let k : ℕ := tMax.1
  have hk_lt : k < u.len + 1 := tMax.2
  let i : Fin (m + 1) := (SSet.stdSimplex.objEquiv p.1.1).toOrderHom tMax
  let inclP : ⦋k⦌ ⟶ u :=
    simplexHom (fun a ↦ ⟨a.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)
  have hx0 : (tailChainObj L σ m le_rfl).map inclP.op p.1.2 ∈ (tailChainSub L σ i).obj (op ⦋k⦌) := by
    refine p.2 i inclP.op (fun a ↦ ?_)
    have hle : inclP.toOrderHom a ≤ tMax := Fin.mk_le_mk.2 (by
      change a.1 ≤ k; have ha := a.2; change _ < k + 1 at ha; omega)
    exact (SSet.stdSimplex.objEquiv p.1.1).toOrderHom.monotone hle
  let τ : (tailOverSlice L σ i).obj (op ⦋k⦌) :=
    (tailChainSubProj L σ i).app (op ⦋k⦌) ⟨(tailChainObj L σ m le_rfl).map inclP.op p.1.2, hx0⟩
  L.map (tailChainArrowTheta p.1.1 tMax).op τ.1

private def tailChainArrowPrismApp (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L)
    (U : SimplexCategoryᵒᵖ)
    (p : ((Δ[1] : SSet.{u}) ⊗ (relSub (tailChainSub L σ) : SSet.{u})).obj U) : L.obj U :=
  if hex0 : ∃ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0 then
    tailChainArrowPrismNonempty L σ p.1 p.2 hex0
  else
    σ.app U p.2.1.1

/-- Explicit natural prism `Δ[1] ⊗ relSub (tailChainSub L σ) ⟶ L` evaluating on `ε = 1` to
`relSubProj ≫ σ` and on mixed/zero `ε` via `tailChainSubProj` and the right tail of `σ`. -/
private def tailChainArrowPrism (L : SSet.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L) :
    (Δ[1] : SSet.{u}) ⊗ (relSub (tailChainSub L σ) : SSet.{u}) ⟶ L where
  app U := TypeCat.ofHom (tailChainArrowPrismApp L σ U)
  naturality {U V} φ := by
    classical
    rcases U with ⟨u⟩; rcases V with ⟨v⟩
    apply ConcreteCategory.hom_ext; intro p
    let ε := p.1
    let β := p.2.1.1
    let x := p.2.1.2
    let hrel := p.2.2
    let ε' := (Δ[1] : SSet.{u}).map φ ε
    let β' := (Δ[m] : SSet.{u}).map φ β
    let x' := (tailChainObj L σ m le_rfl).map φ x
    change tailChainArrowPrismApp L σ (op v) (ε', (relSub (tailChainSub L σ)).toSSet.map φ p.2) =
      L.map φ (tailChainArrowPrismApp L σ (op u) p)
    unfold tailChainArrowPrismApp
    by_cases hex0' : ∃ t : Fin (v.len + 1), (SSet.stdSimplex.objEquiv ε').toOrderHom t = 0
    · have hex0 : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 := by
        obtain ⟨s, hs⟩ := hex0'; exact ⟨φ.unop.toOrderHom s, hs⟩
      change (if h : ∃ t : Fin (v.len + 1), (SSet.stdSimplex.objEquiv ε').toOrderHom t = 0 then
        tailChainArrowPrismNonempty L σ ε' ((relSub (tailChainSub L σ)).toSSet.map φ p.2) h
        else σ.app (op v) β') =
        L.map φ (if h : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then
          tailChainArrowPrismNonempty L σ ε p.2 h else σ.app (op u) β)
      simp only [hex0', hex0, ↓reduceDIte]
      unfold tailChainArrowPrismNonempty
      dsimp only
      set S0V := Finset.univ.filter (fun t : Fin (v.len + 1) ↦
        (SSet.stdSimplex.objEquiv ε').toOrderHom t = 0)
      have hS0V : S0V.Nonempty := by
        obtain ⟨t, ht⟩ := hex0'; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      set tMaxV := S0V.max' hS0V
      have htMaxV0 : (SSet.stdSimplex.objEquiv ε').toOrderHom tMaxV = 0 :=
        (Finset.mem_filter.1 (Finset.max'_mem S0V hS0V)).2
      set kV := tMaxV.1
      set iV := (SSet.stdSimplex.objEquiv β').toOrderHom tMaxV
      set S0U := Finset.univ.filter (fun t : Fin (u.len + 1) ↦
        (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0)
      have hS0U : S0U.Nonempty := by
        obtain ⟨t, ht⟩ := hex0; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      set tMaxU := S0U.max' hS0U
      have htMaxU0 : (SSet.stdSimplex.objEquiv ε).toOrderHom tMaxU = 0 :=
        (Finset.mem_filter.1 (Finset.max'_mem S0U hS0U)).2
      set kU := tMaxU.1
      set iU := (SSet.stdSimplex.objEquiv β).toOrderHom tMaxU
      have hφ_le : φ.unop.toOrderHom tMaxV ≤ tMaxU :=
        Finset.le_max' S0U (φ.unop.toOrderHom tMaxV)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, htMaxV0⟩)
      have hi_le : iV ≤ iU := (SSet.stdSimplex.objEquiv β).toOrderHom.monotone hφ_le
      let inclPV : ⦋kV⦌ ⟶ v :=
        simplexHom (fun a ↦ ⟨a.1, by have ha := a.2; change _ < kV + 1 at ha; have ht := tMaxV.2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 h)
      let inclPU : ⦋kU⦌ ⟶ u :=
        simplexHom (fun a ↦ ⟨a.1, by have ha := a.2; change _ < kU + 1 at ha; have ht := tMaxU.2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 h)
      let φ0 : ⦋kV⦌ ⟶ ⦋kU⦌ :=
        simplexHom
          (fun a ↦ ⟨(φ.unop.toOrderHom (inclPV.toOrderHom a)).1, by
            have h1 : inclPV.toOrderHom a ≤ tMaxV :=
              Fin.mk_le_mk.2 (by change a.1 ≤ kV; have ha := a.2; change _ < kV + 1 at ha; omega)
            have h2 := le_trans (φ.unop.toOrderHom.monotone h1) hφ_le
            change (φ.unop.toOrderHom _).1 ≤ kU at h2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 (φ.unop.toOrderHom.monotone (Fin.mk_le_mk.2 h)))
      have hφ0_comm : φ0 ≫ inclPU = inclPV ≫ φ.unop := by
        apply simplexHom_ext; intro a; rfl
      have hxV_eq : (tailChainObj L σ m le_rfl).map inclPV.op x' =
          (tailChainObj L σ m le_rfl).map φ0.op ((tailChainObj L σ m le_rfl).map inclPU.op x) := by
        change (tailChainObj L σ m le_rfl).map inclPV.op ((tailChainObj L σ m le_rfl).map φ x) = _
        rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← φ.op_unop, ← op_comp, hφ0_comm]
      have hgt : ∀ s : Fin (v.len + 1), ¬ s.1 ≤ kV → kU < (φ.unop.toOrderHom s).1 := by
        intro s hs
        by_contra hle; push Not at hle
        have hεs : (SSet.stdSimplex.objEquiv ε').toOrderHom s = 0 := by
          have hm := (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone
            (Fin.le_def.2 (show (φ.unop.toOrderHom s).1 ≤ tMaxU.1 from hle))
          change (SSet.stdSimplex.objEquiv ε').toOrderHom s ≤
            (SSet.stdSimplex.objEquiv ε).toOrderHom tMaxU at hm
          rw [htMaxU0] at hm; exact le_antisymm hm (Fin.zero_le _)
        have hs_le : s ≤ tMaxV := Finset.le_max' S0V s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hεs⟩)
        change s.1 ≤ kV at hs_le; omega
      let θmid : v ⟶ ⦋kV + 1 + (m - iU.1)⦌ :=
        simplexHom
          (fun s ↦ if h : s.1 ≤ kV then ⟨s.1, by omega⟩
            else ⟨kV + 1 + (((SSet.stdSimplex.objEquiv β').toOrderHom s).1 - iU.1), by
              have hlt := ((SSet.stdSimplex.objEquiv β').toOrderHom s).2
              change _ < m + 1 at hlt; omega⟩)
          (fun s₁ s₂ h ↦ by
            by_cases h1 : s₁.1 ≤ kV <;> by_cases h2 : s₂.1 ≤ kV
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 h
            · simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_le_mk.2 (by omega)
            · exfalso; have : s₁.1 ≤ s₂.1 := h; omega
            · simp only [h1, h2, ↓reduceDIte]
              have hm := (SSet.stdSimplex.objEquiv β').toOrderHom.monotone h
              have hgt1 := hgt s₁ h1
              have hge1 : iU.1 ≤ ((SSet.stdSimplex.objEquiv β').toOrderHom s₁).1 :=
                (SSet.stdSimplex.objEquiv β).toOrderHom.monotone (Fin.mk_le_mk.2 (show kU ≤ (φ.unop.toOrderHom s₁).1 by omega))
              change ((SSet.stdSimplex.objEquiv β').toOrderHom s₁).1 ≤
                ((SSet.stdSimplex.objEquiv β').toOrderHom s₂).1 at hm
              exact Fin.mk_le_mk.2 (by omega))
      have hθV_fac : tailChainArrowTheta β' tMaxV = θmid ≫ tailDrop kV m hi_le := by
        apply simplexHom_ext; intro s
        dsimp only [tailChainArrowTheta, θmid, tailDrop]
        rw [simplexApply_comp, simplexApply_simplexHom]
        rw [simplexApply_simplexHom, simplexApply_simplexHom]
        by_cases hs : s.1 ≤ kV
        · have hs' : s.1 ≤ tMaxV.1 := hs
          simp only [hs, hs', ↓reduceDIte]
        · have hs' : ¬ s.1 ≤ tMaxV.1 := hs
          simp only [hs, hs', ↓reduceDIte, show ¬ kV + 1 + (((SSet.stdSimplex.objEquiv β').toOrderHom s).1 - iU.1) ≤ kV by omega]
          have hgt_s := hgt s hs
          have hge_s : iU.1 ≤ ((SSet.stdSimplex.objEquiv β').toOrderHom s).1 :=
            (SSet.stdSimplex.objEquiv β).toOrderHom.monotone (Fin.mk_le_mk.2 (show kU ≤ (φ.unop.toOrderHom s).1 by omega))
          have hi_val : iV.1 ≤ iU.1 := hi_le
          change kV + 1 + (((SSet.stdSimplex.objEquiv β').toOrderHom s).1 - iV.1) = _
          omega
      have hθU_fac : θmid ≫ joinMapLeft φ0 (m - iU.1) = φ.unop ≫ tailChainArrowTheta β tMaxU := by
        apply simplexHom_ext; intro s
        rw [simplexApply_comp, simplexApply_comp]
        dsimp only [tailChainArrowTheta, θmid, joinMapLeft]
        rw [simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
        by_cases hs : s.1 ≤ kV
        · have hleU : (φ.unop.toOrderHom s).1 ≤ kU := by
            have h1 : s ≤ tMaxV := Fin.mk_le_mk.2 hs
            exact le_trans (φ.unop.toOrderHom.monotone h1) hφ_le
          have hleU' : (simplexApply φ.unop s).1 ≤ tMaxU.1 := hleU
          simp only [hs, hleU', ↓reduceDIte]
          dsimp only [φ0, simplexApply]; rfl
        · have hgt_s := hgt s hs
          have hgt_s' : ¬ (simplexApply φ.unop s).1 ≤ tMaxU.1 := by
            change ¬ (φ.unop.toOrderHom s).1 ≤ kU; omega
          simp only [hs, show ¬ kV + 1 + (((SSet.stdSimplex.objEquiv β').toOrderHom s).1 - iU.1) ≤ kV by omega,
            hgt_s', ↓reduceDIte]
          change kU + 1 + (kV + 1 + (((SSet.stdSimplex.objEquiv β).toOrderHom (φ.unop.toOrderHom s)).1 - iU.1) - (kV + 1)) =
            kU + 1 + (((SSet.stdSimplex.objEquiv β).toOrderHom (φ.unop.toOrderHom s)).1 - iU.1)
          omega
      have hxV_mem : (tailChainObj L σ m le_rfl).map inclPV.op x' ∈ (tailChainSub L σ iV).obj (op ⦋kV⦌) := by
        refine (relSub (tailChainSub L σ)).map φ hrel iV inclPV.op (fun a ↦ ?_)
        have hle : inclPV.toOrderHom a ≤ tMaxV := Fin.mk_le_mk.2 (by
          change a.1 ≤ kV; have ha := a.2; change _ < kV + 1 at ha; omega)
        exact (SSet.stdSimplex.objEquiv β').toOrderHom.monotone hle
      have hxU_mem : (tailChainObj L σ m le_rfl).map inclPU.op x ∈ (tailChainSub L σ iU).obj (op ⦋kU⦌) := by
        refine hrel iU inclPU.op (fun a ↦ ?_)
        have hle : inclPU.toOrderHom a ≤ tMaxU := Fin.mk_le_mk.2 (by
          change a.1 ≤ kU; have ha := a.2; change _ < kU + 1 at ha; omega)
        exact (SSet.stdSimplex.objEquiv β).toOrderHom.monotone hle
      have hcomm1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (tailChainSubProj_comm L σ hi_le) (op ⦋kV⦌))
        ⟨(tailChainObj L σ m le_rfl).map inclPV.op x', hxV_mem⟩
      have hcomm2 := ConcreteCategory.congr_hom
        ((tailChainSubProj L σ iU).naturality φ0.op)
        ⟨(tailChainObj L σ m le_rfl).map inclPU.op x, hxU_mem⟩
      have hτ_eq :
          L.map (tailDrop kV m hi_le).op
            ((tailChainSubProj L σ iV).app (op ⦋kV⦌)
              ⟨(tailChainObj L σ m le_rfl).map inclPV.op x', hxV_mem⟩).1 =
          L.map (joinMapLeft φ0 (m - iU.1)).op
            ((tailChainSubProj L σ iU).app (op ⦋kU⦌)
              ⟨(tailChainObj L σ m le_rfl).map inclPU.op x, hxU_mem⟩).1 := by
        have h1 := congrArg Subtype.val hcomm1.symm
        have h2 := congrArg Subtype.val hcomm2
        refine h1.trans ?_
        have hsub : (⟨(tailChainObj L σ m le_rfl).map inclPV.op x',
              (tailChainSub_mono L σ hi_le) (op ⦋kV⦌) hxV_mem⟩ : (tailChainSub L σ iU).obj (op ⦋kV⦌)) =
            (tailChainSub L σ iU).toSSet.map φ0.op
              ⟨(tailChainObj L σ m le_rfl).map inclPU.op x, hxU_mem⟩ := Subtype.ext hxV_eq
        change ((tailChainSubProj L σ iU).app (op ⦋kV⦌)
          ⟨(tailChainObj L σ m le_rfl).map inclPV.op x',
            (tailChainSub_mono L σ hi_le) (op ⦋kV⦌) hxV_mem⟩).1 = _
        rw [hsub]
        exact h2
      change L.map (tailChainArrowTheta β' tMaxV).op
          ((tailChainSubProj L σ iV).app (op ⦋kV⦌)
            ⟨(tailChainObj L σ m le_rfl).map inclPV.op x', hxV_mem⟩).1 =
        L.map φ (L.map (tailChainArrowTheta β tMaxU).op
          ((tailChainSubProj L σ iU).app (op ⦋kU⦌)
            ⟨(tailChainObj L σ m le_rfl).map inclPU.op x, hxU_mem⟩).1)
      rw [hθV_fac, op_comp, ← sset_map_comp_apply, hτ_eq, sset_map_comp_apply, ← op_comp,
        hθU_fac, op_comp, ← sset_map_comp_apply, φ.op_unop]
    · simp only [hex0', ↓reduceDIte]
      by_cases hex0 : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0
      · change σ.app (op v) β' =
          L.map φ (if h : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then
            tailChainArrowPrismNonempty L σ ε p.2 h else σ.app (op u) β)
        simp only [hex0, ↓reduceDIte]
        unfold tailChainArrowPrismNonempty
        dsimp only
        set S0U := Finset.univ.filter (fun t : Fin (u.len + 1) ↦
          (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0)
        have hS0U : S0U.Nonempty := by
          obtain ⟨t, ht⟩ := hex0; exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
        set tMaxU := S0U.max' hS0U
        have htMaxU0 : (SSet.stdSimplex.objEquiv ε).toOrderHom tMaxU = 0 :=
          (Finset.mem_filter.1 (Finset.max'_mem S0U hS0U)).2
        set kU := tMaxU.1
        set iU := (SSet.stdSimplex.objEquiv β).toOrderHom tMaxU
        have hgt : ∀ s : Fin (v.len + 1), kU < (φ.unop.toOrderHom s).1 := by
          intro s; by_contra hle; push Not at hle
          have hm := (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone
            (Fin.le_def.2 (show (φ.unop.toOrderHom s).1 ≤ tMaxU.1 from hle))
          change (SSet.stdSimplex.objEquiv ε').toOrderHom s ≤
            (SSet.stdSimplex.objEquiv ε).toOrderHom tMaxU at hm
          rw [htMaxU0] at hm
          exact hex0' ⟨s, le_antisymm hm (Fin.zero_le _)⟩
        let βtail : v ⟶ ⦋m - iU.1⦌ :=
          simplexHom
            (fun s ↦ ⟨((SSet.stdSimplex.objEquiv β').toOrderHom s).1 - iU.1, by
              have hlt := ((SSet.stdSimplex.objEquiv β').toOrderHom s).2
              change _ < m + 1 at hlt; omega⟩)
            (fun s₁ s₂ h ↦ Fin.mk_le_mk.2 (by
              have hm := (SSet.stdSimplex.objEquiv β').toOrderHom.monotone h
              change ((SSet.stdSimplex.objEquiv β').toOrderHom s₁).1 ≤
                ((SSet.stdSimplex.objEquiv β').toOrderHom s₂).1 at hm; omega))
        have hfac : φ.unop ≫ tailChainArrowTheta β tMaxU =
            βtail ≫ rightIncl kU (m - iU.1) := by
          apply simplexHom_ext; intro s
          dsimp only [tailChainArrowTheta, βtail, rightIncl]
          rw [simplexApply_comp, simplexApply_comp, simplexApply_simplexHom]
          rw [simplexApply_simplexHom, simplexApply_simplexHom]
          have hgt_s := hgt s
          have hgt_s' : ¬ (simplexApply φ.unop s).1 ≤ tMaxU.1 := by
            change ¬ (φ.unop.toOrderHom s).1 ≤ kU; omega
          simp only [hgt_s', ↓reduceDIte]; rfl
        change σ.app (op v) β' =
          L.map φ (L.map (tailChainArrowTheta β tMaxU).op _)
        rw [sset_map_comp_apply, ← φ.op_unop, ← op_comp, hfac, op_comp, ← sset_map_comp_apply]
        have hxU_mem : (tailChainObj L σ m le_rfl).map
            (simplexHom (fun a : Fin (kU + 1) ↦ ⟨a.1, by have ha := a.2; change _ < kU + 1 at ha; have ht := tMaxU.2; omega⟩)
              (fun _ _ h ↦ Fin.mk_le_mk.2 h)).op x ∈ (tailChainSub L σ iU).obj (op ⦋kU⦌) := by
          refine hrel iU _ (fun a ↦ ?_)
          exact (SSet.stdSimplex.objEquiv β).toOrderHom.monotone (Fin.mk_le_mk.2 (by
            change a.1 ≤ kU; have ha := a.2; change _ < kU + 1 at ha; omega))
        have htail := ((tailChainSubProj L σ iU).app (op ⦋kU⦌) ⟨_, hxU_mem⟩).2
        rw [htail]
        have hnat := ConcreteCategory.congr_hom (σ.naturality βtail.op).symm
          (SSet.stdSimplex.objEquiv.symm (tailIncl m iU))
        refine (hnat.trans (congrArg (σ.app (op v)) ?_)).symm
        apply SSet.stdSimplex.ext; intro s; apply Fin.ext
        change ((SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map βtail.op
          (SSet.stdSimplex.objEquiv.symm (tailIncl m iU)))).toOrderHom s).1 =
          ((SSet.stdSimplex.objEquiv β').toOrderHom s).1
        rw [stdSimplex_map_objEquiv_symm]
        rw [Equiv.apply_symm_apply]
        change (simplexApply (βtail ≫ tailIncl m iU) s).1 = _
        rw [simplexApply_comp]
        dsimp only [βtail, tailIncl]
        rw [simplexApply_simplexHom, simplexApply_simplexHom]
        have hgt_s := hgt s
        have hge_s : iU.1 ≤ ((SSet.stdSimplex.objEquiv β').toOrderHom s).1 :=
          (SSet.stdSimplex.objEquiv β).toOrderHom.monotone (Fin.mk_le_mk.2 (show kU ≤ (φ.unop.toOrderHom s).1 by omega))
        dsimp only; omega
      · change σ.app (op v) β' =
          L.map φ (if h : ∃ t : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then
            tailChainArrowPrismNonempty L σ ε p.2 h else σ.app (op u) β)
        simp only [hex0, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (σ.naturality φ) β

/-- The strict comparison map `relSub (tailChainSub L.obj σ) ⟶ pullback σ (qcatArrowCod L).hom`
over `Δ[m]`. -/
private def tailChainToArrowCod (L : SSet.QCat.{u}) {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) :
    (relSub (tailChainSub L.obj σ) : SSet.{u}) ⟶ pullback σ (qcatArrowCod L).hom :=
  pullback.lift
    (relSubProj (tailChainSub L.obj σ))
    (MonoidalClosed.curry (tailChainArrowPrism L.obj σ))
    (by
      rw [curry_comp_qcatArrowCod]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change σ.app U p.1.1 = _
      have hnot0 : ¬ ∃ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)).toOrderHom t = 0 := by
        rintro ⟨t, ht⟩; exact Fin.zero_ne_one ht.symm
      change σ.app U p.1.1 = tailChainArrowPrismApp L.obj σ U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, p)
      unfold tailChainArrowPrismApp
      simp only [hnot0, ↓reduceDIte])

private lemma tailChainToArrowCod_fst (L : SSet.QCat.{u}) {m : ℕ}
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) :
    tailChainToArrowCod L σ ≫ pullback.fst σ (qcatArrowCod L).hom =
      relSubProj (tailChainSub L.obj σ) :=
  pullback.lift_fst _ _ _

/-- Canonical isomorphism `((Δ[1] ⟹ L.op).op) ≅ (Δ[1] ⟹ L)` reversing the interval `Δ[1]`. -/
private def arrowOpIso (L : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj L.op).op ≅ (ihom (Δ[1] : SSet.{u})).obj L :=
  let preIso : (ihom (Δ[1] : SSet.{u}).op).obj L.op.op ≅ (ihom (Δ[1] : SSet.{u})).obj L.op.op :=
    { hom := (MonoidalClosed.pre (SSet.stdSimplex.opIso ⦋1⦌).inv).app L.op.op
      inv := (MonoidalClosed.pre (SSet.stdSimplex.opIso ⦋1⦌).hom).app L.op.op
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl }
  (ihomOpIso (Δ[1] : SSet.{u}) L.op).trans <|
    preIso.trans <|
      (ihom (Δ[1] : SSet.{u})).mapIso (SSet.opFunctorCompOpFunctorIso.app L)

private lemma arrowOpIso_hom_comp_ev (L : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ◁ (arrowOpIso L).hom) ≫ (ihom.ev (Δ[1] : SSet.{u})).app L =
      ((SSet.stdSimplex.opIso ⦋1⦌).inv ▷ ((ihom (Δ[1] : SSet.{u})).obj L.op).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj L.op)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app L.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app L).hom := by
  change MonoidalClosed.uncurry (ihomOpHom (Δ[1] : SSet.{u}) L.op ≫
      (MonoidalClosed.pre (SSet.stdSimplex.opIso ⦋1⦌).inv).app L.op.op ≫
      (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app L).hom) = _
  rw [← Category.assoc, MonoidalClosed.uncurry_natural_right, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (SSet.opFunctorCompOpFunctorIso.app L).hom) ?_
  rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  change ((Δ[1] : SSet.{u}) ◁ ihomOpHom (Δ[1] : SSet.{u}) L.op) ≫
      MonoidalClosed.uncurry ((MonoidalClosed.pre (SSet.stdSimplex.opIso ⦋1⦌).inv).app L.op.op) = _
  rw [MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  change MonoidalClosed.uncurry (ihomOpHom (Δ[1] : SSet.{u}) L.op) = _
  exact MonoidalClosed.uncurry_curry _

private lemma arrowOpIso_hom_eval (L : SSet.{u}) {U : SimplexCategoryᵒᵖ}
    (f : ((ihom (Δ[1] : SSet.{u})).obj L.op).op.obj U) (ε : (Δ[1] : SSet.{u}).obj U) :
    ((ihom.ev (Δ[1] : SSet.{u})).app L).app U (ε, (arrowOpIso L).hom.app U f) =
      SSet.opObjEquiv
        (((ihom.ev (Δ[1] : SSet.{u})).app L.op).app (SimplexCategory.rev.op.obj U)
          (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app U ε), SSet.opObjEquiv f)) := by
  exact congrArg (fun ψ ↦ ψ.app U (ε, f)) (arrowOpIso_hom_comp_ev L)

private lemma arrowOpIso_hom_comp_eval₁ (L : SSet.{u}) :
    (arrowOpIso L).hom ≫ internalHomEdgeEval₁ L =
      SSet.opFunctor.map (internalHomEdgeEval₀ L.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app L).hom := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  change ((ihom.ev (Δ[1] : SSet.{u})).app L).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (arrowOpIso L).hom.app U f) =
    SSet.opObjEquiv
      (((ihom.ev (Δ[1] : SSet.{u})).app L.op).app (SimplexCategory.rev.op.obj U)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
          SSet.opObjEquiv f))
  rw [arrowOpIso_hom_eval]
  rfl

private lemma arrowOpIso_hom_comp_eval₀ (L : SSet.{u}) :
    (arrowOpIso L).hom ≫ internalHomEdgeEval₀ L =
      SSet.opFunctor.map (internalHomEdgeEval₁ L.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app L).hom := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  change ((ihom.ev (Δ[1] : SSet.{u})).app L).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        (arrowOpIso L).hom.app U f) =
    SSet.opObjEquiv
      (((ihom.ev (Δ[1] : SSet.{u})).app L.op).app (SimplexCategory.rev.op.obj U)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
          SSet.opObjEquiv f))
  rw [arrowOpIso_hom_eval]
  rfl

/-- The codomain fiber `{y} ×_L L^{Δ[1]}` of `(qcatArrowCod L).hom` over a vertex `y`. -/
private abbrev codFiber (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) : SSet.{u} :=
  pullback (endpointVertex L.obj y) (qcatArrowCod L).hom

private def vertexOverSliceTheta (u : SimplexCategory) (ε : (Δ[1] : SSet.{u}).obj (op u)) :
    u ⟶ ⦋u.len + 1 + 0⦌ :=
  simplexHom
    (fun t ↦ if (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then
      ⟨t.1, by omega⟩
    else ⟨u.len + 1, by omega⟩)
    (fun t₁ t₂ h ↦ by
      have hm := (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone h
      by_cases h1 : (SSet.stdSimplex.objEquiv ε).toOrderHom t₁ = 0 <;>
        by_cases h2 : (SSet.stdSimplex.objEquiv ε).toOrderHom t₂ = 0
      · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 h
      · simp only [h1, h2, ↓reduceIte]; exact Fin.mk_le_mk.2 (by omega)
      · exfalso
        have h1' := fin2_eq_one_of_ne_zero h1
        rw [h1', h2] at hm; exact absurd hm (by decide)
      · simp only [h1, h2, ↓reduceIte]; exact le_rfl)

private lemma vertexOverSliceTheta_naturality {u v : SimplexCategory} (φ : v ⟶ u)
    (ε : (Δ[1] : SSet.{u}).obj (op u)) :
    vertexOverSliceTheta v ((Δ[1] : SSet.{u}).map φ.op ε) ≫ joinMapLeft φ 0 =
      φ ≫ vertexOverSliceTheta u ε := by
  apply simplexHom_ext; intro s
  rw [simplexApply_comp, simplexApply_comp, joinMapLeft, vertexOverSliceTheta, vertexOverSliceTheta,
    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
  have hε : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ.op ε)).toOrderHom s =
      (SSet.stdSimplex.objEquiv ε).toOrderHom (simplexApply φ s) := rfl
  rw [hε]
  by_cases hs : (SSet.stdSimplex.objEquiv ε).toOrderHom (simplexApply φ s) = 0
  · simp only [hs, ↓reduceIte, show s.1 ≤ v.len by omega, ↓reduceDIte]
  · simp only [hs, ↓reduceIte, show ¬ v.len + 1 ≤ v.len by omega, ↓reduceDIte]; omega

private def vertexOverSlicePrism (L : SSet.{u}) (y : L _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ vertexOverSlice L y ⟶ L where
  app U := TypeCat.ofHom fun p ↦ L.map (vertexOverSliceTheta U.unop p.1).op p.2.1
  naturality {U V} φ := by
    rcases U with ⟨u⟩; rcases V with ⟨v⟩; obtain ⟨φ⟩ := φ
    apply ConcreteCategory.hom_ext; intro p
    change L.map (vertexOverSliceTheta v ((Δ[1] : SSet.{u}).map φ.op p.1)).op
        (L.map (joinMapLeft φ 0).op p.2.1) =
      L.map φ.op (L.map (vertexOverSliceTheta u p.1).op p.2.1)
    rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp,
      vertexOverSliceTheta_naturality]

/-- Canonical comparison map `vertexOverSlice L.obj y ⟶ codFiber L y`. -/
private def vertexOverSliceToCodFiber (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) :
    vertexOverSlice L.obj y ⟶ codFiber L y :=
  pullback.lift
    (toDeltaZero (vertexOverSlice L.obj y))
    (MonoidalClosed.curry (vertexOverSlicePrism L.obj y))
    (by
      rw [curry_comp_qcatArrowCod]
      apply NatTrans.ext; funext U; rcases U with ⟨u⟩; apply ConcreteCategory.hom_ext; intro τ
      have hθ : SimplexCategory.const u ⦋0⦌ 0 ≫ rightIncl u.len 0 =
          vertexOverSliceTheta u
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const u ⦋0⦌ 0).op stdSimplex1Vertex1) := by
        apply simplexHom_ext; intro t
        rw [simplexApply_comp, rightIncl, vertexOverSliceTheta, simplexApply_simplexHom,
          simplexApply_simplexHom]
        have hne : (SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const u ⦋0⦌ 0).op stdSimplex1Vertex1)).toOrderHom t ≠ 0 :=
          Fin.zero_ne_one.symm
        simp only [hne, ↓reduceIte]; rfl
      change L.obj.map (SimplexCategory.const u ⦋0⦌ 0).op y =
        L.obj.map (vertexOverSliceTheta u
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const u ⦋0⦌ 0).op stdSimplex1Vertex1)).op τ.1
      rw [← hθ, op_comp, ← sset_map_comp_apply, τ.2])

private lemma yonedaEquiv_stdSimplex_map_comp {Q : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (g : SSet.stdSimplex.obj n ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ g) = Q.map f.op (SSet.yonedaEquiv g) := by
  rw [SSet.yonedaEquiv_comp]
  have hnat := ConcreteCategory.congr_hom (g.naturality f.op) (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  exact hnat

private lemma underSliceSimplexToCone_vertex0_local (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
        underSliceSimplexToCone Q x u =
      endpointVertex Q x := by
  apply SSet.yonedaEquiv.injective
  have hlift : underSliceToEdgeSourceFiber Q x ≫
      pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q) =
      MonoidalClosed.curry (underSliceConeCollapsePrism Q x) :=
    pullback.lift_snd _ _ _
  have hcondMap :
      (underSliceToEdgeSourceFiber Q x ≫ pullback.fst (endpointVertex Q x) (internalHomEdgeEval₀ Q)) ≫
          endpointVertex Q x =
        MonoidalClosed.curry (underSliceConeCollapsePrism Q x) ≫ internalHomEdgeEval₀ Q := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hlift]
  have hcond := congrArg (fun ψ ↦ ψ.app (op ⦋n⦌) u) hcondMap
  have hconst : Q.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x =
      Q.map (SimplexCategory.const ⦋n⦌ ⦋n + 1⦌ 0).op
        (SSet.yonedaEquiv (underSliceSimplexToCone Q x u)) := by
    have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋n⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op stdSimplex1Vertex0, u))
      (MonoidalClosed.uncurry_curry (underSliceConeCollapsePrism Q x))
    change Q.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x =
      (MonoidalClosed.uncurry (MonoidalClosed.curry (underSliceConeCollapsePrism Q x))).app (op ⦋n⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op stdSimplex1Vertex0, u) at hcond
    rw [hcond, h1]
    change (underSliceSimplexToCone Q x u).app (op ⦋n⦌)
        ((leftConeCollapseMap n).app (op ⦋n⦌)
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op stdSimplex1Vertex0,
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = _
    have heq : (leftConeCollapseMap n).app (op ⦋n⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op stdSimplex1Vertex0,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋n + 1⦌ 0) := by
      apply SSet.stdSimplex.ext; intro t; rfl
    rw [heq]
    exact yonedaEquiv_stdSimplex_map_comp (SimplexCategory.const ⦋n⦌ ⦋n + 1⦌ 0)
      (underSliceSimplexToCone Q x u)
  have h0 := congrArg (Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) hconst
  rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp] at h0
  rw [yonedaEquiv_stdSimplex_map_comp]
  exact h0.symm

private lemma underSliceSimplexToCone_map_local (Q : SSet.{u}) (x : Q _⦋0⦌) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : (underSlice Q x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Q x ((underSlice Q x).map f.op u) =
      SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f) ≫
        underSliceSimplexToCone Q x u := by
  unfold underSliceSimplexToCone
  have hy : SSet.yonedaEquiv.symm ((underSlice Q x).map f.op u) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm u := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
  rw [hy, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map f))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.map f) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]; rfl
  rw [hT, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc,
    ← CoherentNerveMappingComparison.leftConeStdSimplexIso_map f, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private lemma rev_rightIncl (n : ℕ) :
    SimplexCategory.rev.map (rightIncl n 0) = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
  apply simplexHom_ext; intro t
  have ht : t = 0 := Fin.eq_zero t
  subst ht
  change (Fin.rev (⟨n + 1 + 0, by omega⟩ : Fin (n + 1 + 0 + 1))).1 = 0
  simp [Fin.rev]

private lemma rev_joinMapLeft_zero {u v : SimplexCategory} (φ : v ⟶ u) :
    SimplexCategory.rev.map (joinMapLeft φ 0) =
      CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.rev.map φ) := by
  apply simplexHom_ext; intro t
  cases t using Fin.cases with
  | zero =>
    change (Fin.rev (simplexApply (joinMapLeft φ 0) (Fin.rev (0 : Fin (v.len + 1 + 1))))).1 = 0
    have h3 : (simplexApply (joinMapLeft φ 0) (Fin.rev (0 : Fin (v.len + 1 + 1)))).1 = u.len + 1 := by
      rw [joinMapLeft, simplexApply_simplexHom]
      have hnot : ¬ (Fin.rev (0 : Fin (v.len + 1 + 1))).1 ≤ v.len := by
        rw [Fin.val_rev, Fin.val_zero]; omega
      rw [dite_eq_right hnot]
      simp
    rw [Fin.val_rev, h3]; omega
  | succ j =>
    change (Fin.rev (simplexApply (joinMapLeft φ 0) (Fin.rev j.succ))).1 =
      ((Fin.rev (φ.toOrderHom (Fin.rev j))).succ).1
    have h3 : (simplexApply (joinMapLeft φ 0) (Fin.rev j.succ)).1 =
        (φ.toOrderHom (Fin.rev j)).1 := by
      rw [joinMapLeft, simplexApply_simplexHom]
      have hle : (Fin.rev j.succ).1 ≤ v.len := by rw [Fin.val_rev, Fin.val_succ]; omega
      rw [dite_eq_left hle]
      change (φ.toOrderHom ⟨(Fin.rev j.succ).1, _⟩).1 = _
      congr 1; apply congrArg φ.toOrderHom; apply Fin.ext; simp [Fin.val_rev]
    have hφ : (φ.toOrderHom (Fin.rev j)).1 ≤ u.len :=
      Nat.le_of_lt_succ (φ.toOrderHom (Fin.rev j)).2
    rw [Fin.val_rev, h3, Fin.val_succ, Fin.val_rev]; omega

private lemma opObjEquiv_map_rev {L : SSet.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (z : L.op.obj (op n)) :
    SSet.opObjEquiv (L.op.map (SimplexCategory.rev.map f).op z) =
      L.map f.op (SSet.opObjEquiv z) := by
  change L.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)).op (SSet.opObjEquiv z) = _
  have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
    apply simplexHom_ext; intro t
    change (Fin.rev (Fin.rev (f.toOrderHom (Fin.rev (Fin.rev t))))).1 = (f.toOrderHom t).1
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [hrev]
  rfl

private lemma opObjEquiv_symm_map {L : SSet.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (x : L.obj (op n)) :
    L.op.map (SimplexCategory.rev.map f).op (SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm (L.map f.op x) := by
  apply SSet.opObjEquiv.injective
  rw [opObjEquiv_map_rev]
  rfl

private lemma yonedaEquiv_endpointVertex (Q : SSet.{u}) (x : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q x) = x := by
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply simplexHom_ext; intro t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  rw [hconst, op_id, Q.map_id]; rfl

private lemma vertexOverSlice_cone_cond (L : SSet.{u}) (y : L _⦋0⦌) {u : SimplexCategory}
    (τ : (vertexOverSlice L y).obj (op u)) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋u.len + 1⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm τ.1) =
      endpointVertex L.op (SSet.opObjEquiv.symm y) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, ← rev_rightIncl,
    yonedaEquiv_endpointVertex]
  exact (opObjEquiv_symm_map (L := L) (rightIncl u.len 0) τ.1).trans (congrArg SSet.opObjEquiv.symm τ.2)

/-- Reversal isomorphism `(underSlice L.op (opObjEquiv.symm y)).op ≅ vertexOverSlice L y`. -/
private def vertexOverSliceOpIso (L : SSet.{u}) (y : L _⦋0⦌) :
    (underSlice L.op (SSet.opObjEquiv.symm y)).op ≅ vertexOverSlice L y where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun w ↦
        let c : (Δ[U.unop.len + 1] : SSet.{u}) ⟶ L.op :=
          underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y) (SSet.opObjEquiv w)
        let σ : L _⦋U.unop.len + 1 + 0⦌ := SSet.opObjEquiv (SSet.yonedaEquiv c)
        ⟨σ, by
          rcases U with ⟨u⟩
          have hv := congrArg SSet.yonedaEquiv
            (underSliceSimplexToCone_vertex0_local L.op (SSet.opObjEquiv.symm y) (SSet.opObjEquiv w))
          have hv' : L.op.map (SimplexCategory.const ⦋0⦌ ⦋u.len + 1⦌ 0).op
              (SSet.yonedaEquiv c) = SSet.opObjEquiv.symm y := by
            rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_endpointVertex] at hv
            exact hv
          change L.map (rightIncl u.len 0).op (SSet.opObjEquiv (SSet.yonedaEquiv c)) = y
          rw [← opObjEquiv_map_rev, rev_rightIncl]
          exact (congrArg SSet.opObjEquiv hv').trans (Equiv.apply_symm_apply _ _)⟩
      naturality := fun {U V} φ ↦ by
        rcases U with ⟨u⟩; rcases V with ⟨v⟩
        apply ConcreteCategory.hom_ext; intro w; apply Subtype.ext
        have hmap := underSliceSimplexToCone_map_local L.op (SSet.opObjEquiv.symm y)
          (SimplexCategory.rev.map φ.unop) (SSet.opObjEquiv w)
        have h1 := congrArg (fun f ↦ SSet.opObjEquiv (SSet.yonedaEquiv f)) hmap
        refine h1.trans ?_
        rw [yonedaEquiv_stdSimplex_map_comp, ← rev_joinMapLeft_zero φ.unop]
        exact opObjEquiv_map_rev (L := L) (joinMapLeft φ.unop 0) _ }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun τ ↦
        SSet.opObjEquiv.symm <|
          underSliceSimplexOfCone L.op (SSet.opObjEquiv.symm y)
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm τ.1))
            (vertexOverSlice_cone_cond L y τ)
      naturality := fun {U V} φ ↦ by
        rcases U with ⟨⟨m⟩⟩; rcases V with ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext; intro τ
        apply SSet.opObjEquiv.injective
        apply underSliceSimplexToCone_injective L.op (SSet.opObjEquiv.symm y)
        change underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y)
            (SSet.opObjEquiv (SSet.opObjEquiv.symm (underSliceSimplexOfCone L.op (SSet.opObjEquiv.symm y)
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (L.map (joinMapLeft φ.unop 0).op τ.1)))
              (vertexOverSlice_cone_cond L y ((vertexOverSlice L y).map φ τ))))) =
          underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y)
            ((underSlice L.op (SSet.opObjEquiv.symm y)).map (SimplexCategory.rev.map φ.unop).op
              (SSet.opObjEquiv (SSet.opObjEquiv.symm (underSliceSimplexOfCone L.op (SSet.opObjEquiv.symm y)
                (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm τ.1))
                (vertexOverSlice_cone_cond L y τ)))))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone]
        refine Eq.trans ?_
          (underSliceSimplexToCone_map_local L.op (SSet.opObjEquiv.symm y)
            (SimplexCategory.rev.map φ.unop) _).symm
        rw [underSliceSimplexToCone_ofCone]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply,
          ← rev_joinMapLeft_zero φ.unop]
        exact (opObjEquiv_symm_map (L := L) (joinMapLeft φ.unop 0) τ.1).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro w
    apply SSet.opObjEquiv.injective
    apply underSliceSimplexToCone_injective L.op (SSet.opObjEquiv.symm y)
    change underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y)
        (SSet.opObjEquiv (SSet.opObjEquiv.symm (underSliceSimplexOfCone L.op (SSet.opObjEquiv.symm y)
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm
            (SSet.opObjEquiv (SSet.yonedaEquiv (underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y)
              (SSet.opObjEquiv w)))))) _))) =
      underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y) (SSet.opObjEquiv w)
    rw [Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
    apply Subtype.ext
    change SSet.opObjEquiv (SSet.yonedaEquiv
        (underSliceSimplexToCone L.op (SSet.opObjEquiv.symm y)
          (SSet.opObjEquiv (SSet.opObjEquiv.symm (underSliceSimplexOfCone L.op (SSet.opObjEquiv.symm y)
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm τ.1)) _))))) = τ.1
    rw [Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- Reversal isomorphism `(edgeSourceFiber L.obj.op (opObjEquiv.symm y)).op ≅ codFiber L y`. -/
private def codFiberOpIso (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) :
    (edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)).op ≅ codFiber L y := by
  let e0 : (Δ[0] : SSet.{u}).op ≅ (Δ[0] : SSet.{u}) := SSet.stdSimplex.opIso ⦋0⦌
  let eB : L.obj.op.op ≅ L.obj := SSet.opFunctorCompOpFunctorIso.app L.obj
  let eA : ((ihom (Δ[1] : SSet.{u})).obj L.obj.op).op ≅ (qcatArrow L).obj := arrowOpIso L.obj
  have hsq1 : e0.hom ≫ endpointVertex L.obj y =
      SSet.opFunctor.map (endpointVertex L.obj.op (SSet.opObjEquiv.symm y)) ≫ eB.hom := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
  have hsq2 : eA.hom ≫ (qcatArrowCod L).hom =
      SSet.opFunctor.map (internalHomEdgeEval₀ L.obj.op) ≫ eB.hom := by
    rw [qcatArrowCod_eq_internalHomEdgeEval₁]
    exact arrowOpIso_hom_comp_eval₁ L.obj
  have hsq1' : e0.inv ≫ SSet.opFunctor.map (endpointVertex L.obj.op (SSet.opObjEquiv.symm y)) =
      endpointVertex L.obj y ≫ eB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsq2' : eA.inv ≫ SSet.opFunctor.map (internalHomEdgeEval₀ L.obj.op) =
      (qcatArrowCod L).hom ≫ eB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let pbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
        (internalHomEdgeEval₀ L.obj.op)))
      (SSet.opFunctor.map (pullback.snd (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
        (internalHomEdgeEval₀ L.obj.op)))
      (SSet.opFunctor.map (endpointVertex L.obj.op (SSet.opObjEquiv.symm y)))
      (SSet.opFunctor.map (internalHomEdgeEval₀ L.obj.op)) :=
    (IsPullback.of_hasPullback (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
      (internalHomEdgeEval₀ L.obj.op)).map SSet.opFunctor
  refine
    { hom := pullback.lift
        (SSet.opFunctor.map (pullback.fst _ _) ≫ e0.hom)
        (SSet.opFunctor.map (pullback.snd _ _) ≫ eA.hom)
        (by rw [Category.assoc, hsq1, Category.assoc, hsq2, ← Category.assoc, pbOp.w, Category.assoc])
      inv := pbOp.lift
        (pullback.fst _ _ ≫ e0.inv)
        (pullback.snd _ _ ≫ eA.inv)
        (by rw [Category.assoc, hsq1', Category.assoc, hsq2', ← Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by
        apply pbOp.hom_ext
        · rw [Category.assoc, pbOp.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pbOp.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pbOp.lift_fst, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pbOp.lift_snd, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp] }

/-- Transport `SSet.Quasicategory` across an isomorphism of simplicial sets. -/
private lemma quasicategory_of_iso {X Y : SSet.{u}} [SSet.Quasicategory Y] (e : X ≅ Y) :
    SSet.Quasicategory X := by
  have : SSet.InnerFibration e.hom := ⟨SSet.innerFibrations.of_isIso e.hom⟩
  exact SSet.quasicategory_of_innerFibration e.hom

/-- `vertexOverSliceToCodFiber L y` is a bicategorical equivalence for every quasicategory `L`
and vertex `y : L.obj _⦋0⦌`. -/
private theorem vertexOverSliceToCodFiber_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory L.obj.op := (opQCat L).property
    have : SSet.Quasicategory (underSlice L.obj.op (SSet.opObjEquiv.symm y)).op :=
      (opQCat ⟨underSlice L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩).property
    have : SSet.Quasicategory (vertexOverSlice L.obj y) :=
      quasicategory_of_iso (vertexOverSliceOpIso L.obj y).symm
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) (qcatArrowCod L).hom
        (qcatIsofibration_qcatArrowCod L)).innerFibration
    have : SSet.Quasicategory (codFiber L y) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (vertexOverSliceToCodFiber L y) :
        (⟨vertexOverSlice L.obj y, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨codFiber L y, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory L.obj.op := (opQCat L).property
  have : SSet.Quasicategory (underSlice L.obj.op (SSet.opObjEquiv.symm y)) := inferInstance
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
      (internalHomEdgeEval₀ L.obj.op)) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
      (internalHomEdgeEval₀ L.obj.op) (qcatIsofibration_qcatArrowDom (opQCat L))).innerFibration
  have : SSet.Quasicategory (edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
      (internalHomEdgeEval₀ L.obj.op))
  have : SSet.Quasicategory (underSlice L.obj.op (SSet.opObjEquiv.symm y)).op :=
    (opQCat ⟨underSlice L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩).property
  have : SSet.Quasicategory (edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)).op :=
    (opQCat ⟨edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩).property
  have : SSet.Quasicategory (vertexOverSlice L.obj y) :=
    quasicategory_of_iso (vertexOverSliceOpIso L.obj y).symm
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj y) (qcatArrowCod L).hom
      (qcatIsofibration_qcatArrowCod L)).innerFibration
  have : SSet.Quasicategory (codFiber L y) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom)
  have hop : IsBicategoricalEquivalence
      (opQCatMap (ObjectProperty.homMk (underSliceToEdgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)) :
        (⟨underSlice L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩)) :=
    isBicategoricalEquivalence_opQCatMap
      (underSliceToEdgeSourceFiber_isBicategoricalEquivalence L.obj.op (SSet.opObjEquiv.symm y))
  have hcomm : (vertexOverSliceOpIso L.obj y).inv ≫
      SSet.opFunctor.map (underSliceToEdgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)) ≫
      (codFiberOpIso L y).hom = vertexOverSliceToCodFiber L y := by
    apply pullback.hom_ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
      apply SSet.stdSimplex.ext; intro t; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    · apply MonoidalClosed.uncurry_injective
      apply NatTrans.ext; funext U; rcases U with ⟨u⟩; apply ConcreteCategory.hom_ext; intro p
      have hsnd : (codFiberOpIso L y).hom ≫ pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom =
          SSet.opFunctor.map (pullback.snd (endpointVertex L.obj.op (SSet.opObjEquiv.symm y))
            (internalHomEdgeEval₀ L.obj.op)) ≫ (arrowOpIso L.obj).hom := by
        dsimp only [codFiberOpIso]
        exact pullback.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, hsnd, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
      change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op u)
          (p.1, (arrowOpIso L.obj).hom.app (op u)
            ((SSet.opFunctor.map (underSliceToEdgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y) ≫
              pullback.snd _ _)).app (op u) ((vertexOverSliceOpIso L.obj y).inv.app (op u) p.2))) = _
      rw [arrowOpIso_hom_eval]
      have hlift : underSliceToEdgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y) ≫
          pullback.snd (endpointVertex L.obj.op (SSet.opObjEquiv.symm y)) (internalHomEdgeEval₀ L.obj.op) =
          MonoidalClosed.curry (underSliceConeCollapsePrism L.obj.op (SSet.opObjEquiv.symm y)) :=
        pullback.lift_snd _ _ _
      rw [hlift]
      have hev := congrArg (fun ψ ↦ ψ.app (SimplexCategory.rev.op.obj (op u))
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
          SSet.opObjEquiv ((vertexOverSliceOpIso L.obj y).inv.app (op u) p.2)))
        (MonoidalClosed.uncurry_curry (underSliceConeCollapsePrism L.obj.op (SSet.opObjEquiv.symm y)))
      change SSet.opObjEquiv ((MonoidalClosed.uncurry
          (MonoidalClosed.curry (underSliceConeCollapsePrism L.obj.op (SSet.opObjEquiv.symm y)))).app
            (SimplexCategory.rev.op.obj (op u))
            (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
              SSet.opObjEquiv ((vertexOverSliceOpIso L.obj y).inv.app (op u) p.2))) = _
      rw [hev]
      have hrhs : (vertexOverSliceToCodFiber L y ≫
          pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom) =
          MonoidalClosed.curry (vertexOverSlicePrism L.obj y) :=
        pullback.lift_snd _ _ _
      rw [hrhs]
      have hrhs2 := congrArg (fun ψ ↦ ψ.app (op u) p)
        (MonoidalClosed.uncurry_curry (vertexOverSlicePrism L.obj y))
      change _ = (MonoidalClosed.uncurry (MonoidalClosed.curry (vertexOverSlicePrism L.obj y))).app (op u) p
      rw [hrhs2]
      change SSet.opObjEquiv ((underSliceSimplexToCone L.obj.op (SSet.opObjEquiv.symm y)
          (underSliceSimplexOfCone L.obj.op (SSet.opObjEquiv.symm y)
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm p.2.1))
            (vertexOverSlice_cone_cond L.obj y p.2))).app (op u)
          ((leftConeCollapseMap u.len).app (op u)
            (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
              SSet.stdSimplex.objEquiv.symm (𝟙 u)))) =
        (vertexOverSlicePrism L.obj y).app (op u) p
      rw [underSliceSimplexToCone_ofCone]
      change SSet.opObjEquiv (L.obj.op.map
          (SSet.stdSimplex.objEquiv ((leftConeCollapseMap u.len).app (op u)
            (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
              SSet.stdSimplex.objEquiv.symm (𝟙 u)))).op
          (SSet.opObjEquiv.symm p.2.1)) = _
      change L.obj.map (SimplexCategory.rev.map _).op p.2.1 = L.obj.map _ p.2.1
      congr 2; apply congrArg L.obj.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
      rw [vertexOverSliceTheta, simplexApply_simplexHom]
      change (Fin.rev ((SSet.stdSimplex.objEquiv ((leftConeCollapseMap u.len).app (op u)
          (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
            SSet.stdSimplex.objEquiv.symm (𝟙 u)))).toOrderHom (Fin.rev t))).1 = _
      rw [Fin.val_rev]
      have hcol : (SSet.stdSimplex.objEquiv ((leftConeCollapseMap u.len).app (op u)
          (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1),
            SSet.stdSimplex.objEquiv.symm (𝟙 u)))).toOrderHom (Fin.rev t) =
          if (SSet.stdSimplex.objEquiv (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1))).toOrderHom (Fin.rev t) = 0
          then 0 else (Fin.rev t).succ := by
        dsimp [leftConeCollapseMap]
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hcol]
      by_cases h0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0
      · have h1 : (SSet.stdSimplex.objEquiv (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1))).toOrderHom
            (Fin.rev t) = 1 := by
          change Fin.rev ((SSet.stdSimplex.objEquiv p.1).toOrderHom (Fin.rev (Fin.rev t))) = 1
          rw [Fin.rev_rev, h0]; rfl
        simp only [h0, h1, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.val_succ,
          Fin.val_rev]
        have ht : t.1 < u.len + 1 := t.2
        omega
      · have h1' := fin2_eq_one_of_ne_zero h0
        have h0' : (SSet.stdSimplex.objEquiv (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv.app (op u) p.1))).toOrderHom
            (Fin.rev t) = 0 := by
          change Fin.rev ((SSet.stdSimplex.objEquiv p.1).toOrderHom (Fin.rev (Fin.rev t))) = 0
          rw [Fin.rev_rev, h1']; rfl
        simp only [h0, h0', ↓reduceIte, Fin.val_zero]
        omega
  let e1 : (⟨vertexOverSlice L.obj y, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(underSlice L.obj.op (SSet.opObjEquiv.symm y)).op, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (vertexOverSliceOpIso L.obj y).inv
      inv := ObjectProperty.homMk (vertexOverSliceOpIso L.obj y).hom
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (vertexOverSliceOpIso L.obj y).inv_hom_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (vertexOverSliceOpIso L.obj y).hom_inv_id }
  let e2 : (⟨(edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)).op, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨codFiber L y, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (codFiberOpIso L y).hom
      inv := ObjectProperty.homMk (codFiberOpIso L y).inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (codFiberOpIso L y).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (codFiberOpIso L y).inv_hom_id }
  have heq : (ObjectProperty.homMk (vertexOverSliceToCodFiber L y) :
      (⟨vertexOverSlice L.obj y, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨codFiber L y, inferInstance⟩) =
      e1.hom ≫ opQCatMap (ObjectProperty.homMk (underSliceToEdgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y)) :
        (⟨underSlice L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj.op (SSet.opObjEquiv.symm y), inferInstance⟩) ≫ e2.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hcomm.symm
  dsimp only
  rw [heq]
  exact (isBicategoricalEquivalence_of_qcatIso e1).comp
    (hop.comp (isBicategoricalEquivalence_of_qcatIso e2))

/-! ## Section 4B: Base-Change Equivalence on Simplices via Left Mapping Space Recognition -/

private lemma underSliceSimplexToCone_d0_local (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫ underSliceSimplexToCone Q x u =
      SSet.yonedaEquiv.symm u ≫ underSliceProjection Q x := by
  unfold underSliceSimplexToCone
  rw [← Category.assoc]
  have hd0 : SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫
      (CoherentNerveMappingComparison.leftConeStdSimplexIso n).inv =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    rw [Iso.comp_inv_eq]
    exact (CoherentNerveMappingComparison.simplicialJoinRightInclusion_leftConeStdSimplexIso n).symm
  rw [hd0]
  exact (underSliceProjection_comp_eq_fixedBaseCone Q x (Δ[n] : SSet.{u})
    (SSet.yonedaEquiv.symm u)).symm

private lemma underSliceSimplexToCone_naturality_local {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌)
    {n : ℕ} (u : (underSlice X x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Y (F.app (op ⦋0⦌) x) ((underSliceMap F x).app (op ⦋n⦌) u) =
      underSliceSimplexToCone X x u ≫ F := by
  unfold underSliceSimplexToCone
  have hy : SSet.yonedaEquiv.symm ((underSliceMap F x).app (op ⦋n⦌) u) =
      SSet.yonedaEquiv.symm u ≫ underSliceMap F x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  unfold underSliceMap
  rw [Equiv.apply_symm_apply]
  change _ ≫ forgetAugmentation.{u}.map _ ≫
      forgetAugmentation.{u}.map (augmentedJoinMapOfUnderlying _ _ _ _) = _
  rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm u) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]; rfl
  have hu := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj X)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
    (SSet.yonedaEquiv.symm u) (𝟙 (underSlice X x))
  simp only [Category.comp_id] at hu
  rw [hu, Functor.map_comp, hT]
  simp only [Category.assoc]; rfl

/-- Concrete model of the left mapping space `leftMappingSpace Q a b`: an `n`-simplex is an
`(n + 1)`-simplex `τ : Q _⦋n + 1⦌` with vertex `0` equal to `a` and `0`-th face `d₀ τ` constant
at `b`. -/
private def concreteLeftMap (Q : SSet.{u}) (a b : Q _⦋0⦌) : SSet.{u} where
  obj U :=
    { τ : Q _⦋U.unop.len + 1⦌ //
      Q.map (SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0).op τ = a ∧
      Q.map (SimplexCategory.δ (0 : Fin (U.unop.len + 2))).op τ =
        Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b }
  map {U V} φ := TypeCat.ofHom fun τ ↦
    ⟨Q.map (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op τ.1, by
      rcases U with ⟨u⟩; rcases V with ⟨v⟩
      constructor
      · rw [sset_map_comp_apply, ← op_comp]
        have h0 : SimplexCategory.const ⦋0⦌ ⦋v.len + 1⦌ 0 ≫
            CoherentNerveMappingComparison.initialAdjoinHom φ.unop =
            SimplexCategory.const ⦋0⦌ ⦋u.len + 1⦌ 0 := by
          apply simplexHom_ext; intro t
          have ht := Fin.eq_zero t; subst ht; rfl
        rw [h0]; exact τ.2.1
      · rw [sset_map_comp_apply, ← op_comp]
        have hd0 : SimplexCategory.δ (0 : Fin (v.len + 2)) ≫
            CoherentNerveMappingComparison.initialAdjoinHom φ.unop =
            φ.unop ≫ SimplexCategory.δ (0 : Fin (u.len + 2)) := by
          apply simplexHom_ext; intro t; rfl
        rw [hd0, op_comp, ← sset_map_comp_apply, τ.2.2, sset_map_comp_apply, ← op_comp]
        have hc : φ.unop ≫ SimplexCategory.const u ⦋0⦌ 0 = SimplexCategory.const v ⦋0⦌ 0 := by
          apply simplexHom_ext; intro t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        rw [hc]⟩
  map_id U := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    have hid : CoherentNerveMappingComparison.initialAdjoinHom (𝟙 U.unop) = 𝟙 ⦋U.unop.len + 1⦌ := by
      apply simplexHom_ext; intro t; cases t using Fin.cases with | zero => rfl | succ j => rfl
    change Q.map (CoherentNerveMappingComparison.initialAdjoinHom (𝟙 U.unop)).op τ.1 = τ.1
    rw [hid, op_id, Q.map_id]; rfl
  map_comp {U V W} φ ψ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    have hcomp : CoherentNerveMappingComparison.initialAdjoinHom (ψ.unop ≫ φ.unop) =
        CoherentNerveMappingComparison.initialAdjoinHom ψ.unop ≫
          CoherentNerveMappingComparison.initialAdjoinHom φ.unop := by
      apply simplexHom_ext; intro t; cases t using Fin.cases with | zero => rfl | succ j => rfl
    change Q.map (CoherentNerveMappingComparison.initialAdjoinHom (ψ.unop ≫ φ.unop)).op τ.1 =
      Q.map (CoherentNerveMappingComparison.initialAdjoinHom ψ.unop).op
        (Q.map (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op τ.1)
    rw [hcomp, op_comp, sset_map_comp_apply]

/-- Functorial map on `concreteLeftMap` induced by `F : X ⟶ Y`. -/
private def concreteLeftMapMap {X Y : SSet.{u}} (F : X ⟶ Y) (a b : X _⦋0⦌) :
    concreteLeftMap X a b ⟶ concreteLeftMap Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b) where
  app U := TypeCat.ofHom fun τ ↦
    ⟨F.app (op ⦋U.unop.len + 1⦌) τ.1, by
      rcases U with ⟨u⟩
      constructor
      · rw [← NatTrans.naturality_apply F (SimplexCategory.const ⦋0⦌ ⦋u.len + 1⦌ 0).op τ.1, τ.2.1]
      · rw [← NatTrans.naturality_apply F (SimplexCategory.δ (0 : Fin (u.len + 2))).op τ.1, τ.2.2,
          NatTrans.naturality_apply F (SimplexCategory.const u ⦋0⦌ 0).op b]⟩
  naturality {U V} φ := by
    rcases U with ⟨u⟩; rcases V with ⟨v⟩
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    exact NatTrans.naturality_apply F
      (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op τ.1

/-- Canonical isomorphism `leftMappingSpace Q a b ≅ concreteLeftMap Q a b`. -/
private def concreteLeftMapToSimplex (Q : SSet.{u}) (a b : Q _⦋0⦌) (n : ℕ)
    (τ : (concreteLeftMap Q a b) _⦋n⦌) : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace Q a b :=
  let hcone : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
      SSet.yonedaEquiv.symm τ.1 = endpointVertex Q a := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, yonedaEquiv_endpointVertex]
    exact τ.2.1
  let u : (underSlice Q a).obj (op ⦋n⦌) :=
    underSliceSimplexOfCone Q a (SSet.yonedaEquiv.symm τ.1) hcone
  pullback.lift (SSet.yonedaEquiv.symm u) (toDeltaZero (Δ[n] : SSet.{u})) (by
    rw [← underSliceSimplexToCone_d0_local Q a u, underSliceSimplexToCone_ofCone]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
        SSet.yonedaEquiv.symm τ.1) = _
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, τ.2.2]
    rfl)

private def leftMappingSpaceConcreteIso (Q : SSet.{u}) (a b : Q _⦋0⦌) :
    leftMappingSpace Q a b ≅ concreteLeftMap Q a b where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        let u : (underSlice Q a).obj U := (leftMappingSpaceToUnderSlice Q a b).app U p
        let c : (Δ[U.unop.len + 1] : SSet.{u}) ⟶ Q := underSliceSimplexToCone Q a u
        ⟨SSet.yonedaEquiv c, by
          rcases U with ⟨⟨n⟩⟩
          constructor
          · have hv := congrArg SSet.yonedaEquiv (underSliceSimplexToCone_vertex0_local Q a u)
            rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_endpointVertex] at hv
            exact hv
          · have hd := congrArg SSet.yonedaEquiv (underSliceSimplexToCone_d0_local Q a u)
            change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
                underSliceSimplexToCone Q a u) = _ at hd
            rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hd
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := underSliceProjection Q a) (g := endpointVertex Q b)) (op ⦋n⦌)) p
            exact hd.trans hcond⟩
      naturality := fun {U V} φ ↦ by
        rcases U with ⟨⟨m⟩⟩; rcases V with ⟨⟨n⟩⟩
        rcases φ with ⟨φ⟩
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        have hnat := NatTrans.naturality_apply (leftMappingSpaceToUnderSlice Q a b) φ.op p
        change SSet.yonedaEquiv (underSliceSimplexToCone Q a
            ((leftMappingSpaceToUnderSlice Q a b).app (op ⦋n⦌) ((leftMappingSpace Q a b).map φ.op p))) =
          Q.map (CoherentNerveMappingComparison.initialAdjoinHom φ).op
            (SSet.yonedaEquiv (underSliceSimplexToCone Q a
              ((leftMappingSpaceToUnderSlice Q a b).app (op ⦋m⦌) p)))
        rw [hnat, underSliceSimplexToCone_map_local Q a φ, yonedaEquiv_stdSimplex_map_comp] }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun τ ↦
        SSet.yonedaEquiv (concreteLeftMapToSimplex Q a b U.unop.len τ)
      naturality := fun {U V} φ ↦ by
        rcases U with ⟨⟨m⟩⟩; rcases V with ⟨⟨n⟩⟩
        rcases φ with ⟨φ⟩
        apply ConcreteCategory.hom_ext; intro τ
        apply SSet.yonedaEquiv.symm.injective
        have hy : ∀ (w : (Δ[m] : SSet.{u}) ⟶ leftMappingSpace Q a b),
            SSet.yonedaEquiv.symm ((leftMappingSpace Q a b).map φ.op (SSet.yonedaEquiv w)) =
              SSet.stdSimplex.map φ ≫ w := fun w ↦ by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp]
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            (concreteLeftMapToSimplex Q a b n ((concreteLeftMap Q a b).map φ.op τ))) =
          SSet.yonedaEquiv.symm ((leftMappingSpace Q a b).map φ.op
            (SSet.yonedaEquiv (concreteLeftMapToSimplex Q a b m τ)))
        rw [Equiv.symm_apply_apply, hy]
        dsimp only [concreteLeftMapToSimplex]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
          apply SSet.yonedaEquiv.injective
          apply underSliceSimplexToCone_injective Q a
          rw [Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone,
            yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply,
            underSliceSimplexToCone_map_local Q a φ, underSliceSimplexToCone_ofCone]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
          rfl
        · apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro _
          apply SSet.stdSimplex.ext; intro t
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro p
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (concreteLeftMapToSimplex Q a b n _)) =
      SSet.yonedaEquiv.symm p
    rw [Equiv.symm_apply_apply]
    dsimp only [concreteLeftMapToSimplex]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      apply underSliceSimplexToCone_injective Q a
      rw [Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (underSliceSimplexToCone Q a
          ((leftMappingSpaceToUnderSlice Q a b).app (op ⦋n⦌) p))) = _
      rw [Equiv.symm_apply_apply]
      change underSliceSimplexToCone Q a ((leftMappingSpaceToUnderSlice Q a b).app (op ⦋n⦌) p) =
        underSliceSimplexToCone Q a (SSet.yonedaEquiv (SSet.yonedaEquiv.symm p ≫
          leftMappingSpaceToUnderSlice Q a b))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro _
      apply SSet.stdSimplex.ext; intro t
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  inv_hom_id := by
    apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro τ
    apply Subtype.ext
    let hcone : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
        SSet.yonedaEquiv.symm τ.1 = endpointVertex Q a := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, yonedaEquiv_endpointVertex]
      exact τ.2.1
    let u : (underSlice Q a).obj (op ⦋n⦌) :=
      underSliceSimplexOfCone Q a (SSet.yonedaEquiv.symm τ.1) hcone
    have hfst : (leftMappingSpaceToUnderSlice Q a b).app (op ⦋n⦌)
        (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm u) (toDeltaZero (Δ[n] : SSet.{u})) (by
          rw [← underSliceSimplexToCone_d0_local Q a u, underSliceSimplexToCone_ofCone]
          apply SSet.yonedaEquiv.injective
          change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
              SSet.yonedaEquiv.symm τ.1) = _
          rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, τ.2.2]
          rfl))) = u := by
      rw [← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
      rw [pullback.lift_fst, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (underSliceSimplexToCone Q a
      ((leftMappingSpaceToUnderSlice Q a b).app (op ⦋n⦌)
        (SSet.yonedaEquiv (concreteLeftMapToSimplex Q a b n τ)))) = τ.1
    dsimp only [concreteLeftMapToSimplex]
    rw [hfst, underSliceSimplexToCone_ofCone, Equiv.apply_symm_apply]

private lemma leftMappingSpaceConcreteIso_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (a b : X _⦋0⦌) :
    leftMappingSpaceMap F a b ≫
        (leftMappingSpaceConcreteIso Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)).hom =
      (leftMappingSpaceConcreteIso X a b).hom ≫ concreteLeftMapMap F a b := by
  apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro p
  apply Subtype.ext
  have hfst : (leftMappingSpaceToUnderSlice Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)).app (op ⦋n⦌)
      ((leftMappingSpaceMap F a b).app (op ⦋n⦌) p) =
      (underSliceMap F a).app (op ⦋n⦌) ((leftMappingSpaceToUnderSlice X a b).app (op ⦋n⦌) p) := by
    change ((leftMappingSpaceMap F a b ≫ pullback.fst _ _).app (op ⦋n⦌)) p = _
    rw [leftMappingSpaceMap, pullback.lift_fst]; rfl
  change SSet.yonedaEquiv (underSliceSimplexToCone Y (F.app (op ⦋0⦌) a)
      ((leftMappingSpaceToUnderSlice Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)).app (op ⦋n⦌)
        ((leftMappingSpaceMap F a b).app (op ⦋n⦌) p))) =
    F.app (op ⦋n + 1⦌) (SSet.yonedaEquiv (underSliceSimplexToCone X a
      ((leftMappingSpaceToUnderSlice X a b).app (op ⦋n⦌) p)))
  rw [hfst, underSliceSimplexToCone_naturality_local, SSet.yonedaEquiv_comp]

/-- Restriction of `relSub (tailChainSub L.obj σ)` along a simplex operator `α : ⦋r⦌ ⟶ ⦋m⦌`. -/
private abbrev relSubPullback {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) : SSet.{u} :=
  (relSub (fun i : Fin (r + 1) ↦ tailChainSub L.obj σ (simplexApply α i)) : SSet.{u})

/-- Canonical map `relSubPullback L σ α ⟶ relSub (tailChainSub L.obj σ)`. -/
private def relSubPullbackToRelSub {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) :
    relSubPullback L σ α ⟶ (relSub (tailChainSub L.obj σ) : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    ⟨((SSet.stdSimplex.map α).app U p.1.1, p.1.2), by
      intro i V φ hφ
      have hmax : ∀ t : Fin (V.unop.len + 1),
          simplexApply α ((SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map φ p.1.1)).toOrderHom t) ≤ i :=
        hφ
      by_cases hne : Nonempty (Fin (V.unop.len + 1))
      · let s0 : Fin (V.unop.len + 1) := ⟨V.unop.len, Nat.lt_succ_self _⟩
        let k : Fin (r + 1) := (SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map φ p.1.1)).toOrderHom s0
        have hk : ∀ t : Fin (V.unop.len + 1),
            (SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map φ p.1.1)).toOrderHom t ≤ k := fun t ↦
          (SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map φ p.1.1)).toOrderHom.monotone
            (Fin.le_def.2 (Nat.le_of_lt_succ t.2))
        have hmem : (tailChainAmbient L.obj σ).map φ p.1.2 ∈
            (tailChainSub L.obj σ (simplexApply α k)).obj V := p.2 k φ hk
        have hki : simplexApply α k ≤ i := hmax s0
        exact tailChainSub_mono L.obj σ hki V hmem
      · exact absurd ⟨⟨0, Nat.zero_lt_succ _⟩⟩ hne⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; apply Prod.ext
    · exact (NatTrans.naturality_apply (SSet.stdSimplex.map α) φ p.1.1).symm
    · rfl

/-- The pullback `Δ[r] ×_L L^{Δ[1]}` along `stdSimplex.map α ≫ σ`. -/
private abbrev arrowCodPullback {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) : SSet.{u} :=
  pullback (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom

/-- The comparison map `relSubPullback L σ α ⟶ arrowCodPullback L σ α`. -/
private def arrowCodBaseChangeMap {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) :
    relSubPullback L σ α ⟶ arrowCodPullback L σ α :=
  pullback.lift
    (relSubProj (fun i : Fin (r + 1) ↦ tailChainSub L.obj σ (simplexApply α i)))
    (relSubPullbackToRelSub L σ α ≫ tailChainToArrowCod L σ ≫ pullback.snd σ (qcatArrowCod L).hom)
    (by
      simp only [Category.assoc, ← pullback.condition]
      rw [← Category.assoc (tailChainToArrowCod L σ), tailChainToArrowCod_fst,
        ← Category.assoc]
      rfl)

private lemma stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) :=
  quasicategory_of_iso (SSet.stdSimplex.isoNerve d)

private lemma innerFibration_of_monoRLP {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    SSet.InnerFibration f := by
  rw [SSet.innerFibration_iff]
  intro K L m hm
  cases hm with
  | @intro d r hr0 hrd =>
    exact hf (SSet.horn.{u} (d + 2) r).ι inferInstance

private lemma relSubPullback_quasicategory {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) :
    SSet.Quasicategory (relSubPullback L σ α) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory (Δ[r] : SSet.{u}) := stdSimplex_quasicategory r
  have hmono : ∀ i j : Fin (r + 1), i ≤ j →
      tailChainSub L.obj σ (simplexApply α i) ≤ tailChainSub L.obj σ (simplexApply α j) :=
    fun _ _ h ↦ tailChainSub_mono L.obj σ (α.toOrderHom.monotone h)
  have hq : ∀ i : Fin (r + 1), SSet.Quasicategory (tailChainSub L.obj σ (simplexApply α i) : SSet.{u}) :=
    fun i ↦ by
      have h1 : SSet.InnerFibration (tailChainSubProj L.obj σ (simplexApply α i)) :=
        innerFibration_of_monoRLP _ (tailChainSubProj_mem_monoRLP L.obj σ (simplexApply α i))
      have h2 : SSet.InnerFibration (tailOverSliceToVertex L.obj σ (simplexApply α i)) :=
        innerFibration_of_monoRLP _ (tailOverSliceToVertex_mem_monoRLP L.obj σ (simplexApply α i))
      have : SSet.Quasicategory L.obj.op := (opQCat L).property
      have : SSet.Quasicategory (underSlice L.obj.op (SSet.opObjEquiv.symm
          (simplexVertex σ (simplexApply α i)))).op :=
        (opQCat ⟨underSlice L.obj.op (SSet.opObjEquiv.symm
          (simplexVertex σ (simplexApply α i))), inferInstance⟩).property
      have : SSet.Quasicategory (vertexOverSlice L.obj (simplexVertex σ (simplexApply α i))) :=
        quasicategory_of_iso (vertexOverSliceOpIso L.obj (simplexVertex σ (simplexApply α i))).symm
      have : SSet.Quasicategory (tailOverSlice L.obj σ (simplexApply α i)) :=
        SSet.quasicategory_of_innerFibration (tailOverSliceToVertex L.obj σ (simplexApply α i))
      exact SSet.quasicategory_of_innerFibration (tailChainSubProj L.obj σ (simplexApply α i))
  have : SSet.InnerFibration (relSubProj (fun i : Fin (r + 1) ↦ tailChainSub L.obj σ (simplexApply α i))) :=
    relSubProj_innerFibration _ hmono hq
  exact SSet.quasicategory_of_innerFibration
    (relSubProj (fun i : Fin (r + 1) ↦ tailChainSub L.obj σ (simplexApply α i)))

private lemma arrowCodPullback_quasicategory {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) :
    SSet.Quasicategory (arrowCodPullback L σ α) := by
  have : SSet.Quasicategory (Δ[r] : SSet.{u}) := stdSimplex_quasicategory r
  have : SSet.InnerFibration (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom) :=
    (qcatIsofibration_pullback_fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom
      (qcatIsofibration_qcatArrowCod L)).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom)

private lemma monoRLP_vertex_surjective {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    Function.Surjective (f.app (op ⦋0⦌)) := by
  intro y
  let bot0 : SSet.Subcomplex (Δ[0] : SSet.{u}) := ⊥
  have : HasLiftingProperty bot0.ι f := hf bot0.ι inferInstance
  let u : (bot0 : SSet.{u}) ⟶ X :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ False.elim p.2
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro p; exact False.elim p.2 }
  let sq : CommSq u bot0.ι f (SSet.yonedaEquiv.symm y) :=
    ⟨by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; exact False.elim p.2⟩
  obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq
  refine ⟨SSet.yonedaEquiv l.l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]

private lemma vertexOverSliceToCodFiber_vertex_surjective (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) :
    Function.Surjective ((vertexOverSliceToCodFiber L y).app (op ⦋0⦌)) := by
  intro p
  let q : ((ihom (Δ[1] : SSet.{u})).obj L.obj) _⦋0⦌ :=
    (pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom).app (op ⦋0⦌) p
  let evPair : ((Δ[1] : SSet.{u}) ⊗ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) _⦋1⦌ :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q)
  let e1 : L.obj _⦋1⦌ :=
    ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op ⦋1⦌) evPair
  have he1_tgt : L.obj.map (rightIncl 0 0).op e1 = y := by
    have hnat : L.obj.map (rightIncl 0 0).op e1 =
        ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op ⦋0⦌)
          ((Δ[1] : SSet.{u}).map (rightIncl 0 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
            ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (rightIncl 0 0).op
              (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q)) :=
      (NatTrans.naturality_apply
        ((ihom.ev (Δ[1] : SSet.{u})).app L.obj) (rightIncl 0 0).op evPair).symm
    rw [hnat]
    have h1 : (Δ[1] : SSet.{u}).map (rightIncl 0 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      rw [stdSimplex_map_objEquiv_symm]
      apply SSet.stdSimplex.ext; intro t
      have ht : t = 0 := Fin.eq_zero t
      subst ht; rfl
    have h2 : ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (rightIncl 0 0).op
        (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q) = q := by
      rw [sset_map_comp_apply, ← op_comp]
      have hconst : rightIncl 0 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        apply simplexHom_ext; intro t
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      rw [hconst, op_id, sset_map_id_apply]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex L.obj y) (g := (qcatArrowCod L).hom)) (op ⦋0⦌)) p
    rw [h1, h2]
    have hev : ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex1, q) =
        (qcatArrowCod L).hom.app (op ⦋0⦌) q := by
      rw [qcatArrowCod_eq_internalHomEdgeEval₁]; rfl
    rw [hev]
    have h0 : (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom).app (op ⦋0⦌) p =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply SSet.stdSimplex.ext; intro t
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    exact hcond.symm.trans (by
      change (endpointVertex L.obj y).app (op ⦋0⦌)
        ((pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom).app (op ⦋0⦌) p) = y
      rw [h0]
      exact yonedaEquiv_endpointVertex L.obj y)
  let v0 : (vertexOverSlice L.obj y) _⦋0⦌ := ⟨e1, he1_tgt⟩
  refine ⟨v0, ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro _
    apply SSet.stdSimplex.ext; intro t
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · rw [← MonoidalClosed.curry_uncurry (SSet.yonedaEquiv.symm
        ((vertexOverSliceToCodFiber L y).app (op ⦋0⦌) v0) ≫
        pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom),
      ← MonoidalClosed.curry_uncurry (SSet.yonedaEquiv.symm p ≫
        pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom)]
    congr 1
    apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro ⟨ε, δ⟩
    rcases W with ⟨w⟩
    have h_lhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        ((vertexOverSliceToCodFiber L y).app (op ⦋0⦌) v0) ≫
        pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom)).app (op w) (ε, δ) =
        L.obj.map (vertexOverSliceTheta w ε).op
          (L.obj.map (joinMapLeft (SimplexCategory.const w ⦋0⦌ 0) 0).op e1) := by
      have hy : SSet.yonedaEquiv.symm ((vertexOverSliceToCodFiber L y).app (op ⦋0⦌) v0) =
          SSet.yonedaEquiv.symm v0 ≫ vertexOverSliceToCodFiber L y := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hy, Category.assoc]
      have hv : vertexOverSliceToCodFiber L y ≫
          pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom =
          MonoidalClosed.curry (vertexOverSlicePrism L.obj y) := by
        dsimp [vertexOverSliceToCodFiber]; rw [pullback.lift_snd]
      rw [hv, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have hδ : δ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const w ⦋0⦌ 0) := by
        apply SSet.stdSimplex.ext; intro t
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change (vertexOverSlicePrism L.obj y).app (op w) (ε, (SSet.yonedaEquiv.symm v0).app (op w) δ) = _
      rw [hδ]
      have hy_v0 : (SSet.yonedaEquiv.symm v0).app (op w)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const w ⦋0⦌ 0)) =
          (vertexOverSlice L.obj y).map (SimplexCategory.const w ⦋0⦌ 0).op v0 := by
        change ((SSet.stdSimplex.map (SimplexCategory.const w ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm v0).app (op w))
          (SSet.stdSimplex.objEquiv.symm (𝟙 w)) = _
        have hcomp := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.const w ⦋0⦌ 0) (SSet.yonedaEquiv.symm v0)
        rw [Equiv.apply_symm_apply] at hcomp
        exact hcomp
      rw [hy_v0]; rfl
    have h_rhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm p ≫
        pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom)).app (op w) (ε, δ) =
        ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op w)
          (ε, ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const w ⦋0⦌ 0).op q) := by
      have hδ : δ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const w ⦋0⦌ 0) := by
        apply SSet.stdSimplex.ext; intro t
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [MonoidalClosed.uncurry_eq]
      change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op w)
        (ε, (pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom).app (op w)
          ((SSet.yonedaEquiv.symm p).app (op w) δ)) = _
      rw [hδ]
      have hnat := NatTrans.naturality_apply (pullback.snd (endpointVertex L.obj y) (qcatArrowCod L).hom)
        (SimplexCategory.const w ⦋0⦌ 0).op p
      have hy : (SSet.yonedaEquiv.symm p).app (op w)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const w ⦋0⦌ 0)) =
          (codFiber L y).map (SimplexCategory.const w ⦋0⦌ 0).op p := by
        change ((SSet.stdSimplex.map (SimplexCategory.const w ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm p).app (op w))
          (SSet.stdSimplex.objEquiv.symm (𝟙 w)) = _
        have hcomp := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.const w ⦋0⦌ 0) (SSet.yonedaEquiv.symm p)
        rw [Equiv.apply_symm_apply] at hcomp
        exact hcomp
      rw [hy, hnat]
      rfl
    rw [h_lhs, h_rhs, sset_map_comp_apply, ← op_comp]
    have hθ : vertexOverSliceTheta w ε ≫ joinMapLeft (SimplexCategory.const w ⦋0⦌ 0) 0 =
        SSet.stdSimplex.objEquiv ε := by
      apply simplexHom_ext; intro t
      rw [simplexApply_comp, vertexOverSliceTheta, joinMapLeft,
        simplexApply_simplexHom, simplexApply_simplexHom]
      by_cases h0 : (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0
      · have hle : t.1 ≤ w.len := Nat.le_of_lt_succ t.2
        simp only [h0, ↓reduceIte, hle, ↓reduceDIte]
        change 0 = ((SSet.stdSimplex.objEquiv ε).toOrderHom t).1
        rw [h0]; rfl
      · have h1 := fin2_eq_one_of_ne_zero h0
        have hnotle : ¬ w.len + 1 ≤ w.len := by omega
        simp only [h0, ↓reduceIte, hnotle, ↓reduceDIte]
        change 0 + 1 + (w.len + 1 - (w.len + 1)) = ((SSet.stdSimplex.objEquiv ε).toOrderHom t).1
        rw [h1]; simp
    rw [hθ]
    have hnat : L.obj.map (SSet.stdSimplex.objEquiv ε).op e1 =
        ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app (op w)
          ((Δ[1] : SSet.{u}).map (SSet.stdSimplex.objEquiv ε).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
            ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SSet.stdSimplex.objEquiv ε).op
              (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q)) :=
      (NatTrans.naturality_apply
        ((ihom.ev (Δ[1] : SSet.{u})).app L.obj) (SSet.stdSimplex.objEquiv ε).op evPair).symm
    rw [hnat]
    have h1 : (Δ[1] : SSet.{u}).map (SSet.stdSimplex.objEquiv ε).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = ε := by
      rw [stdSimplex_map_objEquiv_symm, Category.comp_id, Equiv.symm_apply_apply]
    have h2 : ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SSet.stdSimplex.objEquiv ε).op
        (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q) =
        ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const w ⦋0⦌ 0).op q := by
      rw [sset_map_comp_apply, ← op_comp]
      have hc : SSet.stdSimplex.objEquiv ε ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 =
          SimplexCategory.const w ⦋0⦌ 0 := by
        apply simplexHom_ext; intro t
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      rw [hc]
    rw [h1, h2]

private def tailChainFiberMap {m : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (i : Fin (m + 1)) :
    (tailChainSub L.obj σ i : SSet.{u}) ⟶ codFiber L (simplexVertex σ i) :=
  tailChainSubProj L.obj σ i ≫ tailOverSliceToVertex L.obj σ i ≫
    vertexOverSliceToCodFiber L (simplexVertex σ i)

private lemma tailChainFiberMap_vertex_surjective {m : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (i : Fin (m + 1)) :
    Function.Surjective ((tailChainFiberMap L σ i).app (op ⦋0⦌)) := by
  have : SSet.Quasicategory L.obj := L.property
  have h1 := monoRLP_vertex_surjective (tailChainSubProj L.obj σ i)
    (tailChainSubProj_mem_monoRLP L.obj σ i)
  have h2 := monoRLP_vertex_surjective (tailOverSliceToVertex L.obj σ i)
    (tailOverSliceToVertex_mem_monoRLP L.obj σ i)
  have h3 := vertexOverSliceToCodFiber_vertex_surjective L (simplexVertex σ i)
  exact h3.comp (h2.comp h1)

private lemma codFiber_quasicategory (L : SSet.QCat.{u}) (y : L.obj _⦋0⦌) :
    SSet.Quasicategory (codFiber L y) := by
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory 0
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj y) (qcatArrowCod L).hom
      (qcatIsofibration_qcatArrowCod L)).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (endpointVertex L.obj y) (qcatArrowCod L).hom)

private lemma tailChainFiberMap_isBicategoricalEquivalence {m : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (i : Fin (m + 1)) :
    have : SSet.Quasicategory L.obj := L.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (tailChainFiberMap L σ i) :
        (⟨(tailChainSub L.obj σ i : SSet.{u}), tailChainSub_quasicategory L.obj σ i⟩ : SSet.QCat.{u}) ⟶
        ⟨codFiber L (simplexVertex σ i), codFiber_quasicategory L (simplexVertex σ i)⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory L.obj.op := (opQCat L).property
  have : SSet.Quasicategory (underSlice L.obj.op (SSet.opObjEquiv.symm (simplexVertex σ i))).op :=
    (opQCat ⟨underSlice L.obj.op (SSet.opObjEquiv.symm (simplexVertex σ i)), inferInstance⟩).property
  have : SSet.Quasicategory (vertexOverSlice L.obj (simplexVertex σ i)) :=
    quasicategory_of_iso (vertexOverSliceOpIso L.obj (simplexVertex σ i)).symm
  have : SSet.InnerFibration (tailOverSliceToVertex L.obj σ i) :=
    innerFibration_of_monoRLP _ (tailOverSliceToVertex_mem_monoRLP L.obj σ i)
  have : SSet.Quasicategory (tailOverSlice L.obj σ i) :=
    SSet.quasicategory_of_innerFibration (tailOverSliceToVertex L.obj σ i)
  have : SSet.Quasicategory (tailChainSub L.obj σ i : SSet.{u}) :=
    tailChainSub_quasicategory L.obj σ i
  have : SSet.Quasicategory (codFiber L (simplexVertex σ i)) :=
    codFiber_quasicategory L (simplexVertex σ i)
  let f1 : (⟨(tailChainSub L.obj σ i : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨tailOverSlice L.obj σ i, inferInstance⟩ :=
    ObjectProperty.homMk (tailChainSubProj L.obj σ i)
  let f2 : (⟨tailOverSlice L.obj σ i, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨vertexOverSlice L.obj (simplexVertex σ i), inferInstance⟩ :=
    ObjectProperty.homMk (tailOverSliceToVertex L.obj σ i)
  let f3 : (⟨vertexOverSlice L.obj (simplexVertex σ i), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨codFiber L (simplexVertex σ i), inferInstance⟩ :=
    ObjectProperty.homMk (vertexOverSliceToCodFiber L (simplexVertex σ i))
  have h1 : IsBicategoricalEquivalence f1 :=
    monoRLP_isBicategoricalEquivalence f1 (tailChainSubProj_mem_monoRLP L.obj σ i)
  have h2 : IsBicategoricalEquivalence f2 :=
    monoRLP_isBicategoricalEquivalence f2 (tailOverSliceToVertex_mem_monoRLP L.obj σ i)
  have h3 : IsBicategoricalEquivalence f3 :=
    vertexOverSliceToCodFiber_isBicategoricalEquivalence L (simplexVertex σ i)
  exact h1.comp (h2.comp h3)

private def tailChainFiberIncl {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) (t : Fin (r + 1)) :
    (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) ⟶ relSubPullback L σ α where
  app U := TypeCat.ofHom fun x ↦
    ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋r⦌ t), x.1), by
      intro i V φ hφ
      have hti : t ≤ i := hφ ⟨0, Nat.zero_lt_succ _⟩
      exact tailChainSub_mono L.obj σ (α.toOrderHom.monotone hti) V
        ((tailChainSub L.obj σ (simplexApply α t)).map φ x.2)⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
    · apply SSet.stdSimplex.ext; intro s; rfl
    · rfl

private def codFiberToArrowCodPullback {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) (t : Fin (r + 1)) :
    codFiber L (simplexVertex σ (simplexApply α t)) ⟶ arrowCodPullback L σ α :=
  pullback.lift
    (pullback.fst _ _ ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.map _), ← SSet.stdSimplex.map_comp]
      have h1 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t ≫ α) ≫ σ =
          endpointVertex L.obj (simplexVertex σ (simplexApply α t)) := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_endpointVertex]
        change σ.app (op ⦋0⦌) ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t ≫ α)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
          σ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm
            (simplexHom (fun _ ↦ simplexApply α t) (fun _ _ _ ↦ le_rfl)))
        congr 1
      rw [h1]
      exact pullback.condition)

private lemma tailChainFiberMap_comm {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) (t : Fin (r + 1)) :
    tailChainFiberIncl L σ α t ≫ arrowCodBaseChangeMap L σ α =
      tailChainFiberMap L σ (simplexApply α t) ≫ codFiberToArrowCodPullback L σ α t := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowCodBaseChangeMap, pullback.lift_fst, Category.assoc,
      codFiberToArrowCodPullback, pullback.lift_fst]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.ext; intro s; rfl
  · rw [Category.assoc, arrowCodBaseChangeMap, pullback.lift_snd, Category.assoc,
      codFiberToArrowCodPullback, pullback.lift_snd]
    rw [← MonoidalClosed.curry_uncurry (tailChainFiberIncl L σ α t ≫
        relSubPullbackToRelSub L σ α ≫ tailChainToArrowCod L σ ≫
        pullback.snd σ (qcatArrowCod L).hom),
      ← MonoidalClosed.curry_uncurry (tailChainFiberMap L σ (simplexApply α t) ≫
        pullback.snd (endpointVertex L.obj (simplexVertex σ (simplexApply α t)))
          (qcatArrowCod L).hom)]
    congr 1
    apply NatTrans.ext; funext U; rcases U with ⟨u⟩; apply ConcreteCategory.hom_ext; intro ⟨ε, x⟩
    have h_lhs : (MonoidalClosed.uncurry
        (tailChainFiberIncl L σ α t ≫ relSubPullbackToRelSub L σ α ≫
          tailChainToArrowCod L σ ≫ pullback.snd σ (qcatArrowCod L).hom)).app (op u) (ε, x) =
        tailChainArrowPrismApp L.obj σ (op u)
          (ε, (relSubPullbackToRelSub L σ α).app (op u) ((tailChainFiberIncl L σ α t).app (op u) x)) := by
      have h1 : tailChainToArrowCod L σ ≫ pullback.snd σ (qcatArrowCod L).hom =
          MonoidalClosed.curry (tailChainArrowPrism L.obj σ) := by
        dsimp [tailChainToArrowCod]; rw [pullback.lift_snd]
      rw [h1, ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      rfl
    have h_rhs : (MonoidalClosed.uncurry
        (tailChainFiberMap L σ (simplexApply α t) ≫
          pullback.snd (endpointVertex L.obj (simplexVertex σ (simplexApply α t))) (qcatArrowCod L).hom)).app (op u) (ε, x) =
        L.obj.map (vertexOverSliceTheta u ε).op
          (((tailOverSliceToVertex L.obj σ (simplexApply α t)).app (op u)
            ((tailChainSubProj L.obj σ (simplexApply α t)).app (op u) x)).1) := by
      have h1 : vertexOverSliceToCodFiber L (simplexVertex σ (simplexApply α t)) ≫
          pullback.snd _ _ = MonoidalClosed.curry (vertexOverSlicePrism L.obj (simplexVertex σ (simplexApply α t))) := by
        dsimp [vertexOverSliceToCodFiber]; rw [pullback.lift_snd]
      dsimp only [tailChainFiberMap]
      rw [Category.assoc, Category.assoc, h1, ← Category.assoc,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      rfl
    rw [h_lhs, h_rhs]
    dsimp only [tailChainArrowPrismApp]
    by_cases hex0 : ∃ s : Fin (u.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom s = 0
    · simp only [hex0, ↓reduceDIte]
      dsimp only [tailChainArrowPrismNonempty]
      let S0 := Finset.univ.filter (fun s : Fin (u.len + 1) ↦ (SSet.stdSimplex.objEquiv ε).toOrderHom s = 0)
      have hS0 : S0.Nonempty := by
        obtain ⟨s, hs⟩ := hex0; exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
      let tMax := S0.max' hS0
      let inc : ⦋tMax.1⦌ ⟶ u :=
        simplexHom (fun a ↦ ⟨a.1, by have ha := a.2; change _ < tMax.1 + 1 at ha; have ht := tMax.2; omega⟩)
          (fun _ _ h ↦ Fin.mk_le_mk.2 h)
      have hnat := NatTrans.naturality_apply (tailChainSubProj L.obj σ (simplexApply α t)) inc.op x
      let βu : (Δ[m] : SSet.{u}).obj (op u) :=
        ((relSubPullbackToRelSub L σ α).app (op u) ((tailChainFiberIncl L σ α t).app (op u) x)).1.1
      let incV : ⦋u.len + 1 + 0⦌ ⟶ ⦋u.len + 1 + (m - (simplexApply α t).1)⦌ :=
        simplexHom (fun a ↦ ⟨a.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)
      change L.obj.map (tailChainArrowTheta βu tMax).op
        (((tailChainSubProj L.obj σ (simplexApply α t)).app (op ⦋tMax.1⦌)
          ((tailChainSub L.obj σ (simplexApply α t) : SSet.{u}).map inc.op x)).1) =
        L.obj.map (vertexOverSliceTheta u ε).op
          (L.obj.map incV.op
            (((tailChainSubProj L.obj σ (simplexApply α t)).app (op u) x).1))
      rw [hnat]
      change L.obj.map (tailChainArrowTheta βu tMax).op
        (L.obj.map (joinMapLeft inc (m - (simplexApply α t).1)).op
          (((tailChainSubProj L.obj σ (simplexApply α t)).app (op u) x).1)) = _
      let y : L.obj _⦋u.len + 1 + (m - (simplexApply α t).1)⦌ :=
        ((tailChainSubProj L.obj σ (simplexApply α t)).app (op u) x).1
      have hcomp_lhs : L.obj.map (tailChainArrowTheta βu tMax).op
          (L.obj.map (joinMapLeft inc (m - (simplexApply α t).1)).op y) =
          L.obj.map (tailChainArrowTheta βu tMax ≫ joinMapLeft inc (m - (simplexApply α t).1)).op y := by
        rw [op_comp, L.obj.map_comp]; rfl
      have hcomp_rhs : L.obj.map (vertexOverSliceTheta u ε).op
          (L.obj.map incV.op y) =
          L.obj.map (vertexOverSliceTheta u ε ≫ incV).op y := by
        rw [op_comp, L.obj.map_comp]; rfl
      rw [hcomp_lhs, hcomp_rhs]
      congr 2; apply congrArg L.obj.map; apply congrArg Opposite.op; apply simplexHom_ext; intro s
      rw [simplexApply_comp, simplexApply_comp, tailChainArrowTheta, joinMapLeft,
        vertexOverSliceTheta, simplexApply_simplexHom, simplexApply_simplexHom,
        simplexApply_simplexHom, simplexApply_simplexHom]
      have htMax0 : (SSet.stdSimplex.objEquiv ε).toOrderHom tMax = 0 :=
        (Finset.mem_filter.1 (Finset.max'_mem S0 hS0)).2
      by_cases hs : s.1 ≤ tMax.1
      · have hs0 : (SSet.stdSimplex.objEquiv ε).toOrderHom s = 0 := by
          have hm := (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone (Fin.le_def.2 hs)
          rw [htMax0] at hm
          exact le_antisymm hm (Fin.zero_le _)
        have hlt : s.1 < tMax.1 + 1 := by omega
        split_ifs
        dsimp only [inc]; rw [simplexApply_simplexHom]
      · have hs_ne : (SSet.stdSimplex.objEquiv ε).toOrderHom s ≠ 0 := by
          intro h0
          have hle := Finset.le_max' S0 s (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
          exact hs hle
        split_ifs with h1
        · dsimp only at h1; omega
        · have hβ_eq : ((SSet.stdSimplex.objEquiv βu).toOrderHom s).1 =
              ((SSet.stdSimplex.objEquiv βu).toOrderHom tMax).1 := rfl
          change u.len + 1 + (tMax.1 + 1 + (((SSet.stdSimplex.objEquiv βu).toOrderHom s).1 -
              ((SSet.stdSimplex.objEquiv βu).toOrderHom tMax).1) - (tMax.1 + 1)) = u.len + 1 + 0
          rw [hβ_eq]; omega
    · simp only [hex0, ↓reduceDIte]
      have hconst : vertexOverSliceTheta u ε = SimplexCategory.const u ⦋0⦌ 0 ≫ rightIncl u.len 0 := by
        apply simplexHom_ext; intro s
        rw [vertexOverSliceTheta, simplexApply_comp, rightIncl, simplexApply_simplexHom,
          simplexApply_simplexHom]
        have hs_ne : (SSet.stdSimplex.objEquiv ε).toOrderHom s ≠ 0 := fun h0 ↦ hex0 ⟨s, h0⟩
        simp only [hs_ne, ↓reduceIte]; rfl
      rw [hconst, op_comp, ← sset_map_comp_apply,
        ((tailOverSliceToVertex L.obj σ (simplexApply α t)).app (op u)
          ((tailChainSubProj L.obj σ (simplexApply α t)).app (op u) x)).2]
      have hnat := ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.const u ⦋0⦌ 0).op).symm
        (SSet.stdSimplex.objEquiv.symm (simplexHom (fun _ ↦ simplexApply α t) (fun _ _ _ ↦ le_rfl)))
      refine (hnat.trans (congrArg (σ.app (op u)) ?_)).symm
      apply SSet.stdSimplex.ext; intro s; rfl

private lemma arrowCodBaseChangeMap_essSurj {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) :
    (SSet.hoFunctor.map (arrowCodBaseChangeMap L σ α)).toFunctor.EssSurj := by
  let F : (⟨relSubPullback L σ α, relSubPullback_quasicategory L σ α⟩ : SSet.QCat.{u}) ⟶
      ⟨arrowCodPullback L σ α, arrowCodPullback_quasicategory L σ α⟩ :=
    ObjectProperty.homMk (arrowCodBaseChangeMap L σ α)
  refine hoFunctorMap_essSurj_of_vertex_surjective F (fun q ↦ ?_)
  let t : Fin (r + 1) :=
    (SSet.stdSimplex.objEquiv
      ((pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋0⦌) q)).toOrderHom 0
  let q_fib : (codFiber L (simplexVertex σ (simplexApply α t))) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (𝟙 (Δ[0] : SSet.{u}))
      (SSet.yonedaEquiv.symm q ≫ pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom) (by
        rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          yonedaEquiv_endpointVertex]
        have hfst : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋0⦌) q =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) := by
          apply SSet.stdSimplex.ext; intro s
          have hs : s = 0 := Fin.eq_zero s
          subst hs; rfl
        rw [hfst]; rfl))
  obtain ⟨x, hx⟩ := tailChainFiberMap_vertex_surjective L σ (simplexApply α t) q_fib
  refine ⟨(tailChainFiberIncl L σ α t).app (op ⦋0⦌) x, ?_⟩
  have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app (tailChainFiberMap_comm L σ α t) (op ⦋0⦌)) x
  change ((tailChainFiberIncl L σ α t ≫ arrowCodBaseChangeMap L σ α).app (op ⦋0⦌)) x = q
  rw [hcomm]
  change (codFiberToArrowCodPullback L σ α t).app (op ⦋0⦌)
      ((tailChainFiberMap L σ (simplexApply α t)).app (op ⦋0⦌) x) = q
  rw [hx]
  apply SSet.yonedaEquiv.symm.injective
  have hy : SSet.yonedaEquiv.symm ((codFiberToArrowCodPullback L σ α t).app (op ⦋0⦌) q_fib) =
      SSet.yonedaEquiv.symm q_fib ≫ codFiberToArrowCodPullback L σ α t := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hq_fib : SSet.yonedaEquiv.symm q_fib =
      pullback.lift (𝟙 (Δ[0] : SSet.{u}))
        (SSet.yonedaEquiv.symm q ≫ pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom)
        (by
          rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            yonedaEquiv_endpointVertex]
          have hfst : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋0⦌) q =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) := by
            apply SSet.stdSimplex.ext; intro s
            have hs : s = 0 := Fin.eq_zero s
            subst hs; rfl
          rw [hfst]; rfl) :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  rw [hy, hq_fib]
  apply pullback.hom_ext
  · rw [Category.assoc, codFiberToArrowCodPullback, pullback.lift_fst, ← Category.assoc]
    rw [pullback.lift_fst, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply SSet.stdSimplex.ext; intro s
    have hs : s = 0 := Fin.eq_zero s
    subst hs; rfl
  · rw [Category.assoc, codFiberToArrowCodPullback, pullback.lift_snd]
    rw [pullback.lift_snd]

private lemma concreteLeftMapMap_isIso_of_empty {X Y : SSet.{u}} (F : X ⟶ Y) (a b : X _⦋0⦌)
    (hX : ∀ U, IsEmpty ((concreteLeftMap X a b).obj U))
    (hY : ∀ U, IsEmpty ((concreteLeftMap Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)).obj U)) :
    IsIso (concreteLeftMapMap F a b) := by
  refine ⟨⟨{ app := fun U ↦ TypeCat.ofHom fun y ↦ (hY U).elim y
             naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro y; exact (hY _).elim y },
    by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; exact (hX U).elim x,
    by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; exact (hY U).elim y⟩⟩

private def triAdjoinHom {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 2⦌ ⟶ ⦋n + 2⦌ :=
  simplexHom
    (fun t ↦ if h : t.1 < 2 then ⟨t.1, by omega⟩
      else ⟨(φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < m + 1; omega⟩).1 + 2, by
        have hlt := (φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < m + 1; omega⟩).2
        change _ < n + 1 at hlt; omega⟩)
    (fun a b hab ↦ Fin.mk_le_mk.2 (by
      change (if h : a.1 < 2 then (⟨a.1, by omega⟩ : Fin (n + 3))
        else ⟨(φ.toOrderHom ⟨a.1 - 2, by change a.1 - 2 < m + 1; omega⟩).1 + 2, _⟩).1 ≤
        (if h : b.1 < 2 then (⟨b.1, by omega⟩ : Fin (n + 3))
        else ⟨(φ.toOrderHom ⟨b.1 - 2, by change b.1 - 2 < m + 1; omega⟩).1 + 2, _⟩).1
      by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2
      · simp only [ha, hb, ↓reduceDIte]; exact hab
      · simp only [ha, hb, ↓reduceDIte]; omega
      · omega
      · simp only [ha, hb, ↓reduceDIte]
        let a' : Fin (m + 1) := ⟨a.1 - 2, by have := a.2; omega⟩
        let b' : Fin (m + 1) := ⟨b.1 - 2, by have := b.2; omega⟩
        have hm : φ.toOrderHom a' ≤ φ.toOrderHom b' :=
          φ.toOrderHom.monotone (Fin.mk_le_mk.2 (show a.1 - 2 ≤ b.1 - 2 by omega))
        exact Nat.add_le_add_right hm 2))

private lemma triAdjoinHom_id (n : ℕ) : triAdjoinHom (𝟙 ⦋n⦌) = 𝟙 ⦋n + 2⦌ := by
  apply simplexHom_ext; intro t
  dsimp only [triAdjoinHom]; rw [simplexApply_simplexHom]
  by_cases ht : t.1 < 2
  · simp only [ht, ↓reduceDIte]; rfl
  · simp only [ht, ↓reduceDIte]; change t.1 - 2 + 2 = t.1; omega

private lemma triAdjoinHom_comp {k m n : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    triAdjoinHom (φ ≫ ψ) = triAdjoinHom φ ≫ triAdjoinHom ψ := by
  apply simplexHom_ext; intro t
  rw [simplexApply_comp, triAdjoinHom, triAdjoinHom, triAdjoinHom,
    simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
  by_cases ht : t.1 < 2
  · simp only [ht, ↓reduceDIte]
  · simp only [ht, ↓reduceDIte]
    have hnot : ¬ (φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < k + 1; omega⟩).1 + 2 < 2 := by omega
    simp only [hnot, ↓reduceDIte]
    have heq : (⟨(φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < k + 1; omega⟩).1 + 2 - 2, by
        have hlt := (φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < k + 1; omega⟩).2
        change _ < m + 1 at hlt; omega⟩ : Fin (m + 1)) =
        φ.toOrderHom ⟨t.1 - 2, by change t.1 - 2 < k + 1; omega⟩ := by apply Fin.ext; dsimp; omega
    rw [heq]; rfl

private def edge01Hom (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
  simplexHom (fun t ↦ ⟨t.1, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 h)

private def tailFaceHom (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 2⦌ :=
  simplexHom (fun t ↦ ⟨t.1 + 2, by omega⟩) (fun _ _ h ↦ Fin.mk_le_mk.2 (by omega))

private def triMapSpace (E : SSet.{u}) (c : E _⦋1⦌) (b : E _⦋0⦌) : SSet.{u} where
  obj U :=
    { τ : E _⦋U.unop.len + 2⦌ //
      E.map (edge01Hom U.unop.len).op τ = c ∧
      E.map (tailFaceHom U.unop.len).op τ =
        E.map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op b }
  map {U V} φ := TypeCat.ofHom fun τ ↦
    ⟨E.map (triAdjoinHom φ.unop).op τ.1, by
      constructor
      · rw [sset_map_comp_apply, ← op_comp]
        have h1 : edge01Hom V.unop.len ≫ triAdjoinHom φ.unop = edge01Hom U.unop.len := by
          apply simplexHom_ext; intro t
          rw [simplexApply_comp, edge01Hom, edge01Hom, triAdjoinHom,
            simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
          have ht : t.1 < 2 := t.2
          simp only [ht, ↓reduceDIte]
        rw [h1]; exact τ.2.1
      · rw [sset_map_comp_apply, ← op_comp]
        have h2 : tailFaceHom V.unop.len ≫ triAdjoinHom φ.unop = φ.unop ≫ tailFaceHom U.unop.len := by
          apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, tailFaceHom, tailFaceHom, triAdjoinHom,
            simplexApply_simplexHom, simplexApply_simplexHom, simplexApply_simplexHom]
          have hnot : ¬ t.1 + 2 < 2 := by omega
          simp only [hnot, ↓reduceDIte]
          have heq : (⟨t.1 + 2 - 2, by omega⟩ : Fin (V.unop.len + 1)) = t := by apply Fin.ext; dsimp; omega
          rw [heq]; rfl
        rw [h2, op_comp, ← sset_map_comp_apply, τ.2.2, sset_map_comp_apply, ← op_comp]
        have hc : φ.unop ≫ SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0 =
            SimplexCategory.const ⦋V.unop.len⦌ ⦋0⦌ 0 := by
          apply simplexHom_ext; intro t
          exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        rw [hc]⟩
  map_id U := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change E.map (triAdjoinHom (𝟙 U.unop)).op τ.1 = τ.1
    rw [triAdjoinHom_id, op_id, sset_map_id_apply]
  map_comp {U V W} φ ψ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change E.map (triAdjoinHom (ψ.unop ≫ φ.unop)).op τ.1 =
      E.map (triAdjoinHom ψ.unop).op (E.map (triAdjoinHom φ.unop).op τ.1)
    rw [triAdjoinHom_comp, op_comp, sset_map_comp_apply]

private def triMapSpacePi1 (E : SSet.{u}) (c : E _⦋1⦌) (b : E _⦋0⦌) :
    triMapSpace E c b ⟶ concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c) b where
  app U := TypeCat.ofHom fun τ ↦
    ⟨E.map (SimplexCategory.δ (0 : Fin (U.unop.len + 3))).op τ.1, by
      constructor
      · rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0 ≫
            SimplexCategory.δ (0 : Fin (U.unop.len + 3)) =
            SimplexCategory.δ (0 : Fin 2) ≫ edge01Hom U.unop.len := by
          apply simplexHom_ext; intro t
          have ht : t = 0 := Fin.eq_zero t
          subst ht; rfl
        rw [h1, op_comp, ← sset_map_comp_apply, τ.2.1]
      · rw [sset_map_comp_apply, ← op_comp]
        have h2 : SimplexCategory.δ (0 : Fin (U.unop.len + 2)) ≫
            SimplexCategory.δ (0 : Fin (U.unop.len + 3)) = tailFaceHom U.unop.len := by
          apply simplexHom_ext; intro t; rfl
        rw [h2, τ.2.2]⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change E.map (SimplexCategory.δ (0 : Fin (V.unop.len + 3))).op (E.map (triAdjoinHom φ.unop).op τ.1) =
      E.map (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op
        (E.map (SimplexCategory.δ (0 : Fin (U.unop.len + 3))).op τ.1)
    rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
    congr 2; apply congrArg E.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
    rw [simplexApply_comp, simplexApply_comp, triAdjoinHom, simplexApply_simplexHom]
    cases t using Fin.cases with
    | zero => rfl
    | succ j =>
      have hnot : ¬ j.1 + 1 + 1 < 2 := by omega
      change (if h : j.1 + 1 + 1 < 2 then (⟨j.1 + 1 + 1, by omega⟩ : Fin (U.unop.len + 3)) else
        ⟨(φ.unop.toOrderHom ⟨j.1 + 1 + 1 - 2, by omega⟩).1 + 2, by
          have := (φ.unop.toOrderHom ⟨j.1 + 1 + 1 - 2, by omega⟩).2
          change _ < U.unop.len + 1 at this; omega⟩).1 = _
      simp only [hnot, ↓reduceDIte]
      have heq : (⟨j.1 + 1 + 1 - 2, by omega⟩ : Fin (V.unop.len + 1)) = j := by apply Fin.ext; dsimp; omega
      rw [heq]; rfl

private def factorThroughDelta {w : SimplexCategory} {n : ℕ} (f : w ⟶ ⦋n + 1⦌)
    (i : Fin (n + 2)) (hi : ∀ t, f.toOrderHom t ≠ i) : w ⟶ ⦋n⦌ :=
  simplexHom
    (fun t ↦ if h : (f.toOrderHom t).1 < i.1 then ⟨(f.toOrderHom t).1, by omega⟩
      else ⟨(f.toOrderHom t).1 - 1, by
        have hne : (f.toOrderHom t).1 ≠ i.1 := fun heq ↦ hi t (Fin.ext heq)
        have hlt := (f.toOrderHom t).2; change _ < n + 2 at hlt; omega⟩)
    (fun a b hab ↦ Fin.mk_le_mk.2 (by
      have hm := f.toOrderHom.monotone hab
      change (f.toOrderHom a).1 ≤ (f.toOrderHom b).1 at hm
      change (if h : (f.toOrderHom a).1 < i.1 then (⟨(f.toOrderHom a).1, by omega⟩ : Fin (n + 1))
        else ⟨(f.toOrderHom a).1 - 1, _⟩).1 ≤
        (if h : (f.toOrderHom b).1 < i.1 then (⟨(f.toOrderHom b).1, by omega⟩ : Fin (n + 1))
        else ⟨(f.toOrderHom b).1 - 1, _⟩).1
      by_cases ha : (f.toOrderHom a).1 < i.1 <;> by_cases hb : (f.toOrderHom b).1 < i.1
      · simp only [ha, hb, ↓reduceDIte]; exact hm
      · simp only [ha, hb, ↓reduceDIte]
        have hne : (f.toOrderHom b).1 ≠ i.1 := fun heq ↦ hi b (Fin.ext heq)
        omega
      · omega
      · simp only [ha, hb, ↓reduceDIte]; omega))

private lemma factorThroughDelta_comp_delta {w : SimplexCategory} {n : ℕ} (f : w ⟶ ⦋n + 1⦌)
    (i : Fin (n + 2)) (hi : ∀ t, f.toOrderHom t ≠ i) :
    factorThroughDelta f i hi ≫ SimplexCategory.δ i = f := by
  apply simplexHom_ext; intro t
  rw [simplexApply_comp, factorThroughDelta, simplexApply_simplexHom]
  change (i.succAbove (if h : (f.toOrderHom t).1 < i.1 then ⟨(f.toOrderHom t).1, _⟩
    else ⟨(f.toOrderHom t).1 - 1, _⟩)).1 = (f.toOrderHom t).1
  by_cases h : (f.toOrderHom t).1 < i.1
  · simp only [h, ↓reduceDIte]
    rw [Fin.succAbove_of_castSucc_lt i _ (Fin.lt_def.2 (by dsimp; exact h))]; rfl
  · simp only [h, ↓reduceDIte]
    have hne : (f.toOrderHom t).1 ≠ i.1 := fun heq ↦ hi t (Fin.ext heq)
    have hle : i ≤ (⟨(f.toOrderHom t).1 - 1, by
        have hlt := (f.toOrderHom t).2; change _ < n + 2 at hlt; omega⟩ : Fin (n + 1)).castSucc :=
      Fin.le_def.2 (by dsimp; omega)
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    change (f.toOrderHom t).1 - 1 + 1 = (f.toOrderHom t).1; omega

private lemma delta_cancel_right {w : SimplexCategory} {n : ℕ} {g₁ g₂ : w ⟶ ⦋n⦌}
    (i : Fin (n + 2)) (h : g₁ ≫ SimplexCategory.δ i = g₂ ≫ SimplexCategory.δ i) :
    g₁ = g₂ := by
  apply simplexHom_ext; intro t
  have ht := congrArg (fun ψ : w ⟶ ⦋n + 1⦌ ↦ ψ.toOrderHom t) h
  exact congrArg Fin.val (Fin.succAbove_right_injective ht)

private lemma factorThroughDelta_naturality {v w : SimplexCategory} {n : ℕ}
    (φ : v ⟶ w) (f : w ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : ∀ t, f.toOrderHom t ≠ i) :
    φ ≫ factorThroughDelta f i hi =
      factorThroughDelta (φ ≫ f) i (fun t ↦ hi (φ.toOrderHom t)) := by
  apply delta_cancel_right i
  rw [Category.assoc, factorThroughDelta_comp_delta, factorThroughDelta_comp_delta]

private lemma delta_mem_boundary {d : ℕ} (j : Fin (d + 2)) :
    (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j) : (Δ[d + 1] : SSet.{u}).obj (op ⦋d⦌)) ∈
      (∂Δ[d + 1] : SSet.Subcomplex (Δ[d + 1] : SSet.{u})).obj (op ⦋d⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨j, fun ⟨t, ht⟩ ↦ Fin.succAbove_ne j t ?_⟩
  change ((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j))).toOrderHom t) = j at ht
  rwa [Equiv.apply_symm_apply] at ht

private lemma horn_mem_exists_miss {n : ℕ} {k : Fin (n + 2)} {w : SimplexCategory}
    {σ : (Δ[n + 1] : SSet.{u}).obj (op w)}
    (hσ : σ ∈ (Λ[n + 1, k] : SSet.Subcomplex (Δ[n + 1] : SSet.{u})).obj (op w)) :
    ∃ i : Fin (n + 2), i ≠ k ∧ ∀ t, (SSet.stdSimplex.objEquiv σ).toOrderHom t ≠ i := by
  obtain ⟨i, hik, hnot⟩ := (SSet.mem_horn_iff_notMem_range σ k).1 hσ
  exact ⟨i, hik, fun t ht ↦ hnot ⟨t, ht⟩⟩

private lemma triAdjoinHom_delta {d : ℕ} (j : Fin (d + 2)) :
    triAdjoinHom (SimplexCategory.δ j) = SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d + 4)) := by
  apply simplexHom_ext; intro t
  rw [triAdjoinHom, simplexApply_simplexHom]
  change (if h : t.1 < 2 then (⟨t.1, by omega⟩ : Fin (d + 4))
    else ⟨(j.succAbove ⟨t.1 - 2, by omega⟩).1 + 2, by have := (j.succAbove ⟨t.1 - 2, by omega⟩).2; omega⟩).1 =
    ((⟨j.1 + 2, by omega⟩ : Fin (d + 4)).succAbove t).1
  by_cases ht : t.1 < 2
  · simp only [ht, ↓reduceDIte]
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
  · simp only [ht, ↓reduceDIte]
    by_cases hj : t.1 - 2 < j.1
    · rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.2 (by dsimp; exact hj)),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]
      change t.1 - 2 + 2 = t.1; omega
    · rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_def.2 (by dsimp; omega)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; omega))]
      change t.1 - 2 + 1 + 2 = t.1 + 1; omega

private lemma initialAdjoinHom_delta {d : ℕ} (j : Fin (d + 2)) :
    CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j) =
      SimplexCategory.δ (⟨j.1 + 1, by omega⟩ : Fin (d + 3)) := by
  apply simplexHom_ext; intro t
  cases t using Fin.cases with
  | zero =>
    change 0 = ((⟨j.1 + 1, by omega⟩ : Fin (d + 3)).succAbove 0).1
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
  | succ s =>
    change (j.succAbove s).1 + 1 = ((⟨j.1 + 1, _⟩ : Fin (d + 3)).succAbove s.succ).1
    by_cases hj : s.1 < j.1
    · rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.2 hj),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
    · rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_def.2 (by dsimp; omega)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; omega))]
      change s.1 + 1 + 1 = s.1 + 1 + 1; rfl

private noncomputable def triHornMap1 {E : SSet.{u}} (c : E _⦋1⦌) (b : E _⦋0⦌) :
    (d : ℕ) →
    (u : (∂Δ[d] : SSet.{u}) ⟶ triMapSpace E c b) →
    (v : (Δ[d] : SSet.{u}) ⟶ concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c) b) →
    (u ≫ triMapSpacePi1 E c b = (∂Δ[d] : SSet.Subcomplex (Δ[d] : SSet.{u})).ι ≫ v) →
    ((Λ[d + 2, (1 : Fin (d + 3))] : SSet.{u}) ⟶ E)
  | 0, _u, v, _sq => by
    classical
    let appFn : ∀ {w : SimplexCategory} (σ : (Λ[2, (1 : Fin 3)] : SSet.{u}).obj (op w)), E.obj (op w) :=
      fun {w} σ ↦
        let f : w ⟶ ⦋2⦌ := SSet.stdSimplex.objEquiv σ.1
        if h0 : ∀ t, f.toOrderHom t ≠ 0 then
          E.map (factorThroughDelta f 0 h0).op (SSet.yonedaEquiv v).1
        else
          have h2 : ∀ t, f.toOrderHom t ≠ 2 := by
            obtain ⟨i, hi1, him⟩ := horn_mem_exists_miss σ.2
            have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ him)
            have hi2 : i = 2 := by
              apply Fin.ext; have hlt := i.2
              have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hn1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              change i.1 = 2; omega
            exact hi2 ▸ him
          E.map (factorThroughDelta f 2 h2).op c
    have happ_h2 : ∀ {w : SimplexCategory} (σ : (Λ[2, (1 : Fin 3)] : SSet.{u}).obj (op w))
        (h2 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 2),
        appFn σ = E.map (factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 2 h2).op c := by
      intro w σ h2
      dsimp only [appFn]
      split_ifs with h0
      ·
        have hf1 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t = 1 := fun t ↦ by
          have hlt := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2; change _ < 3 at hlt
          have hn0 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 0 := fun h ↦ h0 t (Fin.ext h)
          have hn2 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 2 := fun h ↦ h2 t (Fin.ext h)
          apply Fin.ext; change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = 1; omega
        have hfac0 : factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 0 h0 =
            SimplexCategory.const w ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
          apply delta_cancel_right 0
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = _; rw [hf1 t]; rfl
        have hfac2 : factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 2 h2 =
            SimplexCategory.const w ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
          apply delta_cancel_right 2
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = _; rw [hf1 t]; rfl
        rw [hfac0, hfac2, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply,
          (SSet.yonedaEquiv v).2.1]
      · rfl
    exact
      { app := fun U ↦ TypeCat.ofHom fun σ ↦ appFn σ
        naturality := fun {U V} φ ↦ by
          rcases U with ⟨u⟩; rcases V with ⟨v'⟩; rcases φ with ⟨φ⟩
          apply ConcreteCategory.hom_ext; intro σ
          by_cases h0 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 0
          · have h0' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[2, (1 : Fin 3)] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ 0 :=
              fun t ↦ h0 (φ.toOrderHom t)
            change appFn ((Λ[2, (1 : Fin 3)] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            dsimp only [appFn]
            rw [dite_eq_left h0', dite_eq_left h0, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl
          · have h2 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 2 := by
              obtain ⟨i, hi1, him⟩ := horn_mem_exists_miss σ.2
              have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ him)
              have hi2 : i = 2 := by
                apply Fin.ext; have hlt := i.2
                have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
                have hn1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                change i.1 = 2; omega
              exact hi2 ▸ him
            have h2' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[2, (1 : Fin 3)] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ 2 :=
              fun t ↦ h2 (φ.toOrderHom t)
            change appFn ((Λ[2, (1 : Fin 3)] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            rw [happ_h2 _ h2', happ_h2 _ h2, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl }
  | d' + 1, u, v, sq => by
    classical
    let uFace : ∀ j : Fin (d' + 2), (triMapSpace E c b) _⦋d'⦌ := fun j ↦
      u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
    have hface_compat : ∀ (j₁ j₂ : Fin (d' + 2)) {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
        (h1 : ∀ t, f.toOrderHom t ≠ ⟨j₁.1 + 2, by change j₁.1 + 2 < d' + 4; omega⟩)
        (h2 : ∀ t, f.toOrderHom t ≠ ⟨j₂.1 + 2, by change j₂.1 + 2 < d' + 4; omega⟩),
        E.map (factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1).op (uFace j₁).1 =
          E.map (factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2).op (uFace j₂).1 := by
      suffices hlt_case : ∀ (j₁ j₂ : Fin (d' + 2)), j₁ < j₂ →
          ∀ {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
            (h1 : ∀ t, f.toOrderHom t ≠ ⟨j₁.1 + 2, by change j₁.1 + 2 < d' + 4; omega⟩)
            (h2 : ∀ t, f.toOrderHom t ≠ ⟨j₂.1 + 2, by change j₂.1 + 2 < d' + 4; omega⟩),
            E.map (factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1).op (uFace j₁).1 =
              E.map (factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2).op (uFace j₂).1 by
        intro j₁ j₂ w f h1 h2
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact hlt_case j₁ j₂ hlt f h1 h2
        · rfl
        · exact (hlt_case j₂ j₁ hgt f h2 h1).symm
      intro j₁ j₂ hlt w f h1 h2
      let g₁ := factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1
      let g₂ := factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2
      have hg1_miss : ∀ t, g₁.toOrderHom t ≠ ⟨j₂.1 + 1, by change j₂.1 + 1 < d' + 3; omega⟩ := by
        intro t heq
        have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ ψ.toOrderHom t)
          (factorThroughDelta_comp_delta f ⟨j₁.1 + 2, by omega⟩ h1)
        apply h2 t
        rw [← hc]
        change (⟨j₁.1 + 2, _⟩ : Fin (d' + 4)).succAbove (g₁.toOrderHom t) = ⟨j₂.1 + 2, _⟩
        rw [heq, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; omega))]
        apply Fin.ext; dsimp
      let h := factorThroughDelta g₁ ⟨j₂.1 + 1, by omega⟩ hg1_miss
      -- Simplicial identity: `δ j₁ ≫ δ j₂ = δ (j₂ - 1) ≫ δ j₁` for `j₁ < j₂`!
      cases d' with
      | zero =>
        -- `j₁ < j₂` in `Fin 2` means `j₁ = 0`, `j₂ = 1`, so `f` lands in `{0, 1}`!
        have hj1 : j₁ = 0 := by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
        have hj2 : j₂ = 1 := by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
        subst hj1; subst hj2
        have hf01 : ∀ t, (f.toOrderHom t).1 < 2 := fun t ↦ by
          have hlt3 := (f.toOrderHom t).2; change _ < 4 at hlt3
          have hn2 : (f.toOrderHom t).1 ≠ 2 := fun heq ↦ h1 t (Fin.ext heq)
          have hn3 : (f.toOrderHom t).1 ≠ 3 := fun heq ↦ h2 t (Fin.ext heq)
          omega
        let k : w ⟶ ⦋1⦌ := simplexHom (fun t ↦ ⟨(f.toOrderHom t).1, hf01 t⟩)
          (fun a b hab ↦ Fin.mk_le_mk.2 (f.toOrderHom.monotone hab))
        have hg1_eq : g₁ = k ≫ edge01Hom 0 := by
          apply delta_cancel_right ⟨(0 : Fin 2).1 + 2, by omega⟩
          dsimp only [g₁]
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
          change (f.toOrderHom t).1 = ((⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4).succAbove ⟨(f.toOrderHom t).1, by have := hf01 t; omega⟩).1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; exact hf01 t))]; rfl
        have hg2_eq : g₂ = k ≫ edge01Hom 0 := by
          apply delta_cancel_right ⟨(1 : Fin 2).1 + 2, by omega⟩
          dsimp only [g₂]
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
          change (f.toOrderHom t).1 = ((⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4).succAbove ⟨(f.toOrderHom t).1, by have := hf01 t; omega⟩).1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by have := hf01 t; dsimp; omega))]; rfl
        change E.map g₁.op (uFace 0).1 = E.map g₂.op (uFace 1).1
        rw [hg1_eq, hg2_eq, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply,
          (uFace 0).2.1, (uFace 1).2.1]
      | succ d'' =>
        let j₁' : Fin (d'' + 2) := ⟨j₁.1, by have h2lt := j₂.2; omega⟩
        let j₂' : Fin (d'' + 2) := ⟨j₂.1 - 1, by have h2lt := j₂.2; omega⟩
        have hsimp : SimplexCategory.δ j₂' ≫ SimplexCategory.δ j₁ =
            SimplexCategory.δ j₁' ≫ SimplexCategory.δ j₂ := by
          apply simplexHom_ext; intro t
          change (j₁.succAbove (j₂'.succAbove t)).1 = (j₂.succAbove (j₁'.succAbove t)).1
          by_cases ht1 : t.1 < j₁.1
          · have ht2 : t.1 < j₂'.1 := by dsimp [j₂']; omega
            rw [Fin.succAbove_of_castSucc_lt j₂' _ (Fin.lt_def.2 (by dsimp; exact ht2)),
              Fin.succAbove_of_castSucc_lt j₁ _ (Fin.lt_def.2 (by dsimp; exact ht1)),
              Fin.succAbove_of_castSucc_lt j₁' _ (Fin.lt_def.2 (by dsimp [j₁']; exact ht1)),
              Fin.succAbove_of_castSucc_lt j₂ _ (Fin.lt_def.2 (by dsimp; omega))]
          · by_cases ht2 : t.1 < j₂'.1
            · rw [Fin.succAbove_of_castSucc_lt j₂' _ (Fin.lt_def.2 (by dsimp; exact ht2)),
                Fin.succAbove_of_le_castSucc j₁ _ (Fin.le_def.2 (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁' _ (Fin.le_def.2 (by dsimp [j₁']; omega)),
                Fin.succAbove_of_castSucc_lt j₂ _ (Fin.lt_def.2 (by dsimp [j₂'] at ht2; dsimp; omega))]
              simp [Fin.val_succ, Fin.val_castSucc]
            · rw [Fin.succAbove_of_le_castSucc j₂' _ (Fin.le_def.2 (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁ _ (Fin.le_def.2 (by dsimp [j₂'] at ht2; dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁' _ (Fin.le_def.2 (by dsimp [j₁']; omega)),
                Fin.succAbove_of_le_castSucc j₂ _ (Fin.le_def.2 (by dsimp [j₂'] at ht2; dsimp; omega))]
        have hg1_eq : g₁ = h ≫ triAdjoinHom (SimplexCategory.δ j₂') := by
          have h1' : (⟨j₂'.1 + 2, by omega⟩ : Fin (d'' + 4)) = ⟨j₂.1 + 1, by omega⟩ := by
            apply Fin.ext; dsimp [j₂']; omega
          rw [triAdjoinHom_delta, h1']
          exact (factorThroughDelta_comp_delta g₁ ⟨j₂.1 + 1, by omega⟩ hg1_miss).symm
        have hg2_eq : g₂ = h ≫ triAdjoinHom (SimplexCategory.δ j₁') := by
          apply delta_cancel_right ⟨j₂.1 + 2, by omega⟩
          rw [factorThroughDelta_comp_delta, Category.assoc, ← triAdjoinHom_delta,
            ← triAdjoinHom_comp, ← hsimp, triAdjoinHom_comp, ← Category.assoc, ← hg1_eq,
            triAdjoinHom_delta, factorThroughDelta_comp_delta]
        change E.map g₁.op (uFace j₁).1 = E.map g₂.op (uFace j₂).1
        rw [hg1_eq, hg2_eq, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply]
        congr 1
        have hnat1 := NatTrans.naturality_apply u (SimplexCategory.δ j₂').op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₁), delta_mem_boundary j₁⟩
        have hnat2 := NatTrans.naturality_apply u (SimplexCategory.δ j₁').op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₂), delta_mem_boundary j₂⟩
        have hbd_eq : (∂Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₂').op
            ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₁), delta_mem_boundary j₁⟩ =
            (∂Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₁').op
            ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₂), delta_mem_boundary j₂⟩ := by
          apply Subtype.ext
          change (Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₂').op _ =
            (Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₁').op _
          rw [stdSimplex_map_objEquiv_symm, stdSimplex_map_objEquiv_symm, hsimp]
        have hu_eq : (triMapSpace E c b).map (SimplexCategory.δ j₂').op (uFace j₁) =
            (triMapSpace E c b).map (SimplexCategory.δ j₁').op (uFace j₂) := by
          rw [← hnat1, ← hnat2, hbd_eq]
        exact congrArg Subtype.val hu_eq
    have hface_zero_compat : ∀ (j : Fin (d' + 2)) {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
        (h0 : ∀ t, f.toOrderHom t ≠ 0)
        (hj : ∀ t, f.toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩),
        E.map (factorThroughDelta f 0 h0).op (SSet.yonedaEquiv v).1 =
          E.map (factorThroughDelta f ⟨j.1 + 2, by omega⟩ hj).op (uFace j).1 := by
      intro j w f h0 hj
      let g₀ := factorThroughDelta f 0 h0
      let gⱼ := factorThroughDelta f ⟨j.1 + 2, by omega⟩ hj
      have hgj_miss0 : ∀ t, gⱼ.toOrderHom t ≠ 0 := by
        intro t heq
        have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ ψ.toOrderHom t)
          (factorThroughDelta_comp_delta f ⟨j.1 + 2, by omega⟩ hj)
        apply h0 t
        rw [← hc]
        change (⟨j.1 + 2, _⟩ : Fin (d' + 4)).succAbove (gⱼ.toOrderHom t) = 0
        rw [heq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
      let h := factorThroughDelta gⱼ 0 hgj_miss0
      have hgj_eq : gⱼ = h ≫ SimplexCategory.δ 0 :=
        (factorThroughDelta_comp_delta gⱼ 0 hgj_miss0).symm
      have hg0_eq : g₀ = h ≫ CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j) := by
        apply delta_cancel_right 0
        rw [factorThroughDelta_comp_delta, Category.assoc, initialAdjoinHom_delta]
        have hsimp0 : SimplexCategory.δ (⟨j.1 + 1, by omega⟩ : Fin (d' + 3)) ≫ SimplexCategory.δ (0 : Fin (d' + 4)) =
            SimplexCategory.δ (0 : Fin (d' + 3)) ≫ SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)) := by
          apply simplexHom_ext; intro t
          change ((⟨j.1 + 1, _⟩ : Fin (d' + 3)).succAbove t).1 + 1 =
            ((⟨j.1 + 2, _⟩ : Fin (d' + 4)).succAbove t.succ).1
          by_cases ht : t.1 < j.1 + 1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; exact ht)),
              Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; omega)),
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; omega))]
            change t.1 + 1 + 1 = t.1 + 1 + 1; rfl
        rw [hsimp0, ← Category.assoc, ← hgj_eq, factorThroughDelta_comp_delta]
      change E.map g₀.op (SSet.yonedaEquiv v).1 = E.map gⱼ.op (uFace j).1
      rw [hg0_eq, hgj_eq, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply]
      congr 1
      have hsq := ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋d'⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      have hsq_val := congrArg Subtype.val hsq
      have hv_eq : (v.app (op ⦋d'⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1 =
          E.map (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j)).op
            (SSet.yonedaEquiv v).1 := by
        have hy : v.app (op ⦋d'⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)) =
            (concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c) b).map
              (SimplexCategory.δ j).op (SSet.yonedaEquiv v) := by
          have hc := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ j) v
          exact hc
        exact congrArg Subtype.val hy
      exact hv_eq.symm.trans hsq_val.symm
    let appFn : ∀ {w : SimplexCategory} (σ : (Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).obj (op w)), E.obj (op w) :=
      fun {w} σ ↦
        let f : w ⟶ ⦋d' + 3⦌ := SSet.stdSimplex.objEquiv σ.1
        if h0 : ∀ t, f.toOrderHom t ≠ 0 then
          E.map (factorThroughDelta f 0 h0).op (SSet.yonedaEquiv v).1
        else
          have hj : ∃ j : Fin (d' + 2), ∀ t, f.toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ := by
            obtain ⟨i, hi1, him⟩ := horn_mem_exists_miss σ.2
            have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ him)
            have hge2 : 2 ≤ i.1 := by
              have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              omega
            refine ⟨⟨i.1 - 2, by have := i.2; omega⟩, fun t ht ↦ him t (Fin.ext (by
              have := congrArg Fin.val ht; change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = i.1 - 2 + 2 at this; omega))⟩
          E.map (factorThroughDelta f ⟨(Classical.choose hj).1 + 2, by omega⟩ (Classical.choose_spec hj)).op
            (uFace (Classical.choose hj)).1
    have happ_j : ∀ {w : SimplexCategory} (σ : (Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).obj (op w))
        (j : Fin (d' + 2)) (hj : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩),
        appFn σ = E.map (factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) ⟨j.1 + 2, by omega⟩ hj).op (uFace j).1 := by
      intro w σ j hj
      dsimp only [appFn]
      split_ifs with h0
      · exact hface_zero_compat j (SSet.stdSimplex.objEquiv σ.1) h0 hj
      ·
        exact hface_compat _ j (SSet.stdSimplex.objEquiv σ.1) _ hj
    exact
      { app := fun U ↦ TypeCat.ofHom fun σ ↦ appFn σ
        naturality := fun {U V} φ ↦ by
          rcases U with ⟨u⟩; rcases V with ⟨v'⟩; rcases φ with ⟨φ⟩
          apply ConcreteCategory.hom_ext; intro σ
          by_cases h0 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 0
          · have h0' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ 0 :=
              fun t ↦ h0 (φ.toOrderHom t)
            change appFn ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            dsimp only [appFn]
            rw [dite_eq_left h0', dite_eq_left h0, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl
          · obtain ⟨i, hi1, him⟩ := horn_mem_exists_miss σ.2
            have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ him)
            have hge2 : 2 ≤ i.1 := by
              have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              omega
            let j : Fin (d' + 2) := ⟨i.1 - 2, by have := i.2; omega⟩
            have hj : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ :=
              fun t ht ↦ him t (Fin.ext (by have := congrArg Fin.val ht; dsimp [j] at this; omega))
            have hj' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠
                ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ := fun t ↦ hj (φ.toOrderHom t)
            change appFn ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            rw [happ_j _ j hj', happ_j _ j hj, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl }

private lemma triMapSpacePi1_mem_monoRLP {E : SSet.{u}} [SSet.Quasicategory E]
    (c : E _⦋1⦌) (b : E _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (triMapSpacePi1 E c b) := by
  classical
  apply markedRestricted_mem_monomorphisms_rlp
  intro d
  constructor
  intro u v sq
  let hMap : (Λ[d + 2, (1 : Fin (d + 3))] : SSet.{u}) ⟶ E := triHornMap1 c b d u v sq.w
  have h1_val : (1 : Fin (d + 3)).1 = 1 := Nat.mod_eq_of_lt (show 1 < d + 3 by omega)
  have h0_lt : (0 : Fin (d + 3)) < (1 : Fin (d + 3)) := Fin.lt_def.2 (by
    change 0 < (1 : Fin (d + 3)).1
    rw [h1_val]; omega)
  have h1_lt : (1 : Fin (d + 3)) < Fin.last (d + 2) := Fin.lt_def.2 (by
    change (1 : Fin (d + 3)).1 < d + 2
    rw [h1_val]; omega)
  obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling h0_lt h1_lt hMap
  let τ : E _⦋d + 2⦌ := SSet.yonedaEquiv l
  have hface0 : E.map (SimplexCategory.δ (0 : Fin (d + 3))).op τ = (SSet.yonedaEquiv v).1 := by
    have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin (d + 3))) ∈
        (Λ[d + 2, (1 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).obj (op ⦋d + 1⦌) := by
      apply (SSet.mem_horn_iff_notMem_range _ 1).2
      refine ⟨0, Fin.ne_of_lt h0_lt, fun ⟨t, ht⟩ ↦ Fin.succAbove_ne 0 t ?_⟩
      change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ 0))).toOrderHom t = 0 at ht
      rwa [Equiv.apply_symm_apply] at ht
    have hl0 := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋d + 1⦌))
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin (d + 3))), hmem⟩
    have hl0_lhs : l.app (op ⦋d + 1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin (d + 3)))) =
        E.map (SimplexCategory.δ (0 : Fin (d + 3))).op τ :=
      yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (0 : Fin (d + 3))) l
    rw [← hl0_lhs]
    change ((Λ[d + 2, (1 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ l).app (op ⦋d + 1⦌)
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin (d + 3))), hmem⟩ = _
    rw [← hl0]
    have hmiss0 : ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.δ (0 : Fin (d + 3))))).toOrderHom t ≠ 0 := fun t ht ↦ by
      rw [Equiv.apply_symm_apply] at ht; exact Fin.succAbove_ne 0 t ht
    have hfac_id : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.δ (0 : Fin (d + 3))))) 0 hmiss0 = 𝟙 ⦋d + 1⦌ := by
      apply delta_cancel_right 0
      rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply, Category.id_comp]
    cases d with
    | zero =>
      dsimp only [hMap, triHornMap1]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · rw [hfac_id, op_id, sset_map_id_apply]
      · exact absurd hmiss0 h1
    | succ d' =>
      dsimp only [hMap, triHornMap1]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · rw [hfac_id, op_id, sset_map_id_apply]
      · exact absurd hmiss0 h1
  have hedge : E.map (edge01Hom d).op τ = c := by
    cases d with
    | zero =>
      have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)) ∈
          (Λ[2, (1 : Fin 3)] : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) := by
        apply (SSet.mem_horn_iff_notMem_range _ 1).2
        refine ⟨2, by decide, fun ⟨t, ht⟩ ↦ Fin.succAbove_ne 2 t ?_⟩
        change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ 2))).toOrderHom t = 2 at ht
        rwa [Equiv.apply_symm_apply] at ht
      have hl2 := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), hmem⟩
      have he01 : edge01Hom 0 = SimplexCategory.δ (2 : Fin 3) := by
        apply simplexHom_ext; intro t; fin_cases t <;> rfl
      rw [he01, ← yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (2 : Fin 3)) l]
      change ((Λ[2, (1 : Fin 3)] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι ≫ l).app (op ⦋1⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), hmem⟩ = c
      rw [← hl2]
      have hnot0 : ¬ ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (2 : Fin 3)))).toOrderHom t ≠ 0 := by
        push Not; refine ⟨0, ?_⟩; rw [Equiv.apply_symm_apply]; rfl
      dsimp only [hMap, triHornMap1]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · exact absurd h1 hnot0
      have hfac_id : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (2 : Fin 3)))) 2 (fun t ht ↦ by
            rw [Equiv.apply_symm_apply] at ht; exact Fin.succAbove_ne 2 t ht) = 𝟙 ⦋1⦌ := by
        apply delta_cancel_right 2
        rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply, Category.id_comp]
      rw [hfac_id, op_id, sset_map_id_apply]
    | succ d' =>
      have hmem : SSet.stdSimplex.objEquiv.symm (edge01Hom (d' + 1)) ∈
          (Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).obj (op ⦋1⦌) := by
        apply (SSet.mem_horn_iff_notMem_range _ 1).2
        refine ⟨⟨2, by omega⟩, fun h21 ↦ by
          have hval := congrArg Fin.val h21
          have h1v : (1 : Fin (d' + 4)).1 = 1 := Nat.mod_eq_of_lt (show 1 < d' + 4 by omega)
          dsimp only at hval; rw [h1v] at hval; omega,
          fun ⟨t, ht⟩ ↦ ?_⟩
        change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (edge01Hom (d' + 1)))).toOrderHom t = _ at ht
        rw [Equiv.apply_symm_apply] at ht
        have hval := congrArg Fin.val ht
        have hlt := t.2; change t.1 < 2 at hlt; change t.1 = 2 at hval; omega
      have hle := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom (d' + 1)), hmem⟩
      rw [← yonedaEquiv_stdSimplex_map_comp (edge01Hom (d' + 1)) l]
      change ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).ι ≫ l).app (op ⦋1⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom (d' + 1)), hmem⟩ = c
      rw [← hle]
      have hnot0 : ¬ ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (edge01Hom (d' + 1)))).toOrderHom t ≠ 0 := by
        push Not; refine ⟨0, ?_⟩; rw [Equiv.apply_symm_apply]; rfl
      dsimp only [hMap, triHornMap1]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · exact absurd h1 hnot0
      have hfac_e01 : ∀ (j : Fin (d' + 2)) (hj : ∀ t, (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (edge01Hom (d' + 1)))).toOrderHom t ≠ ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 4; omega⟩),
          factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (edge01Hom (d' + 1)))) ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 4; omega⟩ hj = edge01Hom d' := by
        intro j hj
        apply delta_cancel_right ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 4; omega⟩
        rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply]
        apply simplexHom_ext; intro t
        rw [simplexApply_comp, edge01Hom, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
        change (t.1 : ℕ) = ((⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 4; omega⟩ : Fin (d' + 4)).succAbove
          ⟨t.1, by have := t.2; omega⟩).1
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by have := t.2; dsimp; omega))]; rfl
      rw [hfac_e01]
      exact (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ _), delta_mem_boundary _⟩).2.1
  have htail : E.map (tailFaceHom d).op τ = E.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b := by
    have htf : tailFaceHom d = SimplexCategory.δ (0 : Fin (d + 2)) ≫ SimplexCategory.δ (0 : Fin (d + 3)) := by
      apply simplexHom_ext; intro t; rfl
    rw [htf, op_comp, ← sset_map_comp_apply, hface0]
    exact (SSet.yonedaEquiv v).2.2
  let τ_tri : (triMapSpace E c b) _⦋d⦌ := ⟨τ, hedge, htail⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm τ_tri
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext U; rcases U with ⟨w⟩; apply ConcreteCategory.hom_ext; intro σ
    apply Subtype.ext
    cases d with
    | zero =>
      have hne := σ.2; rw [SSet.mem_boundary_iff_notMem_range] at hne
      obtain ⟨i, hi⟩ := hne
      exact absurd (Set.mem_range.2 ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.eq_zero _ |>.trans (Fin.eq_zero i).symm⟩) hi
    | succ d' =>
      have hbd := σ.2; rw [SSet.mem_boundary_iff_notMem_range] at hbd
      obtain ⟨j, hj⟩ := hbd
      have hj' : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ j := fun t ht ↦ hj ⟨t, ht⟩
      let g : w ⟶ ⦋d'⦌ := factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) j hj'
      have hσ_eq : σ = (∂Δ[d' + 1] : SSet.{u}).map g.op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩ := by
        apply Subtype.ext
        change σ.1 = (Δ[d' + 1] : SSet.{u}).map g.op (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))
        rw [stdSimplex_map_objEquiv_symm, factorThroughDelta_comp_delta, Equiv.symm_apply_apply]
      rw [hσ_eq]
      have hnat_u := NatTrans.naturality_apply u g.op
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      have hnat_l := NatTrans.naturality_apply ((∂Δ[d' + 1] : SSet.Subcomplex (Δ[d' + 1] : SSet.{u})).ι ≫
        SSet.yonedaEquiv.symm τ_tri) g.op
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      rw [hnat_u, hnat_l]
      change E.map (triAdjoinHom g).op (((SSet.yonedaEquiv.symm τ_tri).app (op ⦋d'⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1) =
        E.map (triAdjoinHom g).op
          ((u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩).1)
      congr 1
      have hy_l : ((SSet.yonedaEquiv.symm τ_tri).app (op ⦋d'⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1 =
          E.map (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))).op τ := by
        have hc := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ j) (SSet.yonedaEquiv.symm τ_tri)
        rw [Equiv.apply_symm_apply] at hc
        exact (congrArg Subtype.val hc).trans (by
          change E.map (triAdjoinHom (SimplexCategory.δ j)).op τ = _
          rw [triAdjoinHom_delta])
      rw [hy_l]
      have hmemj : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))) ∈
          (Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).obj (op ⦋d' + 2⦌) := by
        apply (SSet.mem_horn_iff_notMem_range _ 1).2
        refine ⟨⟨j.1 + 2, by omega⟩, fun h1 ↦ by
          have hval := congrArg Fin.val h1
          have h1v : (1 : Fin (d' + 4)).1 = 1 := Nat.mod_eq_of_lt (show 1 < d' + 4 by omega)
          dsimp only at hval; rw [h1v] at hval; omega,
          fun ⟨t, ht⟩ ↦ Fin.succAbove_ne (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)) t ?_⟩
        change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom t = _ at ht
        rwa [Equiv.apply_symm_apply] at ht
      have hlj := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋d' + 2⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))), hmemj⟩
      rw [← yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))) l]
      change ((Λ[d' + 3, (1 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).ι ≫ l).app (op ⦋d' + 2⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))), hmemj⟩ = _
      rw [← hlj]
      have hmissj : ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom t ≠
          (⟨j.1 + 2, by have := j.2; omega⟩ : Fin (d' + 4)) :=
        fun t ht ↦ by rw [Equiv.apply_symm_apply] at ht; exact Fin.succAbove_ne _ t ht
      have hfac_id : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))) ⟨j.1 + 2, by omega⟩ hmissj = 𝟙 ⦋d' + 2⦌ := by
        apply delta_cancel_right ⟨j.1 + 2, by omega⟩
        rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply, Category.id_comp]
      -- Use `hMap` value on `δ (j + 2)` via `triHornMap1`!
      have hnot0 : ¬ ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom t ≠ 0 := by
        push Not; refine ⟨0, ?_⟩
        rw [Equiv.apply_symm_apply]
        change (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)).succAbove 0 = 0
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
      -- Uniqueness of missing index for `δ (j + 2)`: the ONLY missing index is `j + 2`!
      have hchoose_eq : ∀ (k : Fin (d' + 2)),
          (∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom t ≠
            (⟨k.1 + 2, by have := k.2; omega⟩ : Fin (d' + 4))) →
          k = j := by
        intro k hk
        by_contra hne
        have hne' : (⟨k.1 + 2, by omega⟩ : Fin (d' + 4)) ≠ ⟨j.1 + 2, by omega⟩ :=
          fun heq ↦ hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne'
        exact hk t (by rw [Equiv.apply_symm_apply]; exact ht)
      change (if h0 : _ then _ else E.map (factorThroughDelta _ _ _).op _) = _
      split_ifs with h1
      · exact absurd h1 hnot0
      have hkj : ∀ (p : ∃ k : Fin (d' + 2), ∀ t, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom t ≠
          (⟨k.1 + 2, by have := k.2; omega⟩ : Fin (d' + 4))),
          E.map (factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))) ⟨(Classical.choose p).1 + 2, by omega⟩
            (Classical.choose_spec p)).op
            (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (Classical.choose p)), delta_mem_boundary _⟩).1 =
          (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩).1 := by
        intro p
        have hk : Classical.choose p = j := hchoose_eq _ (Classical.choose_spec p)
        have hfac_eq : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)))))
            ⟨(Classical.choose p).1 + 2, by omega⟩ (Classical.choose_spec p) = 𝟙 ⦋d' + 2⦌ := by
          apply delta_cancel_right ⟨(Classical.choose p).1 + 2, by omega⟩
          rw [factorThroughDelta_comp_delta, Category.id_comp]
          exact (Equiv.apply_symm_apply _ _).trans
            (congrArg SimplexCategory.δ (Fin.ext (congrArg (· + 2) (congrArg Fin.val hk).symm)))
        rw [hfac_eq, op_id, sset_map_id_apply, hk]
      exact hkj _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hface0

private def triMapSpacePi0 (E : SSet.{u}) (c : E _⦋1⦌) (b : E _⦋0⦌) :
    triMapSpace E c b ⟶ concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c) b where
  app U := TypeCat.ofHom fun τ ↦
    ⟨E.map (SimplexCategory.δ (1 : Fin (U.unop.len + 3))).op τ.1, by
      constructor
      · rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0 ≫
            SimplexCategory.δ (1 : Fin (U.unop.len + 3)) =
            SimplexCategory.δ (1 : Fin 2) ≫ edge01Hom U.unop.len := by
          apply simplexHom_ext; intro t
          have ht : t = 0 := Fin.eq_zero t
          subst ht; rfl
        rw [h1, op_comp, ← sset_map_comp_apply, τ.2.1]
      · rw [sset_map_comp_apply, ← op_comp]
        have h2 : SimplexCategory.δ (0 : Fin (U.unop.len + 2)) ≫
            SimplexCategory.δ (1 : Fin (U.unop.len + 3)) = tailFaceHom U.unop.len := by
          apply simplexHom_ext; intro t; rfl
        rw [h2, τ.2.2]⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
    change E.map (SimplexCategory.δ (1 : Fin (V.unop.len + 3))).op (E.map (triAdjoinHom φ.unop).op τ.1) =
      E.map (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op
        (E.map (SimplexCategory.δ (1 : Fin (U.unop.len + 3))).op τ.1)
    rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
    congr 2; apply congrArg E.map; apply congrArg Opposite.op; apply simplexHom_ext; intro t
    rw [simplexApply_comp, simplexApply_comp, triAdjoinHom, simplexApply_simplexHom]
    cases t using Fin.cases with
    | zero => rfl
    | succ j =>
      have hnot : ¬ j.1 + 1 + 1 < 2 := by omega
      change (if h : j.1 + 1 + 1 < 2 then (⟨j.1 + 1 + 1, by omega⟩ : Fin (U.unop.len + 3)) else
        ⟨(φ.unop.toOrderHom ⟨j.1 + 1 + 1 - 2, by omega⟩).1 + 2, by
          have := (φ.unop.toOrderHom ⟨j.1 + 1 + 1 - 2, by omega⟩).2
          change _ < U.unop.len + 1 at this; omega⟩).1 = _
      simp only [hnot, ↓reduceDIte]
      have heq : (⟨j.1 + 1 + 1 - 2, by omega⟩ : Fin (V.unop.len + 1)) = j := by apply Fin.ext; dsimp; omega
      rw [heq]; rfl

private noncomputable def triHornMap0 {E : SSet.{u}} (c : E _⦋1⦌) (b : E _⦋0⦌) :
    (d : ℕ) →
    (u : (∂Δ[d] : SSet.{u}) ⟶ triMapSpace E c b) →
    (v : (Δ[d] : SSet.{u}) ⟶ concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c) b) →
    (u ≫ triMapSpacePi0 E c b = (∂Δ[d] : SSet.Subcomplex (Δ[d] : SSet.{u})).ι ≫ v) →
    ((Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ E)
  | 0, _u, v, _sq => by
    classical
    let appFn : ∀ {w : SimplexCategory} (σ : (Λ[2, (0 : Fin 3)] : SSet.{u}).obj (op w)), E.obj (op w) :=
      fun {w} σ ↦
        let f : w ⟶ ⦋2⦌ := SSet.stdSimplex.objEquiv σ.1
        if h1 : ∀ t, f.toOrderHom t ≠ 1 then
          E.map (factorThroughDelta f 1 h1).op (SSet.yonedaEquiv v).1
        else
          have h2 : ∀ t, f.toOrderHom t ≠ 2 := by
            obtain ⟨i, hi0, him⟩ := horn_mem_exists_miss σ.2
            have hi1 : i ≠ 1 := fun h ↦ h1 (h ▸ him)
            have hi2 : i = 2 := by
              apply Fin.ext; have hlt := i.2
              have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hn1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              change i.1 = 2; omega
            exact hi2 ▸ him
          E.map (factorThroughDelta f 2 h2).op c
    have happ_h2 : ∀ {w : SimplexCategory} (σ : (Λ[2, (0 : Fin 3)] : SSet.{u}).obj (op w))
        (h2 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 2),
        appFn σ = E.map (factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 2 h2).op c := by
      intro w σ h2
      dsimp only [appFn]
      split_ifs with h1
      · have hf0 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t = 0 := fun t ↦ by
          have hlt := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2; change _ < 3 at hlt
          have hn1 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 1 := fun h ↦ h1 t (Fin.ext h)
          have hn2 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 2 := fun h ↦ h2 t (Fin.ext h)
          apply Fin.ext; change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = 0; omega
        have hfac1 : factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 1 h1 =
            SimplexCategory.const w ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
          apply delta_cancel_right 1
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = _; rw [hf0 t]; rfl
        have hfac2 : factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) 2 h2 =
            SimplexCategory.const w ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply delta_cancel_right 2
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = _; rw [hf0 t]; rfl
        rw [hfac1, hfac2, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply,
          (SSet.yonedaEquiv v).2.1]
      · rfl
    exact
      { app := fun U ↦ TypeCat.ofHom fun σ ↦ appFn σ
        naturality := fun {U V} φ ↦ by
          rcases U with ⟨u⟩; rcases V with ⟨v'⟩; rcases φ with ⟨φ⟩
          apply ConcreteCategory.hom_ext; intro σ
          by_cases h1 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 1
          · have h1' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[2, (0 : Fin 3)] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ 1 :=
              fun t ↦ h1 (φ.toOrderHom t)
            change appFn ((Λ[2, (0 : Fin 3)] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            dsimp only [appFn]
            rw [dite_eq_left h1', dite_eq_left h1, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl
          · have h2 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 2 := by
              obtain ⟨i, hi0, him⟩ := horn_mem_exists_miss σ.2
              have hi1 : i ≠ 1 := fun h ↦ h1 (h ▸ him)
              have hi2 : i = 2 := by
                apply Fin.ext; have hlt := i.2
                have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
                have hn1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                change i.1 = 2; omega
              exact hi2 ▸ him
            have h2' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[2, (0 : Fin 3)] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ 2 :=
              fun t ↦ h2 (φ.toOrderHom t)
            change appFn ((Λ[2, (0 : Fin 3)] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            rw [happ_h2 _ h2', happ_h2 _ h2, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl }
  | d' + 1, u, v, sq => by
    classical
    let uFace : ∀ j : Fin (d' + 2), (triMapSpace E c b) _⦋d'⦌ := fun j ↦
      u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
    have hface_compat : ∀ (j₁ j₂ : Fin (d' + 2)) {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
        (h1 : ∀ t, f.toOrderHom t ≠ ⟨j₁.1 + 2, by change j₁.1 + 2 < d' + 4; omega⟩)
        (h2 : ∀ t, f.toOrderHom t ≠ ⟨j₂.1 + 2, by change j₂.1 + 2 < d' + 4; omega⟩),
        E.map (factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1).op (uFace j₁).1 =
          E.map (factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2).op (uFace j₂).1 := by
      suffices hlt_case : ∀ (j₁ j₂ : Fin (d' + 2)) {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
          (h1 : ∀ t, f.toOrderHom t ≠ ⟨j₁.1 + 2, by change j₁.1 + 2 < d' + 4; omega⟩)
          (h2 : ∀ t, f.toOrderHom t ≠ ⟨j₂.1 + 2, by change j₂.1 + 2 < d' + 4; omega⟩),
          j₁ < j₂ →
          E.map (factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1).op (uFace j₁).1 =
            E.map (factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2).op (uFace j₂).1 by
        intro j₁ j₂ w f h1 h2
        rcases lt_trichotomy j₁ j₂ with h | rfl | h
        · exact hlt_case j₁ j₂ f h1 h2 h
        · rfl
        · exact (hlt_case j₂ j₁ f h2 h1 h).symm
      intro j₁ j₂ w f h1 h2 hlt
      let g₁ := factorThroughDelta f ⟨j₁.1 + 2, by omega⟩ h1
      let g₂ := factorThroughDelta f ⟨j₂.1 + 2, by omega⟩ h2
      have hg1_miss : ∀ t, g₁.toOrderHom t ≠ ⟨j₂.1 + 1, by have := j₂.2; change _ < d' + 3; omega⟩ := by
        intro t heq
        have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ ψ.toOrderHom t)
          (factorThroughDelta_comp_delta f ⟨j₁.1 + 2, by omega⟩ h1)
        apply h2 t
        rw [← hc]
        change (⟨j₁.1 + 2, _⟩ : Fin (d' + 4)).succAbove (g₁.toOrderHom t) = ⟨j₂.1 + 2, _⟩
        rw [heq, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp; have := Fin.lt_def.1 hlt; omega))]
        apply Fin.ext; change j₂.1 + 1 + 1 = j₂.1 + 2; omega
      let h := factorThroughDelta g₁ ⟨j₂.1 + 1, by omega⟩ hg1_miss
      cases d' with
      | zero =>
        have hj1 : j₁ = 0 := by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
        have hj2 : j₂ = 1 := by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
        subst hj1; subst hj2
        have hf01 : ∀ t, (f.toOrderHom t).1 < 2 := fun t ↦ by
          have hlt3 := (f.toOrderHom t).2; change _ < 4 at hlt3
          have hn2 : (f.toOrderHom t).1 ≠ 2 := fun heq ↦ h1 t (Fin.ext heq)
          have hn3 : (f.toOrderHom t).1 ≠ 3 := fun heq ↦ h2 t (Fin.ext heq)
          omega
        let k : w ⟶ ⦋1⦌ := simplexHom (fun t ↦ ⟨(f.toOrderHom t).1, hf01 t⟩)
          (fun a b hab ↦ Fin.mk_le_mk.2 (f.toOrderHom.monotone hab))
        have hg1_eq : g₁ = k ≫ edge01Hom 0 := by
          apply delta_cancel_right ⟨(0 : Fin 2).1 + 2, by omega⟩
          dsimp only [g₁]
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
          change (f.toOrderHom t).1 = ((⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4).succAbove ⟨(f.toOrderHom t).1, by have := hf01 t; omega⟩).1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; exact hf01 t))]; rfl
        have hg2_eq : g₂ = k ≫ edge01Hom 0 := by
          apply delta_cancel_right ⟨(1 : Fin 2).1 + 2, by omega⟩
          dsimp only [g₂]
          rw [factorThroughDelta_comp_delta]; apply simplexHom_ext; intro t
          rw [simplexApply_comp, simplexApply_comp, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
          change (f.toOrderHom t).1 = ((⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4).succAbove ⟨(f.toOrderHom t).1, by have := hf01 t; omega⟩).1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by have := hf01 t; dsimp; omega))]; rfl
        change E.map g₁.op (uFace 0).1 = E.map g₂.op (uFace 1).1
        rw [hg1_eq, hg2_eq, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply,
          (uFace 0).2.1, (uFace 1).2.1]
      | succ d'' =>
        let j₁' : Fin (d'' + 2) := ⟨j₁.1, by have h2lt := j₂.2; omega⟩
        let j₂' : Fin (d'' + 2) := ⟨j₂.1 - 1, by have h2lt := j₂.2; omega⟩
        have hsimp : SimplexCategory.δ j₂' ≫ SimplexCategory.δ j₁ =
            SimplexCategory.δ j₁' ≫ SimplexCategory.δ j₂ := by
          apply simplexHom_ext; intro t
          change (j₁.succAbove (j₂'.succAbove t)).1 = (j₂.succAbove (j₁'.succAbove t)).1
          by_cases ht1 : t.1 < j₁.1
          · have ht2 : t.1 < j₂'.1 := by dsimp [j₂']; omega
            rw [Fin.succAbove_of_castSucc_lt j₂' _ (Fin.lt_def.2 (by dsimp; exact ht2)),
              Fin.succAbove_of_castSucc_lt j₁ _ (Fin.lt_def.2 (by dsimp; exact ht1)),
              Fin.succAbove_of_castSucc_lt j₁' _ (Fin.lt_def.2 (by dsimp [j₁']; exact ht1)),
              Fin.succAbove_of_castSucc_lt j₂ _ (Fin.lt_def.2 (by dsimp; omega))]
          · by_cases ht2 : t.1 < j₂'.1
            · rw [Fin.succAbove_of_castSucc_lt j₂' _ (Fin.lt_def.2 (by dsimp; exact ht2)),
                Fin.succAbove_of_le_castSucc j₁ _ (Fin.le_def.2 (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁' _ (Fin.le_def.2 (by dsimp [j₁']; omega)),
                Fin.succAbove_of_castSucc_lt j₂ _ (Fin.lt_def.2 (by dsimp [j₂'] at ht2; dsimp; omega))]; rfl
            · rw [Fin.succAbove_of_le_castSucc j₂' _ (Fin.le_def.2 (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁ _ (Fin.le_def.2 (by dsimp [j₂'] at ht2; dsimp; omega)),
                Fin.succAbove_of_le_castSucc j₁' _ (Fin.le_def.2 (by dsimp [j₁']; omega)),
                Fin.succAbove_of_le_castSucc j₂ _ (Fin.le_def.2 (by dsimp [j₂'] at ht2; dsimp; omega))]
        have hg1_eq : g₁ = h ≫ triAdjoinHom (SimplexCategory.δ j₂') := by
          rw [triAdjoinHom_delta]
          have heq_idx : (⟨j₂'.1 + 2, by omega⟩ : Fin (d'' + 4)) = ⟨j₂.1 + 1, by omega⟩ := by
            apply Fin.ext; dsimp [j₂']; omega
          rw [heq_idx]; exact (factorThroughDelta_comp_delta g₁ _ hg1_miss).symm
        have hg2_eq : g₂ = h ≫ triAdjoinHom (SimplexCategory.δ j₁') := by
          apply delta_cancel_right ⟨j₂.1 + 2, by omega⟩
          rw [factorThroughDelta_comp_delta, Category.assoc, ← triAdjoinHom_delta,
            ← triAdjoinHom_comp, ← hsimp, triAdjoinHom_comp, ← Category.assoc, ← hg1_eq,
            triAdjoinHom_delta, factorThroughDelta_comp_delta]
        change E.map g₁.op (uFace j₁).1 = E.map g₂.op (uFace j₂).1
        rw [hg1_eq, hg2_eq, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply]
        congr 1
        have hnat1 := NatTrans.naturality_apply u (SimplexCategory.δ j₂').op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₁), delta_mem_boundary j₁⟩
        have hnat2 := NatTrans.naturality_apply u (SimplexCategory.δ j₁').op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₂), delta_mem_boundary j₂⟩
        have hbd_eq : (∂Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₂').op
            ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₁), delta_mem_boundary j₁⟩ =
            (∂Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₁').op
            ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j₂), delta_mem_boundary j₂⟩ := by
          apply Subtype.ext
          change (Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₂').op _ =
            (Δ[d'' + 2] : SSet.{u}).map (SimplexCategory.δ j₁').op _
          rw [stdSimplex_map_objEquiv_symm, stdSimplex_map_objEquiv_symm, hsimp]
        have hu_eq : (triMapSpace E c b).map (SimplexCategory.δ j₂').op (uFace j₁) =
            (triMapSpace E c b).map (SimplexCategory.δ j₁').op (uFace j₂) := by
          rw [← hnat1, ← hnat2, hbd_eq]
        exact congrArg Subtype.val hu_eq
    have hface_one_compat : ∀ (j : Fin (d' + 2)) {w : SimplexCategory} (f : w ⟶ ⦋d' + 3⦌)
        (h1 : ∀ t, f.toOrderHom t ≠ (1 : Fin (d' + 4)))
        (hj : ∀ t, f.toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩),
        E.map (factorThroughDelta f (1 : Fin (d' + 4)) h1).op (SSet.yonedaEquiv v).1 =
          E.map (factorThroughDelta f ⟨j.1 + 2, by omega⟩ hj).op (uFace j).1 := by
      intro j w f h1 hj
      let g₁ := factorThroughDelta f (1 : Fin (d' + 4)) h1
      let gⱼ := factorThroughDelta f ⟨j.1 + 2, by omega⟩ hj
      have hgj_miss1 : ∀ t, gⱼ.toOrderHom t ≠ (1 : Fin (d' + 3)) := by
        intro t heq
        have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ ψ.toOrderHom t)
          (factorThroughDelta_comp_delta f ⟨j.1 + 2, by omega⟩ hj)
        apply h1 t
        rw [← hc]
        change (⟨j.1 + 2, _⟩ : Fin (d' + 4)).succAbove (gⱼ.toOrderHom t) = 1
        rw [heq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by
          change (1 : Fin (d' + 3)).1 < j.1 + 2
          rw [show (1 : Fin (d' + 3)).1 = 1 from Nat.mod_eq_of_lt (show 1 < d' + 3 by omega)]
          omega))]
        apply Fin.ext
        change (1 : Fin (d' + 3)).1 = (1 : Fin (d' + 4)).1
        simp only [Fin.val_one]
      let h := factorThroughDelta gⱼ (1 : Fin (d' + 3)) hgj_miss1
      have hgj_eq : gⱼ = h ≫ SimplexCategory.δ (1 : Fin (d' + 3)) :=
        (factorThroughDelta_comp_delta gⱼ (1 : Fin (d' + 3)) hgj_miss1).symm
      have hg1_eq : g₁ = h ≫ CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j) := by
        apply delta_cancel_right (1 : Fin (d' + 4))
        rw [factorThroughDelta_comp_delta, Category.assoc, initialAdjoinHom_delta]
        have hsimp1 : SimplexCategory.δ (⟨j.1 + 1, by omega⟩ : Fin (d' + 3)) ≫ SimplexCategory.δ (1 : Fin (d' + 4)) =
            SimplexCategory.δ (1 : Fin (d' + 3)) ≫ SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)) := by
          apply simplexHom_ext; intro t
          change ((1 : Fin (d' + 4)).succAbove ((⟨j.1 + 1, _⟩ : Fin (d' + 3)).succAbove t)).1 =
            ((⟨j.1 + 2, _⟩ : Fin (d' + 4)).succAbove ((1 : Fin (d' + 3)).succAbove t)).1
          by_cases ht0 : t.1 = 0
          · rw [Fin.succAbove_of_castSucc_lt (⟨j.1 + 1, _⟩ : Fin (d' + 3)) _ (Fin.lt_def.2 (by dsimp; omega)),
              Fin.succAbove_of_castSucc_lt (1 : Fin (d' + 4)) _ (Fin.lt_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 4 by omega)]; omega)),
              Fin.succAbove_of_castSucc_lt (1 : Fin (d' + 3)) _ (Fin.lt_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 3 by omega)]; omega)),
              Fin.succAbove_of_castSucc_lt (⟨j.1 + 2, _⟩ : Fin (d' + 4)) _ (Fin.lt_def.2 (by dsimp; omega))]
          · by_cases ht : t.1 < j.1 + 1
            · rw [Fin.succAbove_of_castSucc_lt (⟨j.1 + 1, _⟩ : Fin (d' + 3)) _ (Fin.lt_def.2 (by dsimp; exact ht)),
                Fin.succAbove_of_le_castSucc (1 : Fin (d' + 4)) _ (Fin.le_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 4 by omega)]; omega)),
                Fin.succAbove_of_le_castSucc (1 : Fin (d' + 3)) _ (Fin.le_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 3 by omega)]; omega)),
                Fin.succAbove_of_castSucc_lt (⟨j.1 + 2, _⟩ : Fin (d' + 4)) _ (Fin.lt_def.2 (by dsimp; omega))]; rfl
            · rw [Fin.succAbove_of_le_castSucc (⟨j.1 + 1, _⟩ : Fin (d' + 3)) _ (Fin.le_def.2 (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc (1 : Fin (d' + 4)) _ (Fin.le_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 4 by omega)]; omega)),
                Fin.succAbove_of_le_castSucc (1 : Fin (d' + 3)) _ (Fin.le_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < d' + 3 by omega)]; omega)),
                Fin.succAbove_of_le_castSucc (⟨j.1 + 2, _⟩ : Fin (d' + 4)) _ (Fin.le_def.2 (by dsimp; omega))]
        rw [hsimp1, ← Category.assoc, ← hgj_eq, factorThroughDelta_comp_delta]
      change E.map g₁.op (SSet.yonedaEquiv v).1 = E.map gⱼ.op (uFace j).1
      rw [hg1_eq, hgj_eq, op_comp, op_comp, ← sset_map_comp_apply, ← sset_map_comp_apply]
      congr 1
      have hsq := ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋d'⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      have hsq_val := congrArg Subtype.val hsq
      have hv_eq : (v.app (op ⦋d'⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1 =
          E.map (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j)).op
            (SSet.yonedaEquiv v).1 :=
        congrArg Subtype.val (yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ j) v)
      exact hv_eq.symm.trans hsq_val.symm
    let appFn : ∀ {w : SimplexCategory} (σ : (Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).obj (op w)), E.obj (op w) :=
      fun {w} σ ↦
        let f : w ⟶ ⦋d' + 3⦌ := SSet.stdSimplex.objEquiv σ.1
        if h1 : ∀ t, f.toOrderHom t ≠ (1 : Fin (d' + 4)) then
          E.map (factorThroughDelta f (1 : Fin (d' + 4)) h1).op (SSet.yonedaEquiv v).1
        else
          have hj : ∃ j : Fin (d' + 2), ∀ t, f.toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ := by
            obtain ⟨i, hi0, him⟩ := horn_mem_exists_miss σ.2
            have hi1 : i ≠ (1 : Fin (d' + 4)) := fun h ↦ h1 (h ▸ him)
            have hge2 : 2 ≤ i.1 := by
              have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext (by
                change i.1 = (1 : Fin (d' + 4)).1
                simp only [Fin.val_one']; exact h))
              omega
            refine ⟨⟨i.1 - 2, by have := i.2; omega⟩, fun t ht ↦ him t (Fin.ext (by
              have := congrArg Fin.val ht
              change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = i.1 - 2 + 2 at this; omega))⟩
          E.map (factorThroughDelta f ⟨(Classical.choose hj).1 + 2, by omega⟩ (Classical.choose_spec hj)).op
            (uFace (Classical.choose hj)).1
    have happ_j : ∀ {w : SimplexCategory} (σ : (Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).obj (op w))
        (j : Fin (d' + 2)) (hj : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩),
        appFn σ = E.map (factorThroughDelta (SSet.stdSimplex.objEquiv σ.1) ⟨j.1 + 2, by omega⟩ hj).op (uFace j).1 := by
      intro w σ j hj
      dsimp only [appFn]
      split_ifs with h1
      · exact hface_one_compat j (SSet.stdSimplex.objEquiv σ.1) h1 hj
      · exact hface_compat _ j (SSet.stdSimplex.objEquiv σ.1) _ hj
    exact
      { app := fun U ↦ TypeCat.ofHom fun σ ↦ appFn σ
        naturality := fun {U V} φ ↦ by
          rcases U with ⟨u⟩; rcases V with ⟨v'⟩; rcases φ with ⟨φ⟩
          apply ConcreteCategory.hom_ext; intro σ
          by_cases h1 : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ (1 : Fin (d' + 4))
          · have h1' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠ (1 : Fin (d' + 4)) :=
              fun t ↦ h1 (φ.toOrderHom t)
            change appFn ((Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            dsimp only [appFn]
            rw [dite_eq_left h1', dite_eq_left h1, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl
          · obtain ⟨i, hi0, him⟩ := horn_mem_exists_miss σ.2
            have hi1 : i ≠ (1 : Fin (d' + 4)) := fun h ↦ h1 (h ▸ him)
            have hge2 : 2 ≤ i.1 := by
              have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext (by
                change i.1 = (1 : Fin (d' + 4)).1
                simp only [Fin.val_one']; exact h))
              omega
            let j : Fin (d' + 2) := ⟨i.1 - 2, by have := i.2; omega⟩
            have hj : ∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ :=
              fun t ht ↦ him t (Fin.ext (by have := congrArg Fin.val ht; dsimp [j] at this; omega))
            have hj' : ∀ t, (SSet.stdSimplex.objEquiv ((Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).map φ.op σ).1).toOrderHom t ≠
                ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩ := fun t ↦ hj (φ.toOrderHom t)
            change appFn ((Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.{u}).map φ.op σ) = E.map φ.op (appFn σ)
            rw [happ_j _ j hj', happ_j _ j hj, sset_map_comp_apply, ← op_comp, factorThroughDelta_naturality]; rfl }

set_option maxHeartbeats 800000 in
private lemma triMapSpacePi0_mem_monoRLP_arrowCodPullback {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) (s t : Fin (r + 1)) (hst : s ≤ t)
    (c : (arrowCodPullback L σ α) _⦋1⦌) (b : (arrowCodPullback L σ α) _⦋0⦌)
    (hc_base : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋1⦌) c =
      SSet.stdSimplex.objEquiv.symm (simplexHom (fun i : Fin 2 ↦ if i.1 = 0 then s else t)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)))
    (hb_base : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋0⦌) b =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋r⦌ t))
    (hc_ev0 : EdgeIsEquivalence (SSet.Edge.mk'
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c ≫
        pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (triMapSpacePi0 (arrowCodPullback L σ α) c b) := by
  classical
  have : SSet.Quasicategory L.obj := L.property
  let E : SSet.{u} := arrowCodPullback L σ α
  let p1 : E ⟶ (Δ[r] : SSet.{u}) := pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom
  let p2 : E ⟶ (qcatArrow L).obj := pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom
  apply markedRestricted_mem_monomorphisms_rlp
  intro d
  constructor
  intro u v sq
  let hMap : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ E := triHornMap0 c b d u v sq.w
  let β_base : ⦋d + 2⦌ ⟶ ⦋r⦌ :=
    simplexHom (fun i : Fin (d + 3) ↦ if i.1 = 0 then s else t)
      (fun i j hij ↦ by
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp only [hi, hj, ↓reduceIte]
        · exact le_rfl
        · exact hst
        · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
        · exact le_rfl)
  have hp1_tri : ∀ {d' : ℕ} (τ : (triMapSpace E c b) _⦋d'⦌) (a : Fin (d' + 3)),
      (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom a =
        if a.1 = 0 then s else t := by
    intro d' τ a
    by_cases ha : a.1 < 2
    · have hnat := NatTrans.naturality_apply p1 (edge01Hom d').op τ.1
      rw [τ.2.1, hc_base] at hnat
      have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom ⟨a.1, ha⟩) hnat
      rw [Equiv.apply_symm_apply] at hval
      refine (Eq.trans ?_ hval.symm)
      have ha_eq : (edge01Hom d').toOrderHom ⟨a.1, ha⟩ = a := Fin.ext rfl
      change (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom a =
        (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom ((edge01Hom d').toOrderHom ⟨a.1, ha⟩)
      rw [ha_eq]
    · have hnat := NatTrans.naturality_apply p1 (tailFaceHom d').op τ.1
      rw [τ.2.2] at hnat
      have hnat2 := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋d'⦌ ⦋0⦌ 0).op b
      rw [hb_base] at hnat2
      rw [hnat2] at hnat
      have ha' : a.1 - 2 < d' + 1 := by have := a.2; omega
      have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom ⟨a.1 - 2, ha'⟩) hnat
      have ha_ne : a.1 ≠ 0 := by omega
      simp only [ha_ne, ↓reduceIte]
      have ha_eq : (tailFaceHom d').toOrderHom ⟨a.1 - 2, ha'⟩ = a := by
        apply Fin.ext; change a.1 - 2 + 2 = a.1; omega
      have h_lhs : (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom a =
          (SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map (tailFaceHom d').op
            (p1.app (op ⦋d' + 2⦌) τ.1))).toOrderHom ⟨a.1 - 2, ha'⟩ := by
        change (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom a =
          (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) τ.1)).toOrderHom ((tailFaceHom d').toOrderHom ⟨a.1 - 2, ha'⟩)
        rw [ha_eq]
      rw [h_lhs, ← hval]; rfl
  have hp1_left : ∀ (τ : (concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c) b) _⦋d⦌)
      (a : Fin (d + 2)),
      (SSet.stdSimplex.objEquiv (p1.app (op ⦋d + 1⦌) τ.1)).toOrderHom a =
        if a.1 = 0 then s else t := by
    intro τ a
    by_cases ha : a.1 = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0
      have hnat := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op τ.1
      rw [τ.2.1] at hnat
      have hnatc := NatTrans.naturality_apply p1 (SimplexCategory.δ (1 : Fin 2)).op c
      rw [hc_base] at hnatc
      rw [hnatc] at hnat
      have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (0 : Fin 1)) hnat
      exact hval.symm
    · have hnat := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin (d + 2))).op τ.1
      rw [τ.2.2] at hnat
      have hnatb := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b
      rw [hb_base] at hnatb
      rw [hnatb] at hnat
      have ha' : a.1 - 1 < d + 1 := by have := a.2; omega
      have hval := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom ⟨a.1 - 1, ha'⟩) hnat
      simp only [ha, ↓reduceIte]
      have ha_eq : (SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom ⟨a.1 - 1, ha'⟩ = a := by
        apply Fin.ext; change a.1 - 1 + 1 = a.1; omega
      have h_lhs : (SSet.stdSimplex.objEquiv (p1.app (op ⦋d + 1⦌) τ.1)).toOrderHom a =
          (SSet.stdSimplex.objEquiv ((Δ[r] : SSet.{u}).map (SimplexCategory.δ (0 : Fin (d + 2))).op
            (p1.app (op ⦋d + 1⦌) τ.1))).toOrderHom ⟨a.1 - 1, ha'⟩ := by
        change _ = (SSet.stdSimplex.objEquiv (p1.app (op ⦋d + 1⦌) τ.1)).toOrderHom
          ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom ⟨a.1 - 1, ha'⟩)
        rw [ha_eq]
      rw [h_lhs, ← hval]; rfl
  have hsucc0_iff : ∀ {n : ℕ} (j : Fin (n + 2)) (hj : 0 < j.1) (x : Fin (n + 1)),
      (j.succAbove x).1 = 0 ↔ x.1 = 0 := by
    intro n j hj x
    by_cases hx : x.1 = 0
    · rw [Fin.succAbove_of_castSucc_lt j x (Fin.lt_def.2 (by dsimp; omega))]; simp [hx]
    · by_cases hlt : x.1 < j.1
      · rw [Fin.succAbove_of_castSucc_lt j x (Fin.lt_def.2 (by dsimp; exact hlt))]; simp [hx]
      · rw [Fin.succAbove_of_le_castSucc j x (Fin.le_def.2 (by dsimp; omega))]; simp [hx]
  have hbase : hMap ≫ p1 = (Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫
      SSet.stdSimplex.map β_base := by
    apply NatTrans.ext; funext U; rcases U with ⟨w⟩; apply ConcreteCategory.hom_ext; intro σh
    apply SSet.stdSimplex.ext; intro a
    change (SSet.stdSimplex.objEquiv (p1.app (op w) (hMap.app (op w) σh))).toOrderHom a =
      if ((SSet.stdSimplex.objEquiv σh.1).toOrderHom a).1 = 0 then s else t
    cases d with
    | zero =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      by_cases h1 : ∀ t, (SSet.stdSimplex.objEquiv σh.1).toOrderHom t ≠ (1 : Fin 3)
      · rw [dite_eq_left h1, NatTrans.naturality_apply p1 (factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).op]
        change (SSet.stdSimplex.objEquiv (p1.app (op ⦋1⦌) (SSet.yonedaEquiv v).1)).toOrderHom
          ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).toOrderHom a) = _
        rw [hp1_left (SSet.yonedaEquiv v)]
        have hc := congrArg (fun ψ : w ⟶ ⦋2⦌ ↦ (ψ.toOrderHom a).1)
          (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv σh.1) 1 h1)
        have hiff := hsucc0_iff (1 : Fin 3) (by decide)
          ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).toOrderHom a)
        rw [← hc]; simp only [← hiff]; rfl
      · have h2 : ∀ t, (SSet.stdSimplex.objEquiv σh.1).toOrderHom t ≠ (2 : Fin 3) := by
          obtain ⟨i, hi0, him⟩ := horn_mem_exists_miss σh.2
          have hi1 : i ≠ 1 := fun h ↦ h1 (h ▸ him)
          have hi2 : i = 2 := by
            apply Fin.ext; have hlt := i.2
            have hn0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hn1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            change i.1 = 2; omega
          exact hi2 ▸ him
        rw [dite_eq_right h1, NatTrans.naturality_apply p1 (factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 2 h2).op, hc_base]
        change (if ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 2 h2).toOrderHom a).1 = 0 then s else t) = _
        have hc := congrArg (fun ψ : w ⟶ ⦋2⦌ ↦ (ψ.toOrderHom a).1)
          (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv σh.1) 2 h2)
        have hiff := hsucc0_iff (2 : Fin 3) (by decide)
          ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 2 h2).toOrderHom a)
        rw [← hc]; simp only [← hiff]; rfl
    | succ d' =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      by_cases h1 : ∀ t, (SSet.stdSimplex.objEquiv σh.1).toOrderHom t ≠ (1 : Fin (d' + 4))
      · rw [dite_eq_left h1, NatTrans.naturality_apply p1 (factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).op]
        change (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) (SSet.yonedaEquiv v).1)).toOrderHom
          ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).toOrderHom a) = _
        rw [hp1_left (SSet.yonedaEquiv v)]
        have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ (ψ.toOrderHom a).1)
          (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv σh.1) 1 h1)
        have hiff := hsucc0_iff (1 : Fin (d' + 4)) (by rw [Fin.val_one]; omega)
          ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) 1 h1).toOrderHom a)
        rw [← hc]; simp only [← hiff]; rfl
      · rw [dite_eq_right h1]
        have h_any : ∀ (hj_ex : ∃ j : Fin (d' + 2), ∀ t, (SSet.stdSimplex.objEquiv σh.1).toOrderHom t ≠
              ⟨j.1 + 2, by change j.1 + 2 < d' + 4; omega⟩)
            (hbd : (Classical.choose hj_ex).1 + 2 < d' + 4),
            (SSet.stdSimplex.objEquiv (p1.app (op w) (E.map (factorThroughDelta (SSet.stdSimplex.objEquiv σh.1)
              ⟨(Classical.choose hj_ex).1 + 2, hbd⟩ (Classical.choose_spec hj_ex)).op
              (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (Classical.choose hj_ex)),
                delta_mem_boundary (Classical.choose hj_ex)⟩).1))).toOrderHom a =
            (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map β_base).app (op w) σh.1)).toOrderHom a := by
          intro hj_ex hbd
          let j := Classical.choose hj_ex
          have hj := Classical.choose_spec hj_ex
          rw [NatTrans.naturality_apply p1 (factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) ⟨j.1 + 2, hbd⟩ hj).op]
          change (SSet.stdSimplex.objEquiv (p1.app (op ⦋d' + 2⦌) _)).toOrderHom _ = _
          rw [hp1_tri]
          have hc := congrArg (fun ψ : w ⟶ ⦋d' + 3⦌ ↦ (ψ.toOrderHom a).1)
            (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv σh.1) ⟨j.1 + 2, hbd⟩ hj)
          have hiff := hsucc0_iff ⟨j.1 + 2, hbd⟩ (by dsimp; omega)
            ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) ⟨j.1 + 2, hbd⟩ hj).toOrderHom a)
          change (if ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) ⟨j.1 + 2, hbd⟩ hj).toOrderHom a).1 = 0 then
            s else t) = _
          simp only [← hiff]
          change (if ((factorThroughDelta (SSet.stdSimplex.objEquiv σh.1) ⟨j.1 + 2, hbd⟩ hj ≫
            SimplexCategory.δ ⟨j.1 + 2, hbd⟩).toOrderHom a).1 = 0 then s else t) = _
          rw [hc]; rfl
        exact h_any _ _
  -- Glue `MonoidalClosed.uncurry (hMap ≫ p2)` on `Λ[d + 2, 0] ⊗ Δ[1]` with `β_base ≫ α ≫ σ` on `Δ[d + 2] ⊗ {1}`.
  let gU : (Δ[1] : SSet.{u}) ⊗ (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ L.obj :=
    MonoidalClosed.uncurry (hMap ≫ p2)
  have hoverlap : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[d + 2] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U)
      (hx : x ∈ (SSet.horn.{u} (d + 2) 0).obj U)
      (hε : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom a = 1),
      gU.app U (ε, ⟨x, hx⟩) =
        (SSet.stdSimplex.map β_base ≫ SSet.stdSimplex.map α ≫ σ).app U x := by
    intro U x ε hx hε
    have hε_eq : ε = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a; exact hε a
    rw [hε_eq]
    have h1_gen : ∀ (f : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ (qcatArrow L).obj),
        (MonoidalClosed.uncurry f).app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, ⟨x, hx⟩) =
          (f ≫ (qcatArrowCod L).hom).app U ⟨x, hx⟩ := fun f ↦ by
      rw [qcatArrowCod_eq_internalHomEdgeEval₁]
      exact congrArg (fun ψ ↦ ψ.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, ⟨x, hx⟩))
        (MonoidalClosed.uncurry_eq f)
    rw [h1_gen (hMap ≫ p2), Category.assoc]
    have hpb : p2 ≫ (qcatArrowCod L).hom = p1 ≫ (SSet.stdSimplex.map α ≫ σ) :=
      pullback.condition.symm
    have hcond : hMap ≫ p2 ≫ (qcatArrowCod L).hom =
        (Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫
          SSet.stdSimplex.map β_base ≫ SSet.stdSimplex.map α ≫ σ := by
      rw [hpb, ← Category.assoc, hbase, Category.assoc]
    rw [hcond]; rfl
  have mkUPrism : ∀ (g : (Δ[1] : SSet.{u}) ⊗ (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ L.obj)
      (f : (Δ[d + 2] : SSet.{u}) ⟶ L.obj)
      (hov : ∀ {U} (x : (Δ[d + 2] : SSet.{u}).obj U) (ε : (Δ[1] : SSet.{u}).obj U)
        (hx : x ∈ (SSet.horn.{u} (d + 2) 0).obj U),
        (∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv ε).toOrderHom a = 1) →
        g.app U (ε, ⟨x, hx⟩) = f.app U x),
      { m : (hornLeftProdSubcomplex.{u} d : SSet.{u}) ⟶ L.obj //
        ∀ U p, m.app U p =
          if hx : p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj U then
            g.app U (p.1.2, ⟨p.1.1, hx⟩)
          else f.app U p.1.1 } := by
    intro g f hov
    refine ⟨{
      app := fun U ↦ TypeCat.ofHom fun p ↦
        if hx : p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj U then
          g.app U (p.1.2, ⟨p.1.1, hx⟩)
        else f.app U p.1.1
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        change (if hx' : (Δ[d + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj V then
            g.app V ((Δ[1] : SSet.{u}).map φ p.1.2, ⟨(Δ[d + 2] : SSet.{u}).map φ p.1.1, hx'⟩)
          else f.app V ((Δ[d + 2] : SSet.{u}).map φ p.1.1)) =
          L.obj.map φ (if hx : p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj U then
            g.app U (p.1.2, ⟨p.1.1, hx⟩)
          else f.app U p.1.1)
        by_cases hx : p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj U
        · have hx' : (Δ[d + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj V :=
            (SSet.horn.{u} (d + 2) 0).map φ hx
          simp only [hx', hx, ↓reduceDIte]
          exact NatTrans.naturality_apply g φ
            ((p.1.2, (⟨p.1.1, hx⟩ : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}).obj U)) :
              ((Δ[1] : SSet.{u}) ⊗ (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u})).obj U)
        · have hε : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom a = 1 :=
            p.2.resolve_left hx
          have hε' : ∀ a : Fin (V.unop.len + 1),
              (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom a = 1 :=
            fun a ↦ hε (φ.unop.toOrderHom a)
          simp only [hx, ↓reduceDIte]
          split_ifs with hx'
          · exact (hov ((Δ[d + 2] : SSet.{u}).map φ p.1.1) ((Δ[1] : SSet.{u}).map φ p.1.2) hx' hε').trans
              (NatTrans.naturality_apply f φ p.1.1)
          · exact NatTrans.naturality_apply f φ p.1.1
    }, fun U p ↦ rfl⟩
  let uPrism_pack := mkUPrism gU (SSet.stdSimplex.map β_base ≫ SSet.stdSimplex.map α ≫ σ) hoverlap
  let uPrism : (hornLeftProdSubcomplex.{u} d : SSet.{u}) ⟶ L.obj := uPrism_pack.1
  -- Show the leading edge `(0, 0) → (1, 0)` of `uPrism` equals `ev₀(c)`, hence is an equivalence!
  have hedge_hMap : ∀ (hmem : SSet.stdSimplex.objEquiv.symm (edge01Hom d) ∈
      (SSet.horn.{u} (d + 2) 0).obj (op ⦋1⦌)),
      hMap.app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom d), hmem⟩ = c := by
    intro hmem
    have hnot1 : ¬ ∀ a, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
        (edge01Hom d))).toOrderHom a ≠ (1 : Fin (d + 3)) := by
      push Not; refine ⟨1, ?_⟩; rw [Equiv.apply_symm_apply]
      apply Fin.ext; change (1 : Fin 2).1 = (1 : Fin (d + 3)).1
      simp only [Fin.val_one']; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    cases d with
    | zero =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · exact absurd h1 hnot1
      have hfac : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (edge01Hom 0))) (2 : Fin 3) (fun a ha ↦ by
            rw [Equiv.apply_symm_apply] at ha
            have hv := congrArg Fin.val ha; have hlt := a.2; change a.1 < 2 at hlt; change a.1 = 2 at hv; omega) =
          𝟙 ⦋1⦌ := by
        apply delta_cancel_right 2
        rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply, Category.id_comp]
        apply simplexHom_ext; intro a; fin_cases a <;> rfl
      rw [hfac, op_id, sset_map_id_apply]
    | succ d' =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · exact absurd h1 hnot1
      have hfac_e01 : ∀ (j : Fin (d' + 2)) (hj : ∀ a, (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (edge01Hom (d' + 1)))).toOrderHom a ≠
            ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 1 + 2 + 1; omega⟩),
          factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (edge01Hom (d' + 1))))
            ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 1 + 2 + 1; omega⟩ hj = edge01Hom d' := by
        intro j hj
        apply delta_cancel_right ⟨j.1 + 2, by have := j.2; change j.1 + 2 < d' + 1 + 2 + 1; omega⟩
        rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply]
        apply simplexHom_ext; intro a
        rw [simplexApply_comp, edge01Hom, edge01Hom, simplexApply_simplexHom, simplexApply_simplexHom]
        change (⟨a.1, _⟩ : Fin (d' + 4)).1 =
          ((⟨j.1 + 2, by have := j.2; omega⟩ : Fin (d' + 4)).succAbove ⟨a.1, by have := a.2; omega⟩).1
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by have := a.2; dsimp; omega))]; rfl
      rw [hfac_e01]
      exact (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ _), delta_mem_boundary _⟩).2.1
  have heq : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (hornLeftProdLeadingEdge d ≫ uPrism))) := by
    have hy_eq : SSet.yonedaEquiv (hornLeftProdLeadingEdge d ≫ uPrism) =
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      have hmem01 : SSet.stdSimplex.objEquiv.symm (edge01Hom d) ∈
          (SSet.horn.{u} (d + 2) 0).obj (op ⦋1⦌) := by
        apply (SSet.mem_horn_iff_notMem_range _ 0).2
        refine ⟨Fin.last (d + 2), by simp, fun ⟨a, ha⟩ ↦ ?_⟩
        have hv := congrArg Fin.val ha; have hlt := a.2; change a.1 < 2 at hlt; change a.1 = d + 2 at hv; omega
      have hlead_eq : ((hornLeftProdLeadingEdge d).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).1 =
          (SSet.stdSimplex.objEquiv.symm (edge01Hom d),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
        apply Prod.ext
        · apply SSet.stdSimplex.ext; intro a; rfl
        · apply SSet.stdSimplex.ext; intro a; rfl
      have h1 : SSet.yonedaEquiv (hornLeftProdLeadingEdge d ≫ uPrism) =
          (MonoidalClosed.uncurry (hMap ≫ p2)).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
              ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom d), hmem01⟩) := by
        change uPrism.app (op ⦋1⦌) ((hornLeftProdLeadingEdge d).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
        rw [uPrism_pack.2]
        have hx1 : ((hornLeftProdLeadingEdge d).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).1.1 ∈ (SSet.horn.{u} (d + 2) 0).obj (op ⦋1⦌) := by
          rw [hlead_eq]; exact hmem01
        simp only [hx1, ↓reduceDIte]
        dsimp only [gU]
        congr 1
      rw [h1]
      let e01Map : (Δ[1] : SSet.{u}) ⟶ (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) :=
        SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom d), hmem01⟩
      have he01_comp : e01Map ≫ hMap = SSet.yonedaEquiv.symm c := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hedge_hMap hmem01
      rw [← he01_comp, Category.assoc, MonoidalClosed.uncurry_natural_left]
      change (MonoidalClosed.uncurry (hMap ≫ p2)).app (op ⦋1⦌) _ =
        (MonoidalClosed.uncurry (hMap ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            e01Map.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      rfl
    rw [hy_eq]; exact hc_ev0
  -- Extend `uPrism` to `H : Δ[d + 2] ⊗ Δ[1] ⟶ L.obj` via Section 3!
  obtain ⟨H, hH⟩ := hornLeftProd_extension_of_edgeIsEquivalence d uPrism heq
  let H_swap : (Δ[1] : SSet.{u}) ⊗ (Δ[d + 2] : SSet.{u}) ⟶ L.obj :=
    { app := fun U ↦ TypeCat.ofHom fun (p : (Δ[1] : SSet.{u}).obj U × (Δ[d + 2] : SSet.{u}).obj U) ↦
        H.app U ((p.2, p.1) : ((Δ[d + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext
        intro (p : (Δ[1] : SSet.{u}).obj U × (Δ[d + 2] : SSet.{u}).obj U)
        exact NatTrans.naturality_apply H φ
          ((p.2, p.1) : ((Δ[d + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U) }
  let fArrow : (Δ[d + 2] : SSet.{u}) ⟶ (qcatArrow L).obj := MonoidalClosed.curry H_swap
  have hpb_sq : SSet.stdSimplex.map β_base ≫ SSet.stdSimplex.map α ≫ σ =
      fArrow ≫ (qcatArrowCod L).hom := by
    rw [curry_comp_qcatArrowCod]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have hmem_top : (x, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) ∈
        (hornLeftProdSubcomplex.{u} d).obj U :=
      Or.inr (fun _ ↦ rfl)
    have hHt := ConcreteCategory.congr_hom (NatTrans.congr_app hH U) ⟨_, hmem_top⟩
    change (SSet.stdSimplex.map β_base ≫ SSet.stdSimplex.map α ≫ σ).app U x =
      ((hornLeftProdSubcomplex.{u} d).ι ≫ H).app U ⟨_, hmem_top⟩
    rw [hHt, uPrism_pack.2]
    split_ifs with hx
    · exact (hoverlap x _ hx (fun _ ↦ rfl)).symm
    · rfl
  let l : (Δ[d + 2] : SSet.{u}) ⟶ E := pullback.lift (SSet.stdSimplex.map β_base) fArrow hpb_sq
  have hl : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ l = hMap := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]; exact hbase.symm
    · rw [Category.assoc, pullback.lift_snd]
      rw [← MonoidalClosed.curry_uncurry ((Λ[d + 2, (0 : Fin (d + 3))] :
          SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ fArrow),
        ← MonoidalClosed.curry_uncurry (hMap ≫ p2)]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨ε, x⟩
      have h1 : (MonoidalClosed.uncurry ((Λ[d + 2, (0 : Fin (d + 3))] :
          SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ fArrow)).app U (ε, x) =
          H.app U (x.1, ε) := by
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]; rfl
      rw [h1]
      have hmem_h : (x.1, ε) ∈ (hornLeftProdSubcomplex.{u} d).obj U := Or.inl x.2
      have hHh := ConcreteCategory.congr_hom (NatTrans.congr_app hH U) ⟨(x.1, ε), hmem_h⟩
      change ((hornLeftProdSubcomplex.{u} d).ι ≫ H).app U ⟨(x.1, ε), hmem_h⟩ = _
      rw [hHh, uPrism_pack.2]
      simp only [x.2, ↓reduceDIte]; rfl
  -- Extract `τ_tri : (triMapSpace E c b) _⦋d⦌` and verify `fac_left`, `fac_right`.
  let τ : E _⦋d + 2⦌ := SSet.yonedaEquiv l
  have hface1 : E.map (SimplexCategory.δ (1 : Fin (d + 3))).op τ = (SSet.yonedaEquiv v).1 := by
    have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin (d + 3))) ∈
        (Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).obj (op ⦋d + 1⦌) := by
      apply (SSet.mem_horn_iff_notMem_range _ 0).2
      refine ⟨1, fun h10 ↦ by
        have hv := congrArg Fin.val h10; simp only [Fin.val_one', Fin.val_zero] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega,
        fun ⟨a, ha⟩ ↦ Fin.succAbove_ne 1 a ?_⟩
      change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ 1))).toOrderHom a = 1 at ha
      rwa [Equiv.apply_symm_apply] at ha
    have hl1 := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋d + 1⦌))
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin (d + 3))), hmem⟩
    rw [← yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (1 : Fin (d + 3))) l]
    change ((Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ l).app (op ⦋d + 1⦌)
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin (d + 3))), hmem⟩ = _
    rw [hl1]
    have hmiss1 : ∀ a, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.δ (1 : Fin (d + 3))))).toOrderHom a ≠ 1 := fun a ha ↦ by
      rw [Equiv.apply_symm_apply] at ha; exact Fin.succAbove_ne 1 a ha
    have hfac_id : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.δ (1 : Fin (d + 3))))) 1 hmiss1 = 𝟙 ⦋d + 1⦌ := by
      apply delta_cancel_right 1
      rw [factorThroughDelta_comp_delta, Equiv.apply_symm_apply, Category.id_comp]
    cases d with
    | zero =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · rw [hfac_id, op_id, sset_map_id_apply]
      · exact absurd hmiss1 h1
    | succ d' =>
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · rw [hfac_id, op_id, sset_map_id_apply]
      · exact absurd hmiss1 h1
  have hedge : E.map (edge01Hom d).op τ = c := by
    have hmem : SSet.stdSimplex.objEquiv.symm (edge01Hom d) ∈
        (SSet.horn.{u} (d + 2) 0).obj (op ⦋1⦌) := by
      apply (SSet.mem_horn_iff_notMem_range _ 0).2
      refine ⟨Fin.last (d + 2), by simp, fun ⟨a, ha⟩ ↦ ?_⟩
      have hv := congrArg Fin.val ha; have hlt := a.2; change a.1 < 2 at hlt; change a.1 = d + 2 at hv; omega
    have hle := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌))
      ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom d), hmem⟩
    rw [← yonedaEquiv_stdSimplex_map_comp (edge01Hom d) l]
    change ((Λ[d + 2, (0 : Fin (d + 3))] : SSet.Subcomplex (Δ[d + 2] : SSet.{u})).ι ≫ l).app (op ⦋1⦌)
      ⟨SSet.stdSimplex.objEquiv.symm (edge01Hom d), hmem⟩ = c
    rw [hle]; exact hedge_hMap hmem
  have htail : E.map (tailFaceHom d).op τ = E.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b := by
    have htf : tailFaceHom d = SimplexCategory.δ (0 : Fin (d + 2)) ≫ SimplexCategory.δ (1 : Fin (d + 3)) := by
      apply simplexHom_ext; intro a; rfl
    rw [htf, op_comp, ← sset_map_comp_apply, hface1]
    exact (SSet.yonedaEquiv v).2.2
  let τ_tri : (triMapSpace E c b) _⦋d⦌ := ⟨τ, hedge, htail⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm τ_tri
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext U; rcases U with ⟨w⟩; apply ConcreteCategory.hom_ext; intro σb
    apply Subtype.ext
    cases d with
    | zero =>
      have hne := σb.2; rw [SSet.mem_boundary_iff_notMem_range] at hne
      obtain ⟨i, hi⟩ := hne
      exact absurd (Set.mem_range.2 ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.eq_zero _ |>.trans (Fin.eq_zero i).symm⟩) hi
    | succ d' =>
      have hbd := σb.2; rw [SSet.mem_boundary_iff_notMem_range] at hbd
      obtain ⟨j, hj⟩ := hbd
      have hj' : ∀ a, (SSet.stdSimplex.objEquiv σb.1).toOrderHom a ≠ j := fun a ha ↦ hj ⟨a, ha⟩
      let g : w ⟶ ⦋d'⦌ := factorThroughDelta (SSet.stdSimplex.objEquiv σb.1) j hj'
      have hσ_eq : σb = (∂Δ[d' + 1] : SSet.{u}).map g.op
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩ := by
        apply Subtype.ext
        change σb.1 = (Δ[d' + 1] : SSet.{u}).map g.op (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))
        rw [stdSimplex_map_objEquiv_symm, factorThroughDelta_comp_delta, Equiv.symm_apply_apply]
      rw [hσ_eq]
      have hnat_u := NatTrans.naturality_apply u g.op
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      have hnat_l := NatTrans.naturality_apply ((∂Δ[d' + 1] : SSet.Subcomplex (Δ[d' + 1] : SSet.{u})).ι ≫
        SSet.yonedaEquiv.symm τ_tri) g.op
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩
      rw [hnat_u, hnat_l]
      change E.map (triAdjoinHom g).op (((SSet.yonedaEquiv.symm τ_tri).app (op ⦋d'⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1) =
        E.map (triAdjoinHom g).op
          ((u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩).1)
      congr 1
      have hy_l : ((SSet.yonedaEquiv.symm τ_tri).app (op ⦋d'⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))).1 =
          E.map (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))).op τ := by
        have hc := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ j) (SSet.yonedaEquiv.symm τ_tri)
        rw [Equiv.apply_symm_apply] at hc
        exact (congrArg Subtype.val hc).trans (by
          change E.map (triAdjoinHom (SimplexCategory.δ j)).op τ = _
          rw [triAdjoinHom_delta])
      rw [hy_l]
      have hmemj : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))) ∈
          (Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).obj (op ⦋d' + 2⦌) := by
        apply (SSet.mem_horn_iff_notMem_range _ 0).2
        refine ⟨⟨j.1 + 2, by omega⟩, fun h0 ↦ by
          have hval := congrArg Fin.val h0; simp only [Fin.val_zero] at hval; omega,
          fun ⟨a, ha⟩ ↦ Fin.succAbove_ne (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)) a ?_⟩
        change (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom a = _ at ha
        rwa [Equiv.apply_symm_apply] at ha
      have hlj := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋d' + 2⦌))
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))), hmemj⟩
      rw [← yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))) l]
      change ((Λ[d' + 3, (0 : Fin (d' + 4))] : SSet.Subcomplex (Δ[d' + 3] : SSet.{u})).ι ≫ l).app (op ⦋d' + 2⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))), hmemj⟩ = _
      rw [hlj]
      have hnot1 : ¬ ∀ a, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom a ≠ 1 := by
        push Not; refine ⟨1, ?_⟩
        rw [Equiv.apply_symm_apply]
        change (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)).succAbove 1 = 1
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))]
        apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hchoose_eq : ∀ (k : Fin (d' + 2)),
          (∀ a, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom a ≠
            (⟨k.1 + 2, by have := k.2; omega⟩ : Fin (d' + 4))) →
          k = j := by
        intro k hk
        by_contra hne
        have hne' : (⟨k.1 + 2, by omega⟩ : Fin (d' + 4)) ≠ ⟨j.1 + 2, by omega⟩ :=
          fun heq ↦ hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne'
        exact hk a (by rw [Equiv.apply_symm_apply]; exact ha)
      dsimp only [hMap, triHornMap0]
      rw [typeCat_ofHom_apply]
      split_ifs with h1
      · exact absurd h1 hnot1
      have hkj : ∀ (p : ∃ k : Fin (d' + 2), ∀ a, (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4))))).toOrderHom a ≠
          (⟨k.1 + 2, by have := k.2; omega⟩ : Fin (d' + 4))),
          E.map (factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)))))
            ⟨(Classical.choose p).1 + 2, by have := (Classical.choose p).2; change _ < d' + 1 + 2 + 1; omega⟩
            (Classical.choose_spec p)).op
            (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (Classical.choose p)), delta_mem_boundary _⟩).1 =
          (u.app (op ⦋d'⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), delta_mem_boundary j⟩).1 := by
        intro p
        have hk : Classical.choose p = j := hchoose_eq _ (Classical.choose_spec p)
        have hfac_eq : factorThroughDelta (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.δ (⟨j.1 + 2, by omega⟩ : Fin (d' + 4)))))
            ⟨(Classical.choose p).1 + 2, by have := (Classical.choose p).2; change _ < d' + 1 + 2 + 1; omega⟩
            (Classical.choose_spec p) = 𝟙 ⦋d' + 2⦌ := by
          apply delta_cancel_right ⟨(Classical.choose p).1 + 2, by have := (Classical.choose p).2; change _ < d' + 1 + 2 + 1; omega⟩
          rw [factorThroughDelta_comp_delta, Category.id_comp]
          exact (Equiv.apply_symm_apply _ _).trans
            (congrArg SimplexCategory.δ (Fin.ext (congrArg (· + 2) (congrArg Fin.val hk).symm)))
        rw [hfac_eq, op_id, sset_map_id_apply]
        exact congrArg Subtype.val (congrArg (u.app (op ⦋d'⦌))
          (Subtype.ext (congrArg SSet.stdSimplex.objEquiv.symm (congrArg SimplexCategory.δ hk))))
      exact hkj _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hface1

private def concreteLeftMapCastIso {X : SSet.{u}} {a a' b b' : X _⦋0⦌}
    (ha : a = a') (hb : b = b') :
    concreteLeftMap X a b ≅ concreteLeftMap X a' b' :=
  eqToIso (by subst ha; subst hb; rfl)

set_option maxHeartbeats 800000 in
private lemma arrowCodBaseChange_isBicategoricalEquivalence {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) :
    have : SSet.Quasicategory (relSubPullback L σ α) := relSubPullback_quasicategory L σ α
    have : SSet.Quasicategory (arrowCodPullback L σ α) := arrowCodPullback_quasicategory L σ α
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (arrowCodBaseChangeMap L σ α) :
        (⟨relSubPullback L σ α, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨arrowCodPullback L σ α, inferInstance⟩) := by
  classical
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory (relSubPullback L σ α) := relSubPullback_quasicategory L σ α
  have : SSet.Quasicategory (arrowCodPullback L σ α) := arrowCodPullback_quasicategory L σ α
  let R : SSet.{u} := relSubPullback L σ α
  let E : SSet.{u} := arrowCodPullback L σ α
  let ψ : R ⟶ E := arrowCodBaseChangeMap L σ α
  let p1 : E ⟶ (Δ[r] : SSet.{u}) := pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom
  let p2 : E ⟶ (qcatArrow L).obj := pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom
  let F : (⟨R, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩ := ObjectProperty.homMk ψ
  refine leftMappingSpaceRecognition F (arrowCodBaseChangeMap_essSurj L σ α) (fun p₀ p₁ ↦ ?_)
  let s : Fin (r + 1) := (SSet.stdSimplex.objEquiv p₀.1.1).toOrderHom 0
  let t : Fin (r + 1) := (SSet.stdSimplex.objEquiv p₁.1.1).toOrderHom 0
  have hqR : SSet.Quasicategory (concreteLeftMap R p₀ p₁) :=
    quasicategory_of_iso (leftMappingSpaceConcreteIso R p₀ p₁).symm
  have hqE : SSet.Quasicategory (concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁)) :=
    quasicategory_of_iso (leftMappingSpaceConcreteIso E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁)).symm
  suffices hconc : IsBicategoricalEquivalence
      (ObjectProperty.homMk (concreteLeftMapMap ψ p₀ p₁) :
        (⟨concreteLeftMap R p₀ p₁, hqR⟩ : SSet.QCat.{u}) ⟶
        ⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩) by
    let eR : leftMappingSpaceQCat R p₀ p₁ ≅
        ⟨concreteLeftMap R p₀ p₁, hqR⟩ :=
      ObjectProperty.isoMk _ (leftMappingSpaceConcreteIso R p₀ p₁)
    let eE : leftMappingSpaceQCat E
          (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁) ≅
        ⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩ :=
      ObjectProperty.isoMk _ (leftMappingSpaceConcreteIso E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁))
    have hsq : leftMappingSpaceQCatMap F p₀ p₁ =
        eR.hom ≫ (ObjectProperty.homMk (concreteLeftMapMap ψ p₀ p₁) :
          (⟨concreteLeftMap R p₀ p₁, hqR⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩) ≫ eE.inv := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change leftMappingSpaceMap ψ p₀ p₁ =
        (leftMappingSpaceConcreteIso R p₀ p₁).hom ≫ concreteLeftMapMap ψ p₀ p₁ ≫
          (leftMappingSpaceConcreteIso E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁)).inv
      rw [← Category.assoc, ← leftMappingSpaceConcreteIso_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [hsq]
    exact (isBicategoricalEquivalence_of_qcatIso eR).comp
      (hconc.comp (isBicategoricalEquivalence_of_qcatIso eE.symm))
  by_cases hst : s ≤ t
  · -- Case `s ≤ t`: factor through `triMapSpace E c_E (ψ p₁)` and reduce to the `t`-fiber!
    have hp0_mem : p₀.1.2 ∈ (tailChainSub L.obj σ (simplexApply α t)).obj (op ⦋0⦌) :=
      tailChainSub_mono L.obj σ (α.toOrderHom.monotone hst) (op ⦋0⦌)
        (by
          have h0 := p₀.2 s (𝟙 (op ⦋0⦌)) (fun a ↦ by have ha := Fin.eq_zero a; subst ha; exact le_rfl)
          rwa [sset_map_id_apply] at h0)
    have hp1_mem : p₁.1.2 ∈ (tailChainSub L.obj σ (simplexApply α t)).obj (op ⦋0⦌) :=
      by
        have h0 := p₁.2 t (𝟙 (op ⦋0⦌)) (fun a ↦ by have ha := Fin.eq_zero a; subst ha; exact le_rfl)
        rwa [sset_map_id_apply] at h0
    let x₀ : (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) _⦋0⦌ := ⟨p₀.1.2, hp0_mem⟩
    let x₁ : (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) _⦋0⦌ := ⟨p₁.1.2, hp1_mem⟩
    let β_st : ⦋1⦌ ⟶ ⦋r⦌ :=
      simplexHom (fun i : Fin 2 ↦ if i.1 = 0 then s else t)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hst] at hij ⊢)
    let c_R : R _⦋1⦌ :=
      ⟨(SSet.stdSimplex.objEquiv.symm β_st,
        (tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p₀.1.2), by
        intro i V φ hφ
        have hsi : s ≤ i := by
          have h0 := hφ ⟨0, Nat.zero_lt_succ _⟩
          have hle0 : s ≤ (β_st.toOrderHom (φ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)) := by
            change s ≤ (if ((φ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)).1 = 0 then s else t)
            split_ifs
            · exact le_rfl
            · exact hst
          exact le_trans hle0 h0
        have hmem0 : p₀.1.2 ∈ (tailChainSub L.obj σ (simplexApply α i)).obj (op ⦋0⦌) :=
          tailChainSub_mono L.obj σ (α.toOrderHom.monotone hsi) (op ⦋0⦌)
            (by
              have h0 := p₀.2 s (𝟙 (op ⦋0⦌)) (fun a ↦ by have ha := Fin.eq_zero a; subst ha; exact le_rfl)
              rwa [sset_map_id_apply] at h0)
        have hcomp : (tailChainAmbient L.obj σ).map φ
            ((tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p₀.1.2) =
            (tailChainAmbient L.obj σ).map (SimplexCategory.const V.unop ⦋0⦌ 0).op p₀.1.2 := by
          rw [sset_map_comp_apply]; congr 1
        rw [hcomp]
        exact (tailChainSub L.obj σ (simplexApply α i)).map (SimplexCategory.const V.unop ⦋0⦌ 0).op hmem0⟩
    let c_E : E _⦋1⦌ := ψ.app (op ⦋1⦌) c_R
    have hcR_d1 : R.map (SimplexCategory.δ (1 : Fin 2)).op c_R = p₀ := by
      apply Subtype.ext; apply Prod.ext
      · apply SSet.stdSimplex.ext; intro a; have ha := Fin.eq_zero a; subst ha; rfl
      · change (tailChainAmbient L.obj σ).map (SimplexCategory.δ (1 : Fin 2)).op
            ((tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p₀.1.2) = p₀.1.2
        rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          apply simplexHom_ext; intro a; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        rw [h1, op_id, sset_map_id_apply]
    have hcR_d0 : R.map (SimplexCategory.δ (0 : Fin 2)).op c_R =
        (tailChainFiberIncl L σ α t).app (op ⦋0⦌) x₀ := by
      apply Subtype.ext; apply Prod.ext
      · apply SSet.stdSimplex.ext; intro a; have ha := Fin.eq_zero a; subst ha; rfl
      · change (tailChainAmbient L.obj σ).map (SimplexCategory.δ (0 : Fin 2)).op
            ((tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p₀.1.2) = p₀.1.2
        rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          apply simplexHom_ext; intro a; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        rw [h1, op_id, sset_map_id_apply]
    have hp1_eq : (tailChainFiberIncl L σ α t).app (op ⦋0⦌) x₁ = p₁ := by
      apply Subtype.ext; apply Prod.ext
      · apply SSet.stdSimplex.ext; intro a; have ha := Fin.eq_zero a; subst ha; rfl
      · rfl
    have hcE_d1 : E.map (SimplexCategory.δ (1 : Fin 2)).op c_E = ψ.app (op ⦋0⦌) p₀ := by
      rw [← NatTrans.naturality_apply ψ (SimplexCategory.δ (1 : Fin 2)).op c_R, hcR_d1]
    have hcE_d0 : E.map (SimplexCategory.δ (0 : Fin 2)).op c_E =
        (codFiberToArrowCodPullback L σ α t).app (op ⦋0⦌)
          ((tailChainFiberMap L σ (simplexApply α t)).app (op ⦋0⦌) x₀) := by
      rw [← NatTrans.naturality_apply ψ (SimplexCategory.δ (0 : Fin 2)).op c_R, hcR_d0]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tailChainFiberMap_comm L σ α t) (op ⦋0⦌)) x₀
    have hp1_cod : ψ.app (op ⦋0⦌) p₁ =
        (codFiberToArrowCodPullback L σ α t).app (op ⦋0⦌)
          ((tailChainFiberMap L σ (simplexApply α t)).app (op ⦋0⦌) x₁) := by
      rw [← hp1_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tailChainFiberMap_comm L σ α t) (op ⦋0⦌)) x₁
    have hc_base : p1.app (op ⦋1⦌) c_E = SSet.stdSimplex.objEquiv.symm β_st := by
      change ((ψ ≫ p1).app (op ⦋1⦌)) c_R = _
      dsimp only [ψ, arrowCodBaseChangeMap, p1]; rw [pullback.lift_fst]; rfl
    have hb_base : p1.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) p₁) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) := by
      change ((ψ ≫ p1).app (op ⦋0⦌)) p₁ = _
      dsimp only [ψ, arrowCodBaseChangeMap, p1]; rw [pullback.lift_fst]
      apply SSet.stdSimplex.ext; intro a; have ha := Fin.eq_zero a; subst ha; rfl
    have hc_ev0 : EdgeIsEquivalence (SSet.Edge.mk'
        ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
      let y₀ : L.obj _⦋0⦌ :=
        L.obj.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1 + (m - (simplexApply α t).1)⦌ 0).op
          (((tailChainSubProj L.obj σ (simplexApply α t)).app (op ⦋0⦌) x₀).1)
      have he_eq : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (SSet.Edge.id y₀).edge := by
        have hyc : SSet.yonedaEquiv.symm c_E = SSet.yonedaEquiv.symm c_R ≫ ψ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have huc : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
              SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            tailChainArrowPrismApp L.obj σ (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
                (relSubPullbackToRelSub L σ α).app (op ⦋1⦌) c_R) := by
          have hψp2 : ψ ≫ p2 = relSubPullbackToRelSub L σ α ≫
              MonoidalClosed.curry (tailChainArrowPrism L.obj σ) := by
            dsimp only [ψ, arrowCodBaseChangeMap, p2]
            rw [pullback.lift_snd]
            congr 1; dsimp [tailChainToArrowCod]; rw [pullback.lift_snd]
          rw [hyc, Category.assoc, hψp2, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_curry]
          change (tailChainArrowPrism L.obj σ).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
              (relSubPullbackToRelSub L σ α).app (op ⦋1⦌)
                ((SSet.yonedaEquiv.symm c_R).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = _
          have hyr : ((SSet.yonedaEquiv.symm c_R).app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = c_R :=
            Equiv.apply_symm_apply SSet.yonedaEquiv c_R
          rw [hyr]; rfl
        rw [huc]
        dsimp only [tailChainArrowPrismApp]
        have hex0 : ∃ a : Fin 2, (SSet.stdSimplex.objEquiv.{u}
            (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))).toOrderHom a = 0 :=
          ⟨0, by rw [Equiv.apply_symm_apply]; rfl⟩
        rw [dite_eq_left hex0]
        dsimp only [tailChainArrowPrismNonempty]
        let S0 := Finset.univ.filter (fun a : Fin 2 ↦
          (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))).toOrderHom a = 0)
        have hS0 : S0.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; rfl⟩⟩
        have htMax : S0.max' hS0 = (1 : Fin 2) := by
          apply le_antisymm
          · exact Fin.le_last _
          · exact Finset.le_max' S0 1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; rfl⟩)
        let inc : ⦋(S0.max' hS0).1⦌ ⟶ ⦋1⦌ :=
          simplexHom (fun a ↦ ⟨a.1, by have ha := a.2; change _ < (S0.max' hS0).1 + 1 at ha; have ht := (S0.max' hS0).2; omega⟩)
            (fun _ _ h ↦ Fin.mk_le_mk.2 h)
        have hmax_i : (SSet.stdSimplex.objEquiv ((relSubPullbackToRelSub L σ α).app (op ⦋1⦌) c_R).1.1).toOrderHom
            (S0.max' hS0) = simplexApply α t := by
          rw [htMax]; rfl
        -- Transport along `hmax_i` to `tailChainSub L.obj σ (simplexApply α t)` and use naturality of `tailChainSubProj`!
        have hsub_eq : ∀ (i : Fin (m + 1)) (hi : i = simplexApply α t)
            (hmem : (tailChainAmbient L.obj σ).map inc.op c_R.1.2 ∈ (tailChainSub L.obj σ i).obj (op ⦋(S0.max' hS0).1⦌))
            (θ : ⦋1⦌ ⟶ ⦋(S0.max' hS0).1 + 1 + (m - i.1)⦌)
            (hθ : ∀ a : Fin 2, (θ.toOrderHom a).1 ≤ (S0.max' hS0).1),
            L.obj.map θ.op (((tailChainSubProj L.obj σ i).app (op ⦋(S0.max' hS0).1⦌) ⟨_, hmem⟩).1) =
              (SSet.Edge.id y₀).edge := by
          intro i hi hmem θ hθ
          subst hi
          have hcx : (⟨(tailChainAmbient L.obj σ).map inc.op c_R.1.2, hmem⟩ :
              (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}).obj (op ⦋(S0.max' hS0).1⦌)) =
              (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}).map
                (SimplexCategory.const ⦋(S0.max' hS0).1⦌ ⦋0⦌ 0).op x₀ := by
            apply Subtype.ext
            change (tailChainAmbient L.obj σ).map inc.op
                ((tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p₀.1.2) = _
            rw [sset_map_comp_apply, ← op_comp]; rfl
          rw [hcx, NatTrans.naturality_apply (tailChainSubProj L.obj σ (simplexApply α t))]
          change L.obj.map θ.op
            (L.obj.map (joinMapLeft (SimplexCategory.const ⦋(S0.max' hS0).1⦌ ⦋0⦌ 0)
              (m - (simplexApply α t).1)).op
              (((tailChainSubProj L.obj σ (simplexApply α t)).app (op ⦋0⦌) x₀).1)) = _
          rw [sset_map_comp_apply, ← op_comp]
          change _ = L.obj.map (SimplexCategory.σ (0 : Fin 1)).op y₀
          dsimp only [y₀]
          rw [sset_map_comp_apply, ← op_comp]
          congr 2; apply congrArg L.obj.map; apply congrArg Opposite.op; apply simplexHom_ext; intro a
          rw [simplexApply_comp, simplexApply_comp, joinMapLeft, simplexApply_simplexHom]
          have ha : (simplexApply θ a).1 ≤ (S0.max' hS0).1 := hθ a
          rw [dite_eq_left ha]; rfl
        exact hsub_eq _ hmax_i _ _ (fun a ↦ by
          have ha : a.1 ≤ (S0.max' hS0).1 := by rw [htMax]; have := a.2; omega
          change ((if h : a.1 ≤ (S0.max' hS0).1 then (⟨a.1, _⟩ : Fin _) else _) : Fin _).1 ≤ (S0.max' hS0).1
          rw [dite_eq_left ha]; exact ha)
      have hsrc : L.obj.δ 1 ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = y₀ := by
        rw [he_eq]; exact (SSet.Edge.id y₀).src_eq
      have htgt : L.obj.δ 0 ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = y₀ := by
        rw [he_eq]; exact (SSet.Edge.id y₀).tgt_eq
      have hedge_eq : SSet.Edge.mk' ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c_E ≫ p2)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          SSet.Edge.castEndpoints hsrc htgt (SSet.Edge.id y₀) := by
        apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; exact he_eq
      rw [hedge_eq]
      exact (edgeIsEquivalence_id y₀).castEndpoints hsrc htgt
    -- Build the fiber mapping space isos `isoRFib`, `isoCodFib` and the lifting map `triLift`.
    let isoRFib : concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁ ≅
        concreteLeftMap R p₀ p₁ :=
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun τ ↦
              ⟨⟨(SSet.stdSimplex.objEquiv.symm (simplexHom
                  (fun a : Fin (U.unop.len + 2) ↦ if a.1 = 0 then s else t)
                  (fun a b hab ↦ by
                    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp only [ha, hb, ↓reduceIte]
                    · exact le_rfl
                    · exact hst
                    · exfalso; exact ha (Nat.eq_zero_of_le_zero (hb ▸ hab))
                    · exact le_rfl)),
                τ.1.1), by
                intro i V φ hφ
                by_cases hall0 : ∀ a : Fin (V.unop.len + 1), (φ.unop.toOrderHom a).1 = 0
                · have hsi : s ≤ i := by
                    have h0 := hφ ⟨0, Nat.zero_lt_succ _⟩
                    change (if (φ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).1 = 0 then s else t) ≤ i at h0
                    simp only [hall0, ↓reduceIte] at h0; exact h0
                  have hφ0 : φ.unop = SimplexCategory.const V.unop ⦋0⦌ 0 ≫
                      SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0 := by
                    apply simplexHom_ext; intro a; exact hall0 a
                  have hmap : (tailChainAmbient L.obj σ).map φ τ.1.1 =
                      (tailChainAmbient L.obj σ).map (SimplexCategory.const V.unop ⦋0⦌ 0).op p₀.1.2 := by
                    change (tailChainAmbient L.obj σ).map φ.unop.op τ.1.1 = _
                    rw [hφ0, op_comp, ← sset_map_comp_apply]
                    exact congrArg ((tailChainAmbient L.obj σ).map (SimplexCategory.const V.unop ⦋0⦌ 0).op)
                      (congrArg Subtype.val τ.2.1)
                  rw [hmap]
                  exact (tailChainSub L.obj σ (simplexApply α i)).map (SimplexCategory.const V.unop ⦋0⦌ 0).op
                    (tailChainSub_mono L.obj σ (α.toOrderHom.monotone hsi) (op ⦋0⦌)
                      (by
                        have h0 := p₀.2 s (𝟙 (op ⦋0⦌)) (fun a ↦ by have ha := Fin.eq_zero a; subst ha; exact le_rfl)
                        rwa [sset_map_id_apply] at h0))
                · push Not at hall0
                  obtain ⟨a, ha⟩ := hall0
                  have hti : t ≤ i := by
                    have h0 := hφ a
                    change (if (φ.unop.toOrderHom a).1 = 0 then s else t) ≤ i at h0
                    simp only [ha, ↓reduceIte] at h0; exact h0
                  exact tailChainSub_mono L.obj σ (α.toOrderHom.monotone hti) V
                    ((tailChainSub L.obj σ (simplexApply α t)).map φ τ.1.2)⟩, by
                constructor
                · apply Subtype.ext; apply Prod.ext
                  · apply SSet.stdSimplex.ext; intro a; have ha := Fin.eq_zero a; subst ha; rfl
                  · exact congrArg Subtype.val τ.2.1
                · apply Subtype.ext; apply Prod.ext
                  · apply SSet.stdSimplex.ext; intro a; rfl
                  · exact congrArg Subtype.val τ.2.2⟩
            naturality := fun {U V} φ ↦ by
              apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
              · apply SSet.stdSimplex.ext; intro a
                cases a using Fin.cases with
                | zero => rfl
                | succ j => rfl
              · rfl }
        inv :=
          { app := fun U ↦ TypeCat.ofHom fun τ ↦
              have hbase_le : ∀ a : Fin (U.unop.len + 2),
                  (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom a ≤ t := fun a ↦ by
                cases a using Fin.cases with
                | zero =>
                  have hv := congrArg (fun x : R _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom 0) τ.2.1
                  change (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom 0 = s at hv
                  rw [hv]; exact hst
                | succ j =>
                  have hd := congrArg (fun x : R.obj U ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom j) τ.2.2
                  change (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom j.succ = t at hd
                  rw [hd]
              ⟨⟨τ.1.1.2, by
                  have h := τ.1.2 t (𝟙 _) (fun a ↦ by rw [sset_map_id_apply]; exact hbase_le a)
                  rwa [sset_map_id_apply] at h⟩, by
                constructor
                · apply Subtype.ext; exact congrArg (fun x : R _⦋0⦌ ↦ x.1.2) τ.2.1
                · apply Subtype.ext; exact congrArg (fun x : R.obj U ↦ x.1.2) τ.2.2⟩
            naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        hom_inv_id := by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · apply SSet.stdSimplex.ext; intro a
            cases a using Fin.cases with
            | zero =>
              have hv := congrArg (fun x : R _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom 0) τ.2.1
              exact hv.symm
            | succ j =>
              have hd := congrArg (fun x : R.obj U ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom j) τ.2.2
              exact hd.symm
          · rfl }
    let y₀_cod : (codFiber L (simplexVertex σ (simplexApply α t))) _⦋0⦌ :=
      (tailChainFiberMap L σ (simplexApply α t)).app (op ⦋0⦌) x₀
    let y₁_cod : (codFiber L (simplexVertex σ (simplexApply α t))) _⦋0⦌ :=
      (tailChainFiberMap L σ (simplexApply α t)).app (op ⦋0⦌) x₁
    let sndCodFib : codFiber L (simplexVertex σ (simplexApply α t)) ⟶ (qcatArrow L).obj :=
      pullback.snd (endpointVertex L.obj (simplexVertex σ (simplexApply α t))) (qcatArrowCod L).hom
    let CLeftE : SSet.{u} :=
      concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁)
    have hliftCod_cond : ∀ {W : SimplexCategoryᵒᵖ} (z : CLeftE.obj W),
        toDeltaZero (Δ[W.unop.len + 1] : SSet.{u}) ≫ endpointVertex L.obj (simplexVertex σ (simplexApply α t)) =
          (SSet.yonedaEquiv.symm z.1 ≫ p2) ≫ (qcatArrowCod L).hom := by
      intro W z
      rw [Category.assoc]
      have hpb : p2 ≫ (qcatArrowCod L).hom = p1 ≫ (SSet.stdSimplex.map α ≫ σ) := pullback.condition.symm
      rw [hpb, ← Category.assoc]
      have hp1_const : SSet.yonedaEquiv.symm z.1 ≫ p1 =
          toDeltaZero (Δ[W.unop.len + 1] : SSet.{u}) ≫
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply SSet.stdSimplex.ext; intro a
        cases a using Fin.cases with
        | zero =>
          have hnat := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋0⦌ ⦋W.unop.len + 1⦌ 0).op z.1
          rw [z.2.1] at hnat
          have hnatc := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin 2)).op c_E
          rw [hc_base] at hnatc; rw [hnatc] at hnat
          exact (congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (0 : Fin 1)) hnat).symm
        | succ j =>
          have hnat := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin (W.unop.len + 2))).op z.1
          rw [z.2.2] at hnat
          have hnatb := NatTrans.naturality_apply p1 (SimplexCategory.const W.unop ⦋0⦌ 0).op (ψ.app (op ⦋0⦌) p₁)
          rw [hb_base] at hnatb; rw [hnatb] at hnat
          exact (congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom j) hnat).symm
      rw [hp1_const, Category.assoc, ← Category.assoc (SSet.stdSimplex.map _), ← SSet.stdSimplex.map_comp]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_endpointVertex]
      change σ.app (op ⦋0⦌) _ = σ.app (op ⦋0⦌) _
      congr 1
    let liftCod : ∀ {W : SimplexCategoryᵒᵖ} (z : CLeftE.obj W),
        (codFiber L (simplexVertex σ (simplexApply α t))) _⦋W.unop.len + 1⦌ :=
      fun {W} z ↦ SSet.yonedaEquiv (pullback.lift (toDeltaZero (Δ[W.unop.len + 1] : SSet.{u}))
        (SSet.yonedaEquiv.symm z.1 ≫ p2) (hliftCod_cond z))
    have hliftCod_snd : ∀ {W : SimplexCategoryᵒᵖ} (z : CLeftE.obj W),
        sndCodFib.app (op ⦋W.unop.len + 1⦌) (liftCod z) = p2.app (op ⦋W.unop.len + 1⦌) z.1 := by
      intro W z
      dsimp only [liftCod, sndCodFib]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hliftCod_map : ∀ {W : SimplexCategoryᵒᵖ} (z : CLeftE.obj W),
        (codFiberToArrowCodPullback L σ α t).app (op ⦋W.unop.len + 1⦌) (liftCod z) = z.1 := by
      intro W z
      apply SSet.yonedaEquiv.symm.injective
      have h1 : SSet.yonedaEquiv.symm ((codFiberToArrowCodPullback L σ α t).app (op ⦋W.unop.len + 1⦌) (liftCod z)) =
          SSet.yonedaEquiv.symm (liftCod z) ≫ codFiberToArrowCodPullback L σ α t := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1]; dsimp only [liftCod]; rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · dsimp only [codFiberToArrowCodPullback]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply SSet.stdSimplex.ext; intro a
        cases a using Fin.cases with
        | zero =>
          have hnat := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋0⦌ ⦋W.unop.len + 1⦌ 0).op z.1
          rw [z.2.1] at hnat
          have hnatc := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin 2)).op c_E
          rw [hc_base] at hnatc; rw [hnatc] at hnat
          exact congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (0 : Fin 1)) hnat
        | succ j =>
          have hnat := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin (W.unop.len + 2))).op z.1
          rw [z.2.2] at hnat
          have hnatb := NatTrans.naturality_apply p1 (SimplexCategory.const W.unop ⦋0⦌ 0).op (ψ.app (op ⦋0⦌) p₁)
          rw [hb_base] at hnatb; rw [hnatb] at hnat
          exact congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom j) hnat
      · dsimp only [codFiberToArrowCodPullback]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hcast_val : ∀ {X : SSet.{u}} {a₀ a₁ b₀ b₁ : X _⦋0⦌} (h₀ : a₀ = b₀) (h₁ : a₁ = b₁)
        (U : SimplexCategoryᵒᵖ) (z : (concreteLeftMap X a₀ a₁).obj U),
        ((concreteLeftMapCastIso h₀ h₁).hom.app U z).1 = z.1 := by
      intro X a₀ a₁ b₀ b₁ h₀ h₁ U z; subst h₀; subst h₁; rfl
    have hcod_snd : codFiberToArrowCodPullback L σ α t ≫ p2 = sndCodFib := by
      dsimp only [codFiberToArrowCodPullback, sndCodFib]; exact pullback.lift_snd _ _ _
    let isoCodFib : concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod ≅
        concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁) :=
      { hom := concreteLeftMapMap (codFiberToArrowCodPullback L σ α t) y₀_cod y₁_cod ≫
          (concreteLeftMapCastIso hcE_d0.symm hp1_cod.symm).hom
        inv :=
          { app := fun U ↦ TypeCat.ofHom fun τ ↦
              have hinj : ∀ {V : SimplexCategoryᵒᵖ} (z₁ z₂ : (codFiber L (simplexVertex σ (simplexApply α t))).obj V),
                  (codFiberToArrowCodPullback L σ α t).app V z₁ =
                    (codFiberToArrowCodPullback L σ α t).app V z₂ → z₁ = z₂ := by
                intro V z₁ z₂ hz
                rcases V with ⟨⟨k⟩⟩
                apply SSet.yonedaEquiv.symm.injective
                apply pullback.hom_ext
                · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro a
                  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
                · have hsnd : SSet.yonedaEquiv.symm z₁ ≫ codFiberToArrowCodPullback L σ α t ≫ p2 =
                      SSet.yonedaEquiv.symm z₂ ≫ codFiberToArrowCodPullback L σ α t ≫ p2 := by
                    rw [← Category.assoc, ← Category.assoc]
                    congr 1; apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                      Equiv.apply_symm_apply, hz]
                  dsimp only [codFiberToArrowCodPullback, p2] at hsnd
                  rwa [pullback.lift_snd] at hsnd
              ⟨liftCod τ, by
                constructor
                · apply hinj
                  rw [NatTrans.naturality_apply (codFiberToArrowCodPullback L σ α t), hliftCod_map τ,
                    τ.2.1, hcE_d0]
                · apply hinj
                  rw [NatTrans.naturality_apply (codFiberToArrowCodPullback L σ α t), hliftCod_map τ,
                    τ.2.2, hp1_cod, ← NatTrans.naturality_apply (codFiberToArrowCodPullback L σ α t)]⟩
            naturality := fun {U V} φ ↦ by
              apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
              apply SSet.yonedaEquiv.symm.injective
              apply pullback.hom_ext
              · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro a
                exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
              · apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                  Equiv.apply_symm_apply]
                change sndCodFib.app (op ⦋V.unop.len + 1⦌) (liftCod (CLeftE.map φ τ)) =
                  sndCodFib.app (op ⦋V.unop.len + 1⦌)
                    ((codFiber L (simplexVertex σ (simplexApply α t))).map
                      (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op (liftCod τ))
                rw [hliftCod_snd, NatTrans.naturality_apply sndCodFib, hliftCod_snd]
                exact NatTrans.naturality_apply p2 (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op τ.1 }
        hom_inv_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
          apply Subtype.ext; apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro a
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hstep : sndCodFib.app (op ⦋U.unop.len + 1⦌)
                (liftCod ((concreteLeftMapMap (codFiberToArrowCodPullback L σ α t) y₀_cod y₁_cod ≫
                  (concreteLeftMapCastIso hcE_d0.symm hp1_cod.symm).hom).app U τ)) =
                sndCodFib.app (op ⦋U.unop.len + 1⦌) τ.1 := by
              rw [hliftCod_snd]
              have hval : ((concreteLeftMapMap (codFiberToArrowCodPullback L σ α t) y₀_cod y₁_cod ≫
                  (concreteLeftMapCastIso hcE_d0.symm hp1_cod.symm).hom).app U τ).1 =
                  (codFiberToArrowCodPullback L σ α t).app (op ⦋U.unop.len + 1⦌) τ.1 := by
                simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
                rw [hcast_val]; rfl
              rw [hval]
              exact ConcreteCategory.congr_hom (NatTrans.congr_app hcod_snd (op ⦋U.unop.len + 1⦌)) τ.1
            exact hstep
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
          apply Subtype.ext
          change ((concreteLeftMapCastIso hcE_d0.symm hp1_cod.symm).hom.app U
            ((concreteLeftMapMap (codFiberToArrowCodPullback L σ α t) y₀_cod y₁_cod).app U
              ⟨liftCod τ, _⟩)).1 = τ.1
          rw [hcast_val]
          exact hliftCod_map τ }
    let triLift : concreteLeftMap R p₀ p₁ ⟶ triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁) :=
      { app := fun U ↦ TypeCat.ofHom fun τ ↦
          let τ_R : R _⦋U.unop.len + 2⦌ :=
            ⟨(SSet.stdSimplex.objEquiv.symm (simplexHom
                (fun a : Fin (U.unop.len + 3) ↦ if a.1 = 0 then s else t)
                (fun a b hab ↦ by
                  by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp only [ha, hb, ↓reduceIte]
                  · exact le_rfl
                  · exact hst
                  · exfalso; exact ha (Nat.eq_zero_of_le_zero (hb ▸ hab))
                  · exact le_rfl)),
              (tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2), by
              intro i V φ hφ
              by_cases hall0 : ∀ a : Fin (V.unop.len + 1), (φ.unop.toOrderHom a).1 = 0
              · have hsi : s ≤ i := by
                  have h0 := hφ ⟨0, Nat.zero_lt_succ _⟩
                  change (if (φ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).1 = 0 then s else t) ≤ i at h0
                  simp only [hall0, ↓reduceIte] at h0; exact h0
                have hφ0 : φ.unop ≫ SimplexCategory.σ (0 : Fin (U.unop.len + 2)) =
                    SimplexCategory.const V.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0 := by
                  apply simplexHom_ext; intro a
                  rw [simplexApply_comp]; change (Fin.predAbove 0 (φ.unop.toOrderHom a)).1 = 0
                  have ha0 : φ.unop.toOrderHom a = 0 := Fin.ext (hall0 a)
                  rw [ha0]; rfl
                rw [sset_map_comp_apply]
                change (tailChainAmbient L.obj σ).map (φ.unop ≫ SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2 ∈ _
                rw [hφ0, op_comp, ← sset_map_comp_apply]
                have hτ0 : (tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0).op τ.1.1.2 =
                    p₀.1.2 := congrArg (fun x : R _⦋0⦌ ↦ x.1.2) τ.2.1
                rw [hτ0]
                exact (tailChainSub L.obj σ (simplexApply α i)).map (SimplexCategory.const V.unop ⦋0⦌ 0).op
                  (tailChainSub_mono L.obj σ (α.toOrderHom.monotone hsi) (op ⦋0⦌)
                    (by
                      have h0 := p₀.2 s (𝟙 (op ⦋0⦌)) (fun a ↦ by have ha := Fin.eq_zero a; subst ha; exact le_rfl)
                      rwa [sset_map_id_apply] at h0))
              · push Not at hall0
                obtain ⟨a, ha⟩ := hall0
                have hti : t ≤ i := by
                  have h0 := hφ a
                  change (if (φ.unop.toOrderHom a).1 = 0 then s else t) ≤ i at h0
                  simp only [ha, ↓reduceIte] at h0; exact h0
                have hmem_t : τ.1.1.2 ∈ (tailChainSub L.obj σ (simplexApply α t)).obj (op ⦋U.unop.len + 1⦌) :=
                  ((isoRFib.inv.app U τ).1).2
                exact tailChainSub_mono L.obj σ (α.toOrderHom.monotone hti) V
                  ((tailChainSub L.obj σ (simplexApply α t)).map φ
                    ((tailChainSub L.obj σ (simplexApply α t)).map
                      (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op hmem_t))⟩
          ⟨ψ.app (op ⦋U.unop.len + 2⦌) τ_R, by
            constructor
            · rw [← NatTrans.naturality_apply ψ (edge01Hom U.unop.len).op τ_R]
              congr 1; apply Subtype.ext; apply Prod.ext
              · apply SSet.stdSimplex.ext; intro a; fin_cases a <;> rfl
              · change (tailChainAmbient L.obj σ).map (edge01Hom U.unop.len).op
                    ((tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2) = _
                rw [sset_map_comp_apply, ← op_comp]
                have h1 : edge01Hom U.unop.len ≫ SimplexCategory.σ (0 : Fin (U.unop.len + 2)) =
                    SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0 := by
                  apply simplexHom_ext; intro a; fin_cases a <;> rfl
                rw [h1, op_comp, ← sset_map_comp_apply]
                exact congrArg ((tailChainAmbient L.obj σ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
                  (congrArg (fun x : R _⦋0⦌ ↦ x.1.2) τ.2.1)
            · rw [← NatTrans.naturality_apply ψ (tailFaceHom U.unop.len).op τ_R,
                ← NatTrans.naturality_apply ψ (SimplexCategory.const U.unop ⦋0⦌ 0).op p₁]
              congr 1; apply Subtype.ext; apply Prod.ext
              · apply SSet.stdSimplex.ext; intro a; rfl
              · change (tailChainAmbient L.obj σ).map (tailFaceHom U.unop.len).op
                    ((tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2) = _
                rw [sset_map_comp_apply, ← op_comp]
                have h1 : tailFaceHom U.unop.len ≫ SimplexCategory.σ (0 : Fin (U.unop.len + 2)) =
                    SimplexCategory.δ (0 : Fin (U.unop.len + 2)) := by
                  apply simplexHom_ext; intro a; rfl
                rw [h1]
                exact congrArg (fun x : R.obj U ↦ x.1.2) τ.2.2⟩
        naturality := fun {U V} φ ↦ by
          apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
          simp only [ConcreteCategory.comp_apply]
          change ψ.app (op ⦋V.unop.len + 2⦌) _ = E.map (triAdjoinHom φ.unop).op (ψ.app (op ⦋U.unop.len + 2⦌) _)
          rw [← NatTrans.naturality_apply ψ (triAdjoinHom φ.unop).op]
          congr 1; apply Subtype.ext; apply Prod.ext
          · apply SSet.stdSimplex.ext; intro a
            cases a using Fin.cases with
            | zero => rfl
            | succ j =>
              cases j using Fin.cases with
              | zero => rfl
              | succ k =>
                change (if (triAdjoinHom φ.unop |>.toOrderHom k.succ.succ).1 = 0 then s else t) = t
                have hne : (triAdjoinHom φ.unop |>.toOrderHom k.succ.succ).1 ≠ 0 := by
                  change (simplexApply (triAdjoinHom φ.unop) k.succ.succ).1 ≠ 0
                  rw [triAdjoinHom, simplexApply_simplexHom]
                  have hnot : ¬ k.succ.succ.1 < 2 := by change ¬ k.1 + 1 + 1 < 2; omega
                  simp only [hnot, ↓reduceDIte]; dsimp; omega
                simp only [hne, ↓reduceIte]
          · change (tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (V.unop.len + 2))).op
                ((tailChainAmbient L.obj σ).map (CoherentNerveMappingComparison.initialAdjoinHom φ.unop).op τ.1.1.2) =
              (tailChainAmbient L.obj σ).map (triAdjoinHom φ.unop).op
                ((tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2)
            rw [sset_map_comp_apply, sset_map_comp_apply, ← op_comp, ← op_comp]
            congr 2; apply congrArg (tailChainAmbient L.obj σ).map; apply congrArg Opposite.op
            apply simplexHom_ext; intro a
            rw [simplexApply_comp, simplexApply_comp]
            cases a using Fin.cases with
            | zero => rfl
            | succ j =>
              cases j using Fin.cases with
              | zero => rfl
              | succ k =>
                have hnot : ¬ k.succ.succ.1 < 2 := by change ¬ k.1 + 1 + 1 < 2; omega
                change ((CoherentNerveMappingComparison.initialAdjoinHom φ.unop).toOrderHom
                    ((0 : Fin (V.unop.len + 2)).predAbove k.succ.succ)).1 =
                  ((0 : Fin (U.unop.len + 2)).predAbove
                    (simplexApply (triAdjoinHom φ.unop) k.succ.succ)).1
                rw [triAdjoinHom, simplexApply_simplexHom]
                simp only [hnot, ↓reduceDIte]
                have hpredL : (0 : Fin (V.unop.len + 2)).predAbove k.succ.succ = k.succ := rfl
                have hpredR : ∀ (x : Fin (U.unop.len + 1)) (h : x.1 + 2 < U.unop.len + 2 + 1),
                    ((0 : Fin (U.unop.len + 2)).predAbove ⟨x.1 + 2, h⟩).1 = x.1 + 1 :=
                  fun _ _ ↦ rfl
                rw [hpredL, hpredR]
                have heq : (⟨k.succ.succ.1 - 2, by have := k.2; omega⟩ : Fin (V.unop.len + 1)) = k := by
                  apply Fin.ext; change k.1 + 1 + 1 - 2 = k.1; omega
                rw [heq]; rfl }
    have htri0 : triLift ≫ triMapSpacePi0 E c_E (ψ.app (op ⦋0⦌) p₁) =
        concreteLeftMapMap ψ p₀ p₁ ≫ (concreteLeftMapCastIso hcE_d1.symm rfl).hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hcast_val]
      dsimp only [triLift, triMapSpacePi0, concreteLeftMapMap]
      simp only [typeCat_ofHom_apply]
      change E.map (SimplexCategory.δ (1 : Fin (U.unop.len + 3))).op _ = ψ.app (op ⦋U.unop.len + 1⦌) τ.1
      rw [← NatTrans.naturality_apply ψ (SimplexCategory.δ (1 : Fin (U.unop.len + 3))).op]
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply SSet.stdSimplex.ext; intro a
        cases a using Fin.cases with
        | zero =>
          have hv := congrArg (fun x : R _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom 0) τ.2.1
          exact hv.symm
        | succ j =>
          have hd := congrArg (fun x : R.obj U ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom j) τ.2.2
          exact hd.symm
      · change (tailChainAmbient L.obj σ).map (SimplexCategory.δ (1 : Fin (U.unop.len + 3))).op
            ((tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1.2) = τ.1.1.2
        rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.δ (1 : Fin (U.unop.len + 3)) ≫
            SimplexCategory.σ (0 : Fin (U.unop.len + 2)) = 𝟙 ⦋U.unop.len + 1⦌ := by
          apply simplexHom_ext; intro a
          cases a using Fin.cases with
          | zero => rfl
          | succ j => rfl
        rw [h1, op_id, sset_map_id_apply]
    have hisoCod_hom : isoCodFib.hom =
        concreteLeftMapMap (codFiberToArrowCodPullback L σ α t) y₀_cod y₁_cod ≫
          (concreteLeftMapCastIso hcE_d0.symm hp1_cod.symm).hom := rfl
    have htri1 : isoRFib.hom ≫ triLift ≫ triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁) =
        concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁ ≫ isoCodFib.hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hisoCod_hom]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hcast_val]
      dsimp only [triLift, triMapSpacePi1, isoRFib, concreteLeftMapMap]
      simp only [typeCat_ofHom_apply]
      change E.map (SimplexCategory.δ (0 : Fin (U.unop.len + 3))).op _ =
        (codFiberToArrowCodPullback L σ α t).app (op ⦋U.unop.len + 1⦌)
          ((tailChainFiberMap L σ (simplexApply α t)).app (op ⦋U.unop.len + 1⦌) τ.1)
      rw [← NatTrans.naturality_apply ψ (SimplexCategory.δ (0 : Fin (U.unop.len + 3))).op]
      have hcomm := ConcreteCategory.congr_hom
        (NatTrans.congr_app (tailChainFiberMap_comm L σ α t) (op ⦋U.unop.len + 1⦌)) τ.1
      refine Eq.trans ?_ hcomm
      change ψ.app (op ⦋U.unop.len + 1⦌) _ = ψ.app (op ⦋U.unop.len + 1⦌) _
      congr 1; apply Subtype.ext; apply Prod.ext
      · apply SSet.stdSimplex.ext; intro a; rfl
      · change (tailChainAmbient L.obj σ).map (SimplexCategory.δ (0 : Fin (U.unop.len + 3))).op
            ((tailChainAmbient L.obj σ).map (SimplexCategory.σ (0 : Fin (U.unop.len + 2))).op τ.1.1) = τ.1.1
        rw [sset_map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.δ (0 : Fin (U.unop.len + 3)) ≫
            SimplexCategory.σ (0 : Fin (U.unop.len + 2)) = 𝟙 ⦋U.unop.len + 1⦌ := by
          apply simplexHom_ext; intro a; rfl
        rw [h1, op_id, sset_map_id_apply]
    -- Close via 2-out-of-3 on `triMapSpacePi1`, `triMapSpacePi0`, and `tailChainFiberMap`!
    have hqE0 : SSet.Quasicategory
        (concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁)) :=
      quasicategory_of_iso (leftMappingSpaceConcreteIso E _ _).symm
    have hqE1 : SSet.Quasicategory
        (concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁)) :=
      quasicategory_of_iso (leftMappingSpaceConcreteIso E _ _).symm
    have hqTri : SSet.Quasicategory (triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁)) := by
      have : SSet.Quasicategory (concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E)
          (ψ.app (op ⦋0⦌) p₁)) := hqE1
      have : SSet.InnerFibration (triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁)) :=
        innerFibration_of_monoRLP _ (triMapSpacePi1_mem_monoRLP c_E (ψ.app (op ⦋0⦌) p₁))
      exact SSet.quasicategory_of_innerFibration (triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁))
    have hpi1_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁)) :
          (⟨triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁), hqTri⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE1⟩) :=
      monoRLP_isBicategoricalEquivalence _ (triMapSpacePi1_mem_monoRLP c_E (ψ.app (op ⦋0⦌) p₁))
    have hpi0_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (triMapSpacePi0 E c_E (ψ.app (op ⦋0⦌) p₁)) :
          (⟨triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁), hqTri⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE0⟩) :=
      monoRLP_isBicategoricalEquivalence _
        (triMapSpacePi0_mem_monoRLP_arrowCodPullback L σ α s t hst c_E (ψ.app (op ⦋0⦌) p₁)
          hc_base hb_base hc_ev0)
    have hqTFib : SSet.Quasicategory (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) :=
      tailChainSub_quasicategory L.obj σ (simplexApply α t)
    have hqCFib : SSet.Quasicategory (codFiber L (simplexVertex σ (simplexApply α t))) :=
      codFiber_quasicategory L (simplexVertex σ (simplexApply α t))
    have hqTFibMap : SSet.Quasicategory
        (concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁) :=
      quasicategory_of_iso (leftMappingSpaceConcreteIso _ x₀ x₁).symm
    have hqCFibMap : SSet.Quasicategory
        (concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod) :=
      quasicategory_of_iso (leftMappingSpaceConcreteIso _ y₀_cod y₁_cod).symm
    have hfib_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁) :
          (⟨concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁, hqTFibMap⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod, hqCFibMap⟩) := by
      have hmap_eq := leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence
        (ObjectProperty.homMk (tailChainFiberMap L σ (simplexApply α t)) :
          (⟨(tailChainSub L.obj σ (simplexApply α t) : SSet.{u}), hqTFib⟩ : SSet.QCat.{u}) ⟶
          ⟨codFiber L (simplexVertex σ (simplexApply α t)), hqCFib⟩)
        (tailChainFiberMap_isBicategoricalEquivalence L σ (simplexApply α t)) x₀ x₁
      have : SSet.Quasicategory (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) := hqTFib
      have : SSet.Quasicategory (codFiber L (simplexVertex σ (simplexApply α t))) := hqCFib
      let eT : (leftMappingSpaceQCat (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁) ≅
          ⟨concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁, hqTFibMap⟩ :=
        ObjectProperty.isoMk SSet.Quasicategory (leftMappingSpaceConcreteIso _ x₀ x₁)
      let eC : (leftMappingSpaceQCat (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod) ≅
          ⟨concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod, hqCFibMap⟩ :=
        ObjectProperty.isoMk SSet.Quasicategory (leftMappingSpaceConcreteIso _ y₀_cod y₁_cod)
      have hsq_fib : (ObjectProperty.homMk (concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁) :
          (⟨concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁, hqTFibMap⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod, hqCFibMap⟩) =
          eT.inv ≫ leftMappingSpaceQCatMap
            (ObjectProperty.homMk (tailChainFiberMap L σ (simplexApply α t)) :
              (⟨(tailChainSub L.obj σ (simplexApply α t) : SSet.{u}), hqTFib⟩ : SSet.QCat.{u}) ⟶
              ⟨codFiber L (simplexVertex σ (simplexApply α t)), hqCFib⟩) x₀ x₁ ≫ eC.hom := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁ =
          (leftMappingSpaceConcreteIso _ x₀ x₁).inv ≫
            leftMappingSpaceMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁ ≫
            (leftMappingSpaceConcreteIso _ y₀_cod y₁_cod).hom
        rw [leftMappingSpaceConcreteIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hsq_fib]
      exact (isBicategoricalEquivalence_of_qcatIso eT.symm).comp
        (hmap_eq.comp (isBicategoricalEquivalence_of_qcatIso eC))
    let qTriLift : (⟨concreteLeftMap R p₀ p₁, hqR⟩ : SSet.QCat.{u}) ⟶
        ⟨triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁), hqTri⟩ := ObjectProperty.homMk triLift
    let qPi1 : (⟨triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁), hqTri⟩ : SSet.QCat.{u}) ⟶
        ⟨concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE1⟩ :=
      ObjectProperty.homMk (triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁))
    let qPi0 : (⟨triMapSpace E c_E (ψ.app (op ⦋0⦌) p₁), hqTri⟩ : SSet.QCat.{u}) ⟶
        ⟨concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE0⟩ :=
      ObjectProperty.homMk (triMapSpacePi0 E c_E (ψ.app (op ⦋0⦌) p₁))
    let eRFib : (⟨concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁, hqTFibMap⟩ : SSet.QCat.{u}) ≅
        ⟨concreteLeftMap R p₀ p₁, hqR⟩ := ObjectProperty.isoMk SSet.Quasicategory isoRFib
    let eCodFib : (⟨concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod, hqCFibMap⟩ : SSet.QCat.{u}) ≅
        ⟨concreteLeftMap E (E.map (SimplexCategory.δ (0 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE1⟩ :=
      ObjectProperty.isoMk SSet.Quasicategory isoCodFib
    let eCast0 : (⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩ : SSet.QCat.{u}) ≅
        ⟨concreteLeftMap E (E.map (SimplexCategory.δ (1 : Fin 2)).op c_E) (ψ.app (op ⦋0⦌) p₁), hqE0⟩ :=
      ObjectProperty.isoMk SSet.Quasicategory (concreteLeftMapCastIso hcE_d1.symm rfl)
    have hcomp1 : qTriLift ≫ qPi1 = eRFib.inv ≫
        (ObjectProperty.homMk (concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁) :
          (⟨concreteLeftMap (tailChainSub L.obj σ (simplexApply α t) : SSet.{u}) x₀ x₁, hqTFibMap⟩ : SSet.QCat.{u}) ⟶
          ⟨concreteLeftMap (codFiber L (simplexVertex σ (simplexApply α t))) y₀_cod y₁_cod, hqCFibMap⟩) ≫
        eCodFib.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change triLift ≫ triMapSpacePi1 E c_E (ψ.app (op ⦋0⦌) p₁) =
        isoRFib.inv ≫ concreteLeftMapMap (tailChainFiberMap L σ (simplexApply α t)) x₀ x₁ ≫ isoCodFib.hom
      rw [← htri1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have htriLift_eq : IsBicategoricalEquivalence qTriLift :=
      IsBicategoricalEquivalence.of_comp_right hpi1_eq
        (hcomp1 ▸ (isBicategoricalEquivalence_of_qcatIso eRFib.symm).comp
          (hfib_eq.comp (isBicategoricalEquivalence_of_qcatIso eCodFib)))
    have hcomp0 : (ObjectProperty.homMk (concreteLeftMapMap ψ p₀ p₁) :
        (⟨concreteLeftMap R p₀ p₁, hqR⟩ : SSet.QCat.{u}) ⟶
        ⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩) =
        (qTriLift ≫ qPi0) ≫ eCast0.inv := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change concreteLeftMapMap ψ p₀ p₁ =
        (triLift ≫ triMapSpacePi0 E c_E (ψ.app (op ⦋0⦌) p₁)) ≫ (concreteLeftMapCastIso hcE_d1.symm rfl).inv
      rw [htri0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hcomp0]
    exact (htriLift_eq.comp hpi0_eq).comp (isBicategoricalEquivalence_of_qcatIso eCast0.symm)
  · -- Case `¬ s ≤ t`: both mapping spaces are empty, so `concreteLeftMapMap ψ p₀ p₁` is an isomorphism!
    have hEmptyR : ∀ U, IsEmpty ((concreteLeftMap R p₀ p₁).obj U) := fun U ↦ ⟨fun τ ↦ by
      have h0 : (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom 0 = s :=
        congrArg (fun x : R _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom 0) τ.2.1
      have h1 : (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom (1 : Fin (U.unop.len + 2)) = t :=
        congrArg (fun x : R.obj U ↦ (SSet.stdSimplex.objEquiv x.1.1).toOrderHom 0) τ.2.2
      have hm := (SSet.stdSimplex.objEquiv τ.1.1.1).toOrderHom.monotone (Fin.zero_le (1 : Fin (U.unop.len + 2)))
      rw [h0, h1] at hm; exact hst hm⟩
    have hEmptyE : ∀ U, IsEmpty ((concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁)).obj U) := fun U ↦ ⟨fun τ ↦ by
      have hnat0 := NatTrans.naturality_apply p1 (SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0).op τ.1
      rw [τ.2.1] at hnat0
      have h0 : (SSet.stdSimplex.objEquiv (p1.app (op ⦋U.unop.len + 1⦌) τ.1)).toOrderHom 0 = s := by
        have hv := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (0 : Fin 1)) hnat0
        have hp10 : p1.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) p₀) = p₀.1.1 := by
          change ((ψ ≫ p1).app (op ⦋0⦌)) p₀ = _; dsimp only [ψ, arrowCodBaseChangeMap, p1]; rw [pullback.lift_fst]; rfl
        rw [hp10] at hv; exact hv.symm
      have hnat1 := NatTrans.naturality_apply p1 (SimplexCategory.δ (0 : Fin (U.unop.len + 2))).op τ.1
      rw [τ.2.2] at hnat1
      have h1 : (SSet.stdSimplex.objEquiv (p1.app (op ⦋U.unop.len + 1⦌) τ.1)).toOrderHom (1 : Fin (U.unop.len + 2)) = t := by
        have hv := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (0 : Fin (U.unop.len + 1))) hnat1
        have hp11 : p1.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) p₁) = p₁.1.1 := by
          change ((ψ ≫ p1).app (op ⦋0⦌)) p₁ = _; dsimp only [ψ, arrowCodBaseChangeMap, p1]; rw [pullback.lift_fst]; rfl
        rw [NatTrans.naturality_apply p1 (SimplexCategory.const U.unop ⦋0⦌ 0).op (ψ.app (op ⦋0⦌) p₁), hp11] at hv
        exact hv.symm
      have hm := (SSet.stdSimplex.objEquiv (p1.app (op ⦋U.unop.len + 1⦌) τ.1)).toOrderHom.monotone
        (Fin.zero_le (1 : Fin (U.unop.len + 2)))
      rw [h0, h1] at hm; exact hst hm⟩
    have : IsIso (concreteLeftMapMap ψ p₀ p₁) :=
      concreteLeftMapMap_isIso_of_empty ψ p₀ p₁ hEmptyR hEmptyE
    let eEmpty : (⟨concreteLeftMap R p₀ p₁, hqR⟩ : SSet.QCat.{u}) ≅
        ⟨concreteLeftMap E (ψ.app (op ⦋0⦌) p₀) (ψ.app (op ⦋0⦌) p₁), hqE⟩ :=
      ObjectProperty.isoMk SSet.Quasicategory (asIso (concreteLeftMapMap ψ p₀ p₁))
    exact isBicategoricalEquivalence_of_qcatIso eEmpty

/-! ## Section 5: Boundary/Horn Gluing and Inner-Horn Pullback Stability Along `qcatArrowCod` -/

private lemma pre_comp_app_eq {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (Q : SSet.{u}) :
    (MonoidalClosed.pre g).app Q ≫ (MonoidalClosed.pre f).app Q =
      (MonoidalClosed.pre (f ≫ g)).app Q := by
  rw [← MonoidalClosed.curry_uncurry ((MonoidalClosed.pre g).app Q ≫ (MonoidalClosed.pre f).app Q),
    ← MonoidalClosed.curry_uncurry ((MonoidalClosed.pre (f ≫ g)).app Q)]
  congr 1

private lemma uncurry_comp_pre {A B T Q : SSet.{u}} (f : A ⟶ B) (s : T ⟶ (ihom B).obj Q) :
    MonoidalClosed.uncurry (s ≫ (MonoidalClosed.pre f).app Q) =
      (f ▷ T) ≫ MonoidalClosed.uncurry s := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq]

private lemma isPullback_ihom_of_isPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (hpo : IsPushout f g inl inr) (Q : SSet.QCat.{u}) :
    IsPullback
      ((MonoidalClosed.pre inl).app Q.obj)
      ((MonoidalClosed.pre inr).app Q.obj)
      ((MonoidalClosed.pre f).app Q.obj)
      ((MonoidalClosed.pre g).app Q.obj) := by
  have hw : (MonoidalClosed.pre inl).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj =
      (MonoidalClosed.pre inr).app Q.obj ≫ (MonoidalClosed.pre g).app Q.obj := by
    rw [pre_comp_app_eq, pre_comp_app_eq, hpo.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦
      let hpoT : IsPushout (f ▷ s.pt) (g ▷ s.pt) (inl ▷ s.pt) (inr ▷ s.pt) :=
        hpo.map (MonoidalCategory.tensorRight s.pt)
      MonoidalClosed.curry (hpoT.desc (MonoidalClosed.uncurry s.fst) (MonoidalClosed.uncurry s.snd) (by
        rw [← uncurry_comp_pre, ← uncurry_comp_pre, s.condition])))
    (fun s ↦ by
      let hpoT : IsPushout (f ▷ s.pt) (g ▷ s.pt) (inl ▷ s.pt) (inr ▷ s.pt) :=
        hpo.map (MonoidalCategory.tensorRight s.pt)
      rw [← MonoidalClosed.curry_uncurry (MonoidalClosed.curry _ ≫ _), uncurry_comp_pre,
        MonoidalClosed.uncurry_curry, hpoT.inl_desc, MonoidalClosed.curry_uncurry])
    (fun s ↦ by
      let hpoT : IsPushout (f ▷ s.pt) (g ▷ s.pt) (inl ▷ s.pt) (inr ▷ s.pt) :=
        hpo.map (MonoidalCategory.tensorRight s.pt)
      rw [← MonoidalClosed.curry_uncurry (MonoidalClosed.curry _ ≫ _), uncurry_comp_pre,
        MonoidalClosed.uncurry_curry, hpoT.inr_desc, MonoidalClosed.curry_uncurry])
    (fun s m hm1 hm2 ↦ by
      let hpoT : IsPushout (f ▷ s.pt) (g ▷ s.pt) (inl ▷ s.pt) (inr ▷ s.pt) :=
        hpo.map (MonoidalCategory.tensorRight s.pt)
      rw [← MonoidalClosed.curry_uncurry m]
      congr 1
      apply hpoT.hom_ext
      · rw [hpoT.inl_desc, ← uncurry_comp_pre, hm1]
      · rw [hpoT.inr_desc, ← uncurry_comp_pre, hm2]))

private def faceUnion {r : ℕ} (S : Finset (Fin (r + 1))) :
    SSet.Subcomplex (Δ[r] : SSet.{u}) where
  obj U := { x | ∃ i ∈ S, ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv x).toOrderHom a ≠ i }
  map {_U _V} φ x hx := by
    rcases hx with ⟨i, hiS, hne⟩
    exact ⟨i, hiS, fun a ↦ hne (φ.unop.toOrderHom a)⟩

private def relFaceSub {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) (S : Finset (Fin (r + 1))) :
    SSet.Subcomplex (relSubPullback L σ α) where
  obj U := { p | p.1.1 ∈ (faceUnion.{u} S).obj U }
  map {_U _V} φ _ hp := (faceUnion.{u} S).map φ hp

private def arrFaceSub {m r : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj)
    (α : ⦋r⦌ ⟶ ⦋m⦌) (S : Finset (Fin (r + 1))) :
    SSet.Subcomplex (arrowCodPullback L σ α) where
  obj U :=
    { p | (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U p ∈
        (faceUnion.{u} S).obj U }
  map {_U _V} φ p hp := by
    change (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app _V
        ((arrowCodPullback L σ α).map φ p) ∈ (faceUnion.{u} S).obj _V
    rw [NatTrans.naturality_apply (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom) φ p]
    exact (faceUnion.{u} S).map φ hp

private def arrowCodBaseChangeFaceMap {m r : ℕ} (L : SSet.QCat.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (α : ⦋r⦌ ⟶ ⦋m⦌) (S : Finset (Fin (r + 1))) :
    (relFaceSub L σ α S : SSet.{u}) ⟶ (arrFaceSub L σ α S : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    ⟨(arrowCodBaseChangeMap L σ α).app U p.1, by
      have hfst : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U
          ((arrowCodBaseChangeMap L σ α).app U p.1) = p.1.1.1 := by
        change ((arrowCodBaseChangeMap L σ α ≫ pullback.fst _ _).app U) p.1 = _
        dsimp only [arrowCodBaseChangeMap]; rw [pullback.lift_fst]; rfl
      change (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U _ ∈
        (faceUnion.{u} S).obj U
      rw [hfst]; exact p.2⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
    exact NatTrans.naturality_apply (arrowCodBaseChangeMap L σ α) φ p.1

private lemma isIso_of_empty_sset {X Y : SSet.{u}} (f : X ⟶ Y)
    (hX : ∀ U, IsEmpty (X.obj U)) (hY : ∀ U, IsEmpty (Y.obj U)) : IsIso f :=
  ⟨⟨{ app := fun U ↦ TypeCat.ofHom fun y ↦ (hY U).elim y
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro y; exact (hY _).elim y },
    by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; exact (hX U).elim x,
    by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; exact (hY U).elim y⟩⟩

private lemma functorQCatRestriction_isBicategoricalEquivalence_of_isIso {X Y : SSet.{u}}
    (f : X ⟶ Y) [IsIso f] (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (functorQCatRestriction f Q) := by
  let e : functorQCat Y Q (canonicalFunctorQuasicategory Y Q) ≅
      functorQCat X Q (canonicalFunctorQuasicategory X Q) :=
    { hom := functorQCatRestriction f Q
      inv := functorQCatRestriction (inv f) Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (MonoidalClosed.pre f).app Q.obj ≫ (MonoidalClosed.pre (inv f)).app Q.obj = 𝟙 _
        rw [pre_comp_app_eq, IsIso.inv_hom_id]; exact (MonoidalClosed.pre_id Y).symm ▸ rfl
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (MonoidalClosed.pre (inv f)).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj = 𝟙 _
        rw [pre_comp_app_eq, IsIso.hom_inv_id]; exact (MonoidalClosed.pre_id X).symm ▸ rfl }
  exact isBicategoricalEquivalence_of_qcatIso e

set_option maxHeartbeats 800000 in
private lemma arrowCodBaseChangeFaceMap_internalHomPrecomp_isBicategoricalEquivalence
    {m : ℕ} (L : SSet.QCat.{u}) (σ : (Δ[m] : SSet.{u}) ⟶ L.obj) (Q : SSet.QCat.{u}) :
    ∀ (r : ℕ) (α : ⦋r⦌ ⟶ ⦋m⦌) (S : Finset (Fin (r + 1))),
      IsBicategoricalEquivalence
        (functorQCatRestriction (arrowCodBaseChangeFaceMap L σ α S) Q) := by
  intro r
  induction r with
  | zero =>
    intro α S
    have hEmpty : ∀ U (x : (Δ[0] : SSet.{u}).obj U), x ∉ (faceUnion.{u} S).obj U := by
      rintro U x ⟨i, _, hne⟩
      exact hne ⟨0, Nat.zero_lt_succ _⟩ ((Fin.eq_zero _).trans (Fin.eq_zero i).symm)
    have : IsIso (arrowCodBaseChangeFaceMap L σ α S) :=
      isIso_of_empty_sset _ (fun U ↦ ⟨fun p ↦ hEmpty U p.1.1.1 p.2⟩) (fun U ↦ ⟨fun p ↦ hEmpty U _ p.2⟩)
    exact functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ Q
  | succ r' ih_r =>
    intro α S
    induction S using Finset.induction_on with
    | empty =>
      have hEmpty : ∀ U (x : (Δ[r' + 1] : SSet.{u}).obj U), x ∉ (faceUnion.{u} (∅ : Finset (Fin (r' + 2)))).obj U := by
        rintro U x ⟨i, hi, _⟩; exact Finset.notMem_empty i hi
      have : IsIso (arrowCodBaseChangeFaceMap L σ α ∅) :=
        isIso_of_empty_sset _ (fun U ↦ ⟨fun p ↦ hEmpty U p.1.1.1 p.2⟩) (fun U ↦ ⟨fun p ↦ hEmpty U _ p.2⟩)
      exact functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ Q
    | @insert i S₀ hiS ih_S =>
      let α' : ⦋r'⦌ ⟶ ⦋m⦌ := SimplexCategory.δ i ≫ α
      let S' : Finset (Fin (r' + 1)) := Finset.univ.filter (fun j : Fin (r' + 1) ↦ i.succAbove j ∈ S₀)
      have hface_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : (Δ[r'] : SSet.{u}).obj U),
          (SSet.stdSimplex.map (SimplexCategory.δ i)).app U y ∈ (faceUnion.{u} S₀).obj U ↔
            y ∈ (faceUnion.{u} S').obj U := by
        intro U y; constructor
        · rintro ⟨k, hkS, hne⟩
          have hki : k ≠ i := fun h ↦ hiS (h ▸ hkS)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩, fun a ha ↦ hne a ?_⟩
          change i.succAbove ((SSet.stdSimplex.objEquiv y).toOrderHom a) = i.succAbove j
          rw [ha]
        · rintro ⟨j, hjS, hne⟩
          refine ⟨i.succAbove j, (Finset.mem_filter.1 hjS).2, fun a ha ↦ hne a ?_⟩
          exact Fin.succAbove_right_injective ha
      -- Pushout for `relFaceSub L σ α (insert i S₀)`.
      let tRel : relSubPullback L σ α' ⟶ relSubPullback L σ α :=
        { app := fun U ↦ TypeCat.ofHom fun p ↦
            ⟨((SSet.stdSimplex.map (SimplexCategory.δ i)).app U p.1.1, p.1.2), by
              intro k V φ hφ
              have hle : ∀ a : Fin (V.unop.len + 1),
                  (SSet.stdSimplex.objEquiv ((Δ[r'] : SSet.{u}).map φ p.1.1)).toOrderHom a ≤
                    (SSet.stdSimplex.objEquiv ((Δ[r'] : SSet.{u}).map φ p.1.1)).toOrderHom
                      ⟨V.unop.len, Nat.lt_succ_self _⟩ := fun a ↦
                (SSet.stdSimplex.objEquiv ((Δ[r'] : SSet.{u}).map φ p.1.1)).toOrderHom.monotone
                  (Fin.le_def.2 (Nat.le_of_lt_succ a.2))
              let jMax := (SSet.stdSimplex.objEquiv ((Δ[r'] : SSet.{u}).map φ p.1.1)).toOrderHom
                ⟨V.unop.len, Nat.lt_succ_self _⟩
              have hmem := p.2 jMax φ hle
              have hjk : i.succAbove jMax ≤ k := hφ ⟨V.unop.len, Nat.lt_succ_self _⟩
              exact tailChainSub_mono L.obj σ (α.toOrderHom.monotone hjk) V hmem⟩
          naturality := fun {U V} φ ↦ by
            apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; apply Prod.ext
            · exact (NatTrans.naturality_apply (SSet.stdSimplex.map (SimplexCategory.δ i)) φ p.1.1).symm
            · rfl }
      have htRel_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (relSubPullback L σ α').obj U},
          tRel.app U y₁ = tRel.app U y₂ → y₁ = y₂ := by
        intro U y₁ y₂ heq
        apply Subtype.ext; apply Prod.ext
        · have h1 := congrArg (fun p : (relSubPullback L σ α).obj U ↦ p.1.1) heq
          apply SSet.stdSimplex.ext; intro a
          exact Fin.succAbove_right_injective
            (congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom a) h1)
        · exact congrArg (fun p : (relSubPullback L σ α).obj U ↦ p.1.2) heq
      have hle_rel : relFaceSub L σ α S₀ ≤ relFaceSub L σ α (insert i S₀) :=
        fun _ _ ⟨k, hk, hne⟩ ↦ ⟨k, Finset.mem_insert_of_mem hk, hne⟩
      have hpo_rel := isPushout_subcomplex_of_monic_cover hle_rel (relFaceSub L σ α' S') tRel
        htRel_inj
        (fun {U} y ↦ ⟨i, Finset.mem_insert_self i S₀, fun a ↦ Fin.succAbove_ne i _⟩)
        (fun {U} y ↦ hface_iff y.1.1)
        (fun {U} x hx ↦ by
          rcases x.2 with ⟨k, hk, hne⟩
          have hki : k = i := by
            rcases Finset.mem_insert.1 hk with rfl | hk0
            · rfl
            · exact absurd ⟨k, hk0, hne⟩ hx
          subst k
          let f_base : U.unop ⟶ ⦋r'⦌ := factorThroughDelta (SSet.stdSimplex.objEquiv x.1.1.1) i hne
          refine ⟨⟨(SSet.stdSimplex.objEquiv.symm f_base, x.1.1.2), ?_⟩, ?_⟩
          · intro j V φ hφ
            have hφ' : ∀ a : Fin (V.unop.len + 1),
                (SSet.stdSimplex.objEquiv ((Δ[r' + 1] : SSet.{u}).map φ x.1.1.1)).toOrderHom a ≤
                  i.succAbove j := fun a ↦ by
              have hc := congrArg (fun ψ : U.unop ⟶ ⦋r' + 1⦌ ↦ ψ.toOrderHom (φ.unop.toOrderHom a))
                (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv x.1.1.1) i hne)
              change (SSet.stdSimplex.objEquiv x.1.1.1).toOrderHom (φ.unop.toOrderHom a) ≤ i.succAbove j
              rw [← hc]
              exact i.succAbove_le_succAbove_iff.2 (hφ a)
            exact x.1.2 (i.succAbove j) φ hφ'
          · apply Subtype.ext; apply Prod.ext
            · apply SSet.stdSimplex.ext; intro a
              exact congrArg (fun ψ : U.unop ⟶ ⦋r' + 1⦌ ↦ ψ.toOrderHom a)
                (factorThroughDelta_comp_delta (SSet.stdSimplex.objEquiv x.1.1.1) i hne)
            · rfl)
      -- Pushout for `arrFaceSub L σ α (insert i S₀)`.
      let tArr : arrowCodPullback L σ α' ⟶ arrowCodPullback L σ α :=
        pullback.lift
          (pullback.fst (SSet.stdSimplex.map α' ≫ σ) (qcatArrowCod L).hom ≫
            SSet.stdSimplex.map (SimplexCategory.δ i))
          (pullback.snd (SSet.stdSimplex.map α' ≫ σ) (qcatArrowCod L).hom)
          (by rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.map _), ← SSet.stdSimplex.map_comp]
              exact pullback.condition)
      have htArr_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : (arrowCodPullback L σ α').obj U},
          tArr.app U y₁ = tArr.app U y₂ → y₁ = y₂ := by
        intro U y₁ y₂ heq
        rcases U with ⟨⟨d⟩⟩
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro a
          have h1 : SSet.yonedaEquiv.symm y₁ ≫ tArr ≫ pullback.fst _ _ =
              SSet.yonedaEquiv.symm y₂ ≫ tArr ≫ pullback.fst _ _ := by
            rw [← Category.assoc, ← Category.assoc]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply, heq]
          dsimp only [tArr] at h1; rw [pullback.lift_fst] at h1
          have h2 := congrArg (fun ψ ↦ (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv ψ)).toOrderHom a) h1
          exact Fin.succAbove_right_injective h2
        · have h1 : SSet.yonedaEquiv.symm y₁ ≫ tArr ≫ pullback.snd _ _ =
              SSet.yonedaEquiv.symm y₂ ≫ tArr ≫ pullback.snd _ _ := by
            rw [← Category.assoc, ← Category.assoc]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply, heq]
          dsimp only [tArr] at h1; rwa [pullback.lift_snd] at h1
      have hle_arr : arrFaceSub L σ α S₀ ≤ arrFaceSub L σ α (insert i S₀) :=
        fun _ _ ⟨k, hk, hne⟩ ↦ ⟨k, Finset.mem_insert_of_mem hk, hne⟩
      have hpo_arr := isPushout_subcomplex_of_monic_cover hle_arr (arrFaceSub L σ α' S') tArr
        htArr_inj
        (fun {U} y ↦ by
          have h1 : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U (tArr.app U y) =
              (SSet.stdSimplex.map (SimplexCategory.δ i)).app U
                ((pullback.fst (SSet.stdSimplex.map α' ≫ σ) (qcatArrowCod L).hom).app U y) := by
            change ((tArr ≫ pullback.fst _ _).app U) y = _
            dsimp only [tArr]; rw [pullback.lift_fst]; rfl
          change (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U _ ∈
            (faceUnion.{u} (insert i S₀)).obj U
          rw [h1]
          exact ⟨i, Finset.mem_insert_self i S₀, fun a ↦ Fin.succAbove_ne i _⟩)
        (fun {U} y ↦ by
          have h1 : (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U (tArr.app U y) =
              (SSet.stdSimplex.map (SimplexCategory.δ i)).app U
                ((pullback.fst (SSet.stdSimplex.map α' ≫ σ) (qcatArrowCod L).hom).app U y) := by
            change ((tArr ≫ pullback.fst _ _).app U) y = _
            dsimp only [tArr]; rw [pullback.lift_fst]; rfl
          change (pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app U _ ∈
            (faceUnion.{u} S₀).obj U ↔ _
          rw [h1]; exact hface_iff _)
        (fun {U} x hx ↦ by
          rcases U with ⟨⟨d⟩⟩
          rcases x.2 with ⟨k, hk, hne⟩
          have hki : k = i := by
            rcases Finset.mem_insert.1 hk with rfl | hk0
            · rfl
            · exact absurd ⟨k, hk0, hne⟩ hx
          subst k
          let f_base : ⦋d⦌ ⟶ ⦋r'⦌ :=
            factorThroughDelta (SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom).app (op ⦋d⦌) x.1)) i hne
          have hf_eq : SSet.stdSimplex.map f_base ≫ SSet.stdSimplex.map (SimplexCategory.δ i) =
              SSet.yonedaEquiv.symm x.1 ≫ pullback.fst (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            apply SSet.stdSimplex.ext; intro a
            exact congrArg (fun ψ : ⦋d⦌ ⟶ ⦋r' + 1⦌ ↦ ψ.toOrderHom a)
              (factorThroughDelta_comp_delta _ i hne)
          let y : (arrowCodPullback L σ α') _⦋d⦌ :=
            SSet.yonedaEquiv (pullback.lift (SSet.stdSimplex.map f_base)
              (SSet.yonedaEquiv.symm x.1 ≫ pullback.snd (SSet.stdSimplex.map α ≫ σ) (qcatArrowCod L).hom)
              (by
                dsimp only [α']
                rw [SSet.stdSimplex.map_comp]
                simp only [← Category.assoc]
                rw [hf_eq, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]))
          refine ⟨y, ?_⟩
          apply SSet.yonedaEquiv.symm.injective
          have h1 : SSet.yonedaEquiv.symm (tArr.app (op ⦋d⦌) y) = SSet.yonedaEquiv.symm y ≫ tArr := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [h1]; dsimp only [y]; rw [Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hf_eq]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
      -- Commutativity of `arrowCodBaseChangeMap` with `tRel` and `tArr`.
      have ht_comm : tRel ≫ arrowCodBaseChangeMap L σ α =
          arrowCodBaseChangeMap L σ α' ≫ tArr := by
        apply pullback.hom_ext
        · calc (tRel ≫ arrowCodBaseChangeMap L σ α) ≫ pullback.fst _ _
              = tRel ≫ (arrowCodBaseChangeMap L σ α ≫ pullback.fst _ _) := Category.assoc _ _ _
            _ = tRel ≫ relSubProj _ := by dsimp only [arrowCodBaseChangeMap]; rw [pullback.lift_fst]
            _ = relSubProj _ ≫ SSet.stdSimplex.map (SimplexCategory.δ i) := rfl
            _ = (arrowCodBaseChangeMap L σ α' ≫ pullback.fst _ _) ≫ SSet.stdSimplex.map (SimplexCategory.δ i) := by
              dsimp only [arrowCodBaseChangeMap]; rw [pullback.lift_fst]
            _ = arrowCodBaseChangeMap L σ α' ≫ (pullback.fst _ _ ≫ SSet.stdSimplex.map (SimplexCategory.δ i)) :=
              Category.assoc _ _ _
            _ = arrowCodBaseChangeMap L σ α' ≫ (tArr ≫ pullback.fst _ _) := by dsimp only [tArr]; rw [pullback.lift_fst]
            _ = (arrowCodBaseChangeMap L σ α' ≫ tArr) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
        · dsimp only [tArr, arrowCodBaseChangeMap]
          rw [Category.assoc, pullback.lift_snd, Category.assoc,
            pullback.lift_snd, pullback.lift_snd, ← Category.assoc tRel]
          congr 1
      -- Apply `isPullback_ihom_of_isPushout` to both pushouts and coglue via `isBicategoricalEquivalence_pullback_of_isofibrations`!
      have hpb_arr := isPullback_ihom_of_isPushout hpo_arr Q
      have hpb_rel := isPullback_ihom_of_isPushout hpo_rel Q
      have : SSet.Quasicategory Q.obj := Q.property
      have hq_arr : QCatIsofibration ((MonoidalClosed.pre (arrFaceSub L σ α' S').ι).app Q.obj) :=
        qcatIsofibration_functorQCatRestriction (arrFaceSub L σ α' S').ι Q
      have hq_rel : QCatIsofibration ((MonoidalClosed.pre (relFaceSub L σ α' S').ι).app Q.obj) :=
        qcatIsofibration_functorQCatRestriction (relFaceSub L σ α' S').ι Q
      have hBq : (MonoidalClosed.pre (arrowCodBaseChangeMap L σ α')).app Q.obj ≫
          (MonoidalClosed.pre (relFaceSub L σ α' S').ι).app Q.obj =
          (MonoidalClosed.pre (arrFaceSub L σ α' S').ι).app Q.obj ≫
          (MonoidalClosed.pre (arrowCodBaseChangeFaceMap L σ α' S')).app Q.obj := by
        rw [pre_comp_app_eq, pre_comp_app_eq]; rfl
      have hB_eq : IsBicategoricalEquivalence
          (ObjectProperty.homMk ((MonoidalClosed.pre (arrowCodBaseChangeMap L σ α')).app Q.obj) :
            (⟨(ihom (arrowCodPullback L σ α')).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨(ihom (relSubPullback L σ α')).obj Q.obj, inferInstance⟩) :=
        internalHomPrecomp_isBicategoricalEquivalence
          (arrowCodBaseChange_isBicategoricalEquivalence L σ α') Q
      have hres := isBicategoricalEquivalence_pullback_of_isofibrations
        hpb_arr hpb_rel hq_arr hq_rel
        ((MonoidalClosed.pre (arrowCodBaseChangeFaceMap L σ α S₀)).app Q.obj)
        ((MonoidalClosed.pre (arrowCodBaseChangeMap L σ α')).app Q.obj)
        ((MonoidalClosed.pre (arrowCodBaseChangeFaceMap L σ α' S')).app Q.obj)
        (by
          rw [pre_comp_app_eq, pre_comp_app_eq]; congr 2
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
          exact ConcreteCategory.congr_hom (NatTrans.congr_app ht_comm U) y.1)
        hBq ih_S hB_eq (ih_r α' S')
      have h_tr : ∀ {g : (ihom (arrFaceSub L σ α (insert i S₀) : SSet.{u})).obj Q.obj ⟶
            (ihom (relFaceSub L σ α (insert i S₀) : SSet.{u})).obj Q.obj},
          g = (MonoidalClosed.pre (arrowCodBaseChangeFaceMap L σ α (insert i S₀))).app Q.obj →
          IsBicategoricalEquivalence
            (ObjectProperty.homMk g :
              (⟨(ihom (arrFaceSub L σ α (insert i S₀) : SSet.{u})).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨(ihom (relFaceSub L σ α (insert i S₀) : SSet.{u})).obj Q.obj, inferInstance⟩) →
          IsBicategoricalEquivalence (functorQCatRestriction (arrowCodBaseChangeFaceMap L σ α (insert i S₀)) Q) := by
        intro g hg h; subst hg; exact h
      refine h_tr ?_ hres
      apply hpb_rel.hom_ext
      · rw [hpb_rel.lift_fst, pre_comp_app_eq, pre_comp_app_eq]; rfl
      · rw [hpb_rel.lift_snd, pre_comp_app_eq, pre_comp_app_eq]; congr 2
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app ht_comm U) y).symm

/-- **Main Theorem (Section 5 — Codomain Inner-Horn Pullback Stability)**:
For any quasicategory `L`, inner horn `Λ[n + 2, k] ↪ Δ[n + 2]` (`0 < k < n + 2`), simplex
`σ : Δ[n + 2] ⟶ L.obj`, and quasicategory `Q`, pulling back `Λ[n + 2, k].ι` along
`(qcatArrowCod L).hom` induces a bicategorical equivalence on internal homs into `Q.obj`. -/
theorem qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 3))
    (hk0 : 0 < k.val) (hkn : k.val < n + 2)
    (σ : (Δ[n + 2] : SSet.{u}) ⟶ L.obj) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (functorQCatRestriction
        (pullback.map ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom
          σ (qcatArrowCod L).hom (SSet.horn.{u} (n + 2) k).ι (𝟙 (qcatArrow L).obj) (𝟙 L.obj)
          (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory Q.obj := Q.property
  let S : Finset (Fin (n + 3)) := Finset.univ.erase k
  have hface_horn : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 2] : SSet.{u}).obj U),
      x ∈ (faceUnion.{u} S).obj U ↔ x ∈ (SSet.horn.{u} (n + 2) k).obj U := by
    intro U x
    rw [SSet.mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨i, hiS, hne⟩
      exact ⟨i, (Finset.mem_erase.1 hiS).1, fun ⟨a, ha⟩ ↦ hne a ha⟩
    · rintro ⟨i, hik, hnr⟩
      exact ⟨i, Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩, fun a ha ↦ hnr ⟨a, ha⟩⟩
  -- Iso `relSubPullback L σ (𝟙 ⦋n + 2⦌) ≅ relSub (tailChainSub L.obj σ)`.
  let eRelFull : (relSub (tailChainSub L.obj σ) : SSet.{u}) ≅ relSubPullback L σ (𝟙 ⦋n + 2⦌) :=
    Iso.refl _
  let eRelHorn : (relSubHorn (tailChainSub L.obj σ) k : SSet.{u}) ≅
      (relFaceSub L σ (𝟙 ⦋n + 2⦌) S : SSet.{u}) :=
    { hom :=
        { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1, p.2.1⟩, (hface_horn p.1.1).2 p.2.2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p.1.1, ⟨p.1.2, (hface_horn p.1.1.1).1 p.2⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eArrFull : arrowCodPullback L σ (𝟙 ⦋n + 2⦌) ≅ pullback σ (qcatArrowCod L).hom :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← pullback.condition]; simp)
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by simp [pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let fstArr : arrowCodPullback L σ (𝟙 ⦋n + 2⦌) ⟶ (Δ[n + 2] : SSet.{u}) :=
    pullback.fst (SSet.stdSimplex.map (𝟙 ⦋n + 2⦌) ≫ σ) (qcatArrowCod L).hom
  let fstHorn : pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom ⟶
      (SSet.horn.{u} (n + 2) k : SSet.{u}) :=
    pullback.fst ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom
  let pbMapHorn : pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom ⟶
      arrowCodPullback L σ (𝟙 ⦋n + 2⦌) :=
    pullback.map ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom
      (SSet.stdSimplex.map (𝟙 ⦋n + 2⦌) ≫ σ) (qcatArrowCod L).hom
      (SSet.horn.{u} (n + 2) k).ι (𝟙 (qcatArrow L).obj) (𝟙 L.obj) (by simp) (by simp)
  let eArrHornFst : (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S : SSet.{u}) ⟶ (SSet.horn.{u} (n + 2) k : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨fstArr.app U p.1, (hface_horn _).1 p.2⟩
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact NatTrans.naturality_apply fstArr φ p.1 }
  let eArrHornHom : (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S : SSet.{u}) ⟶
      pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom :=
    pullback.lift eArrHornFst ((arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ pullback.snd _ _)
      (by
        calc eArrHornFst ≫ ((SSet.horn.{u} (n + 2) k).ι ≫ σ)
            = (eArrHornFst ≫ (SSet.horn.{u} (n + 2) k).ι) ≫ σ := (Category.assoc _ _ _).symm
          _ = ((arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ fstArr) ≫ σ := rfl
          _ = (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ (fstArr ≫ σ) := Category.assoc _ _ _
          _ = (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ (fstArr ≫ (SSet.stdSimplex.map (𝟙 ⦋n + 2⦌) ≫ σ)) := by
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
          _ = (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ (pullback.snd _ _ ≫ (qcatArrowCod L).hom) := by
            dsimp only [fstArr]; rw [pullback.condition]
          _ = ((arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι ≫ pullback.snd _ _) ≫ (qcatArrowCod L).hom :=
            (Category.assoc _ _ _).symm)
  let eArrHornInv : pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom ⟶
      (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨pbMapHorn.app U p, by
          have h1 : fstArr.app U (pbMapHorn.app U p) = (fstHorn.app U p).1 := by
            change ((pbMapHorn ≫ fstArr).app U) p = _
            dsimp only [pbMapHorn, fstArr, fstHorn]; rw [pullback.lift_fst]; rfl
          change fstArr.app U _ ∈ (faceUnion.{u} S).obj U
          rw [h1]; exact (hface_horn _).2 (fstHorn.app U p).2⟩
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact NatTrans.naturality_apply pbMapHorn φ p }
  let eArrHorn : (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S : SSet.{u}) ≅
      pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom :=
    { hom := eArrHornHom
      inv := eArrHornInv
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        rcases U with ⟨⟨d⟩⟩
        apply SSet.yonedaEquiv.symm.injective
        change SSet.yonedaEquiv.symm (pbMapHorn.app (op ⦋d⦌) (eArrHornHom.app (op ⦋d⦌) p)) =
          SSet.yonedaEquiv.symm p.1
        have h1 : SSet.yonedaEquiv.symm (pbMapHorn.app (op ⦋d⦌) (eArrHornHom.app (op ⦋d⦌) p)) =
            SSet.yonedaEquiv.symm p ≫ eArrHornHom ≫ pbMapHorn := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        have h2 : SSet.yonedaEquiv.symm p.1 = SSet.yonedaEquiv.symm p ≫ (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [h1, h2]
        apply pullback.hom_ext
        · dsimp only [pbMapHorn, eArrHornHom]
          rw [Category.assoc, Category.assoc, pullback.lift_fst,
            ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst]; rfl
        · dsimp only [pbMapHorn, eArrHornHom]
          rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd, Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · dsimp only [eArrHornHom]
          rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
          have h1 : pbMapHorn ≫ fstArr = fstHorn ≫ (SSet.horn.{u} (n + 2) k).ι := by
            dsimp only [pbMapHorn, fstArr, fstHorn]; exact pullback.lift_fst _ _ _
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p
        · calc (eArrHornInv ≫ eArrHornHom) ≫
                pullback.snd ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom
              = (eArrHornInv ≫ (arrFaceSub L σ (𝟙 ⦋n + 2⦌) S).ι) ≫ pullback.snd _ _ := by
                rw [Category.assoc]; dsimp only [eArrHornHom]; rw [pullback.lift_snd, ← Category.assoc]
            _ = pbMapHorn ≫ pullback.snd _ _ := rfl
            _ = pullback.snd _ _ := by dsimp only [pbMapHorn]; rw [pullback.lift_snd, Category.comp_id]
            _ = 𝟙 _ ≫ pullback.snd _ _ := (Category.id_comp _).symm }
  let pbInc : pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom ⟶
      pullback σ (qcatArrowCod L).hom :=
    pullback.map ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowCod L).hom
      σ (qcatArrowCod L).hom (SSet.horn.{u} (n + 2) k).ι (𝟙 (qcatArrow L).obj) (𝟙 L.obj)
      (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
  have hsq : eRelHorn.hom ≫ arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S ≫ eArrHorn.hom ≫ pbInc =
      SSet.Subcomplex.homOfLE (show relSubHorn (tailChainSub L.obj σ) k ≤ relSub (tailChainSub L.obj σ)
        from fun _ _ hp ↦ hp.1) ≫ eRelFull.hom ≫ arrowCodBaseChangeMap L σ (𝟙 ⦋n + 2⦌) ≫ eArrFull.hom := by
    apply pullback.hom_ext
    · calc (eRelHorn.hom ≫ arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S ≫ eArrHorn.hom ≫ pbInc) ≫ pullback.fst _ _
          = eRelHorn.hom ≫ arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S ≫
              (eArrHornHom ≫ pullback.fst _ _) ≫ (SSet.horn.{u} (n + 2) k).ι := by
            simp only [Category.assoc, pbInc, pullback.lift_fst, eArrHorn]
        _ = eRelHorn.hom ≫ arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S ≫
              eArrHornFst ≫ (SSet.horn.{u} (n + 2) k).ι := by
            dsimp only [eArrHornHom]; rw [pullback.lift_fst]
        _ = _ := by
            simp only [Category.assoc, eArrFull, pullback.lift_fst, eRelFull, Iso.refl_hom, Category.id_comp]
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
            change ((arrowCodBaseChangeMap L σ (𝟙 ⦋n + 2⦌) ≫ pullback.fst _ _).app U) ⟨p.1, p.2.1⟩ = _
            dsimp only [arrowCodBaseChangeMap]; rw [pullback.lift_fst]; rfl
    · simp only [Category.assoc, pbInc, pullback.lift_snd, Category.comp_id, eArrHorn, eArrHornHom, eArrFull]
      rfl
  -- Translate `hsq` to functor quasicategories via `functorQCatRestriction` and finish by 2-out-of-3!
  have hTop : IsBicategoricalEquivalence
      (functorQCatRestriction (SSet.Subcomplex.homOfLE
        (show relSubHorn (tailChainSub L.obj σ) k ≤ relSub (tailChainSub L.obj σ)
          from fun _ _ hp ↦ hp.1)) Q) :=
    pre_innerAnodyne_isBicategoricalEquivalence _ Q
      (relSub_horn_mem_innerAnodyneExtensions k (Fin.lt_def.2 hk0) (Fin.lt_def.2 hkn)
        (tailChainSub L.obj σ))
  have hRight : IsBicategoricalEquivalence
      (functorQCatRestriction (arrowCodBaseChangeMap L σ (𝟙 ⦋n + 2⦌)) Q) :=
    internalHomPrecomp_isBicategoricalEquivalence
      (arrowCodBaseChange_isBicategoricalEquivalence L σ (𝟙 ⦋n + 2⦌)) Q
  have hLeft : IsBicategoricalEquivalence
      (functorQCatRestriction (arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S) Q) :=
    arrowCodBaseChangeFaceMap_internalHomPrecomp_isBicategoricalEquivalence L σ Q (n + 2) (𝟙 ⦋n + 2⦌) S
  have heArrFull : IsBicategoricalEquivalence (functorQCatRestriction eArrFull.hom Q) :=
    @functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ _ eArrFull.hom (Iso.isIso_hom eArrFull) Q
  have heArrHorn : IsBicategoricalEquivalence (functorQCatRestriction eArrHorn.hom Q) :=
    @functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ _ eArrHorn.hom (Iso.isIso_hom eArrHorn) Q
  have heRelHorn : IsBicategoricalEquivalence (functorQCatRestriction eRelHorn.hom Q) :=
    @functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ _ eRelHorn.hom (Iso.isIso_hom eRelHorn) Q
  have hres_eq : functorQCatRestriction pbInc Q ≫ functorQCatRestriction eArrHorn.hom Q ≫
      functorQCatRestriction (arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S) Q ≫
      functorQCatRestriction eRelHorn.hom Q =
      functorQCatRestriction eArrFull.hom Q ≫
      functorQCatRestriction (arrowCodBaseChangeMap L σ (𝟙 ⦋n + 2⦌)) Q ≫
      functorQCatRestriction (SSet.Subcomplex.homOfLE
        (show relSubHorn (tailChainSub L.obj σ) k ≤ relSub (tailChainSub L.obj σ)
          from fun _ _ hp ↦ hp.1)) Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre pbInc).app Q.obj ≫ (MonoidalClosed.pre eArrHorn.hom).app Q.obj ≫
        (MonoidalClosed.pre (arrowCodBaseChangeFaceMap L σ (𝟙 ⦋n + 2⦌) S)).app Q.obj ≫
        (MonoidalClosed.pre eRelHorn.hom).app Q.obj =
      (MonoidalClosed.pre eArrFull.hom).app Q.obj ≫
        (MonoidalClosed.pre (arrowCodBaseChangeMap L σ (𝟙 ⦋n + 2⦌))).app Q.obj ≫
        (MonoidalClosed.pre (SSet.Subcomplex.homOfLE _)).app Q.obj
    rw [pre_comp_app_eq, pre_comp_app_eq, pre_comp_app_eq, pre_comp_app_eq, pre_comp_app_eq]
    exact congrArg (fun φ ↦ (MonoidalClosed.pre φ).app Q.obj) (by simpa [eRelFull, Category.assoc] using hsq)
  exact IsBicategoricalEquivalence.of_comp_right
    (heArrHorn.comp (hLeft.comp heRelHorn))
    (hres_eq ▸ heArrFull.comp (hRight.comp hTop))

/-! ## Section 6: Opposite Duality and Inner-Horn Pullback Stability Along `qcatArrowDom` -/

private lemma qcatArrowDom_eq_internalHomEdgeEval₀ (L : SSet.QCat.{u}) :
    (qcatArrowDom L).hom = internalHomEdgeEval₀ L.obj := by
  have hpre : ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app L.obj) ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj =
      (EnrichedMappingCylinder.standardIntervalZero ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have h1 := congrArg (fun ψ ↦ ψ.app U (PUnit.unit, f)) hpre
  change ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app L.obj ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj).app U (PUnit.unit, f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, f)
  rw [h1]
  change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, f) = _
  rfl

private def ihomOpDoubleIso (A : SSet.{u}) (Q : SSet.QCat.{u}) :
    opQCat (functorQCat A (opQCat Q) (canonicalFunctorQuasicategory A (opQCat Q))) ≅
      functorQCat A.op Q (canonicalFunctorQuasicategory A.op Q) :=
  ObjectProperty.isoMk _
    (ihomOpIso A Q.obj.op ≪≫ (ihom A.op).mapIso (SSet.opFunctorCompOpFunctorIso.app Q.obj))

private lemma ihomOpDoubleIso_natural {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.QCat.{u}) :
    opQCatMap (functorQCatRestriction f (opQCat Q)) ≫ (ihomOpDoubleIso A Q).hom =
      (ihomOpDoubleIso B Q).hom ≫ functorQCatRestriction (SSet.opFunctor.map f) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change SSet.opFunctor.map (internalHomPrecomp f Q.obj.op) ≫
      ihomOpHom A Q.obj.op ≫ (ihom A.op).map (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom =
    (ihomOpHom B Q.obj.op ≫ (ihom B.op).map (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom) ≫
      internalHomPrecomp (SSet.opFunctor.map f) Q.obj
  rw [← Category.assoc, ihomOpHom_natural_left, Category.assoc, Category.assoc]
  dsimp only [internalHomPrecomp]
  exact congrArg (ihomOpHom B Q.obj.op ≫ ·)
    ((MonoidalClosed.pre (SSet.opFunctor.map f)).naturality
      (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom).symm

/-- **Main Theorem (Section 6 — Domain Inner-Horn Pullback Stability)**:
For any quasicategory `L`, inner horn `Λ[n + 2, k] ↪ Δ[n + 2]` (`0 < k < n + 2`), simplex
`σ : Δ[n + 2] ⟶ L.obj`, and quasicategory `Q`, pulling back `Λ[n + 2, k].ι` along
`(qcatArrowDom L).hom` induces a bicategorical equivalence on internal homs into `Q.obj`. -/
theorem qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 3))
    (hk0 : 0 < k.val) (hkn : k.val < n + 2)
    (σ : (Δ[n + 2] : SSet.{u}) ⟶ L.obj) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (functorQCatRestriction
        (pullback.map ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowDom L).hom
          σ (qcatArrowDom L).hom (SSet.horn.{u} (n + 2) k).ι (𝟙 (qcatArrow L).obj) (𝟙 L.obj)
          (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q) := by
  let eΔ : (Δ[n + 2] : SSet.{u}).op ≅ (Δ[n + 2] : SSet.{u}) := SSet.stdSimplex.opIso ⦋n + 2⦌
  let eH : ((SSet.horn.{u} (n + 2) k).op : SSet.{u}) ≅ SSet.horn.{u} (n + 2) k.rev := hornOpIso (n + 2) k
  let eL : L.obj.op.op ≅ L.obj := SSet.opFunctorCompOpFunctorIso.app L.obj
  let eA : ((qcatArrow (opQCat L)).obj).op ≅ (qcatArrow L).obj := arrowOpIso L.obj
  let σ_op : (Δ[n + 2] : SSet.{u}) ⟶ (opQCat L).obj := eΔ.inv ≫ SSet.opFunctor.map σ
  have hkrev0 : 0 < k.rev.val := by rw [Fin.val_rev]; omega
  have hkrevn : k.rev.val < n + 2 := by rw [Fin.val_rev]; omega
  let pbInc_op : pullback ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom ⟶
      pullback σ_op (qcatArrowCod (opQCat L)).hom :=
    pullback.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom
      σ_op (qcatArrowCod (opQCat L)).hom (SSet.horn.{u} (n + 2) k.rev).ι (𝟙 (qcatArrow (opQCat L)).obj)
      (𝟙 (opQCat L).obj) (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
  let pbInc : pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowDom L).hom ⟶
      pullback σ (qcatArrowDom L).hom :=
    pullback.map ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowDom L).hom
      σ (qcatArrowDom L).hom (SSet.horn.{u} (n + 2) k).ι (𝟙 (qcatArrow L).obj) (𝟙 L.obj)
      (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
  have hcod := qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
    (opQCat L) n k.rev hkrev0 hkrevn σ_op (opQCat Q)
  have hcod_op := isBicategoricalEquivalence_opQCatMap hcod
  -- Build isos `(pullback σ_op cod).op ≅ pullback σ dom` and `(pullback (horn ≫ σ_op) cod).op ≅ pullback (horn ≫ σ) dom`.
  let eΔop : (Δ[n + 2] : SSet.{u}).op ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.opFunctor.mapIso eΔ.symm ≪≫ SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})
  have hsq_σ : eΔop.hom ≫ σ = SSet.opFunctor.map σ_op ≫ eL.hom := by
    dsimp only [eΔop, σ_op, eL]
    rw [Functor.map_comp, Iso.trans_hom, Category.assoc]
    exact congrArg (SSet.opFunctor.map eΔ.inv ≫ ·)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality σ).symm
  have hsq_arr : eA.hom ≫ (qcatArrowDom L).hom =
      SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom ≫ eL.hom := by
    rw [qcatArrowDom_eq_internalHomEdgeEval₀, qcatArrowCod_eq_internalHomEdgeEval₁]
    exact arrowOpIso_hom_comp_eval₀ L.obj
  let eHop : (SSet.horn.{u} (n + 2) k.rev : SSet.{u}).op ≅ (SSet.horn.{u} (n + 2) k : SSet.{u}) :=
    SSet.opFunctor.mapIso eH.symm ≪≫ SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})
  have hsq_horn : eHop.hom ≫ (SSet.horn.{u} (n + 2) k).ι =
      SSet.opFunctor.map (SSet.horn.{u} (n + 2) k.rev).ι ≫ eΔop.hom := by
    dsimp only [eHop, eΔop]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc]
    calc (SSet.opFunctor.mapIso eH.symm).hom ≫ (SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})).hom ≫
            (SSet.horn.{u} (n + 2) k).ι
        = SSet.opFunctor.map eH.inv ≫ ((SSet.opFunctor ⋙ SSet.opFunctor).map (SSet.horn.{u} (n + 2) k).ι ≫
            (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom) := by
          exact congrArg (SSet.opFunctor.map eH.inv ≫ ·)
            (SSet.opFunctorCompOpFunctorIso.hom.naturality (SSet.horn.{u} (n + 2) k).ι).symm
      _ = (SSet.opFunctor.map eH.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map (SSet.horn.{u} (n + 2) k).ι)) ≫
            (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom := (Category.assoc _ _ _).symm
      _ = SSet.opFunctor.map (eH.inv ≫ SSet.opFunctor.map (SSet.horn.{u} (n + 2) k).ι) ≫
            (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom := by rw [← Functor.map_comp]
      _ = SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ eΔ.inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom := by
          exact congrArg (· ≫ (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom)
            (congrArg SSet.opFunctor.map (hornOpIso_inv_comp_inclusion (n + 2) k))
      _ = (SSet.opFunctor.map (SSet.horn.{u} (n + 2) k.rev).ι ≫ SSet.opFunctor.map eΔ.inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom := by rw [Functor.map_comp]
      _ = SSet.opFunctor.map (SSet.horn.{u} (n + 2) k.rev).ι ≫
            (SSet.opFunctor.mapIso eΔ.symm).hom ≫ (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom :=
          Category.assoc _ _ _
  have hsq_hσ : eHop.hom ≫ ((SSet.horn.{u} (n + 2) k).ι ≫ σ) =
      SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) ≫ eL.hom := by
    rw [← Category.assoc, hsq_horn, Category.assoc, hsq_σ, ← Category.assoc, ← Functor.map_comp]
  have hsq_σ_inv : eΔop.inv ≫ SSet.opFunctor.map σ_op = σ ≫ eL.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq_σ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsq_arr_inv : eA.inv ≫ SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom =
      (qcatArrowDom L).hom ≫ eL.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq_arr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsq_hσ_inv : eHop.inv ≫ SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) =
      ((SSet.horn.{u} (n + 2) k).ι ≫ σ) ≫ eL.inv := by
    rw [Iso.inv_comp_eq]
    calc SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op)
        = (SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) ≫ eL.hom) ≫ eL.inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (eHop.hom ≫ ((SSet.horn.{u} (n + 2) k).ι ≫ σ)) ≫ eL.inv := by rw [← hsq_hσ]
      _ = eHop.hom ≫ ((SSet.horn.{u} (n + 2) k).ι ≫ σ) ≫ eL.inv := Category.assoc _ _ _
  let pbOpFull : IsPullback
      (SSet.opFunctor.map (pullback.fst σ_op (qcatArrowCod (opQCat L)).hom))
      (SSet.opFunctor.map (pullback.snd σ_op (qcatArrowCod (opQCat L)).hom))
      (SSet.opFunctor.map σ_op)
      (SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom) :=
    (IsPullback.of_hasPullback σ_op (qcatArrowCod (opQCat L)).hom).map SSet.opFunctor
  let pbOpHorn : IsPullback
      (SSet.opFunctor.map (pullback.fst ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom))
      (SSet.opFunctor.map (pullback.snd ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom))
      (SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op))
      (SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom) :=
    (IsPullback.of_hasPullback ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op)
      (qcatArrowCod (opQCat L)).hom).map SSet.opFunctor
  let eFull : (pullback σ_op (qcatArrowCod (opQCat L)).hom).op ≅
      pullback σ (qcatArrowDom L).hom :=
    { hom := pullback.lift
        (SSet.opFunctor.map (pullback.fst _ _) ≫ eΔop.hom)
        (SSet.opFunctor.map (pullback.snd _ _) ≫ eA.hom)
        (by rw [Category.assoc, hsq_σ, Category.assoc, hsq_arr, ← Category.assoc, pbOpFull.w, Category.assoc])
      inv := pbOpFull.lift
        (pullback.fst _ _ ≫ eΔop.inv)
        (pullback.snd _ _ ≫ eA.inv)
        (by
          rw [Category.assoc, Category.assoc, hsq_σ_inv, hsq_arr_inv,
            ← Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by
        apply pbOpFull.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp }
  let eHorn : (pullback ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom).op ≅
      pullback ((SSet.horn.{u} (n + 2) k).ι ≫ σ) (qcatArrowDom L).hom :=
    { hom := pullback.lift
        (SSet.opFunctor.map (pullback.fst _ _) ≫ eHop.hom)
        (SSet.opFunctor.map (pullback.snd _ _) ≫ eA.hom)
        (by
          calc (SSet.opFunctor.map (pullback.fst ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) (qcatArrowCod (opQCat L)).hom) ≫ eHop.hom) ≫
                ((SSet.horn.{u} (n + 2) k).ι ≫ σ)
              = SSet.opFunctor.map (pullback.fst _ _) ≫ (eHop.hom ≫ ((SSet.horn.{u} (n + 2) k).ι ≫ σ)) := Category.assoc _ _ _
            _ = SSet.opFunctor.map (pullback.fst _ _) ≫ (SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op) ≫ eL.hom) := by rw [hsq_hσ]
            _ = (SSet.opFunctor.map (pullback.fst _ _) ≫ SSet.opFunctor.map ((SSet.horn.{u} (n + 2) k.rev).ι ≫ σ_op)) ≫ eL.hom := (Category.assoc _ _ _).symm
            _ = (SSet.opFunctor.map (pullback.snd _ _) ≫ SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom) ≫ eL.hom := by rw [pbOpHorn.w]
            _ = SSet.opFunctor.map (pullback.snd _ _) ≫ (SSet.opFunctor.map (qcatArrowCod (opQCat L)).hom ≫ eL.hom) := Category.assoc _ _ _
            _ = SSet.opFunctor.map (pullback.snd _ _) ≫ (eA.hom ≫ (qcatArrowDom L).hom) := by rw [← hsq_arr]
            _ = (SSet.opFunctor.map (pullback.snd _ _) ≫ eA.hom) ≫ (qcatArrowDom L).hom := (Category.assoc _ _ _).symm)
      inv := pbOpHorn.lift
        (pullback.fst _ _ ≫ eHop.inv)
        (pullback.snd _ _ ≫ eA.inv)
        (by
          rw [Category.assoc, Category.assoc, hsq_hσ_inv, hsq_arr_inv,
            ← Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by
        apply pbOpHorn.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp }
  have hcomm : eHorn.hom ≫ pbInc = SSet.opFunctor.map pbInc_op ≫ eFull.hom := by
    apply pullback.hom_ext
    · dsimp only [eHorn, eFull]
      calc (eHorn.hom ≫ pbInc) ≫ pullback.fst σ (qcatArrowDom L).hom
          = eHorn.hom ≫ (pbInc ≫ pullback.fst σ (qcatArrowDom L).hom) := Category.assoc _ _ _
        _ = eHorn.hom ≫ (pullback.fst _ _ ≫ (SSet.horn.{u} (n + 2) k).ι) := by
          dsimp only [pbInc]; rw [pullback.lift_fst]
        _ = (eHorn.hom ≫ pullback.fst _ _) ≫ (SSet.horn.{u} (n + 2) k).ι := (Category.assoc _ _ _).symm
        _ = (SSet.opFunctor.map (pullback.fst _ _) ≫ eHop.hom) ≫ (SSet.horn.{u} (n + 2) k).ι := by
          dsimp only [eHorn]; rw [pullback.lift_fst]
        _ = SSet.opFunctor.map (pullback.fst _ _) ≫ (eHop.hom ≫ (SSet.horn.{u} (n + 2) k).ι) :=
          Category.assoc _ _ _
        _ = SSet.opFunctor.map (pullback.fst _ _) ≫ (SSet.opFunctor.map (SSet.horn.{u} (n + 2) k.rev).ι ≫ eΔop.hom) := by
          rw [hsq_horn]
        _ = (SSet.opFunctor.map (pullback.fst _ _) ≫ SSet.opFunctor.map (SSet.horn.{u} (n + 2) k.rev).ι) ≫ eΔop.hom :=
          (Category.assoc _ _ _).symm
        _ = SSet.opFunctor.map (pullback.fst _ _ ≫ (SSet.horn.{u} (n + 2) k.rev).ι) ≫ eΔop.hom := by
          rw [← Functor.map_comp]
        _ = SSet.opFunctor.map (pbInc_op ≫ pullback.fst σ_op (qcatArrowCod (opQCat L)).hom) ≫ eΔop.hom := by
          dsimp only [pbInc_op]; rw [pullback.lift_fst]
        _ = (SSet.opFunctor.map pbInc_op ≫ SSet.opFunctor.map (pullback.fst σ_op (qcatArrowCod (opQCat L)).hom)) ≫ eΔop.hom := by
          rw [Functor.map_comp]
        _ = SSet.opFunctor.map pbInc_op ≫ (SSet.opFunctor.map (pullback.fst σ_op (qcatArrowCod (opQCat L)).hom) ≫ eΔop.hom) :=
          Category.assoc _ _ _
        _ = SSet.opFunctor.map pbInc_op ≫ (eFull.hom ≫ pullback.fst σ (qcatArrowDom L).hom) := by
          dsimp only [eFull]; rw [pullback.lift_fst]
        _ = (SSet.opFunctor.map pbInc_op ≫ eFull.hom) ≫ pullback.fst σ (qcatArrowDom L).hom :=
          (Category.assoc _ _ _).symm
    · dsimp only [eHorn, eFull]
      calc (eHorn.hom ≫ pbInc) ≫ pullback.snd σ (qcatArrowDom L).hom
          = eHorn.hom ≫ (pbInc ≫ pullback.snd σ (qcatArrowDom L).hom) := Category.assoc _ _ _
        _ = eHorn.hom ≫ pullback.snd _ _ := by rw [pullback.lift_snd, Category.comp_id]
        _ = SSet.opFunctor.map (pullback.snd _ _) ≫ eA.hom := pullback.lift_snd _ _ _
        _ = SSet.opFunctor.map (pbInc_op ≫ pullback.snd σ_op (qcatArrowCod (opQCat L)).hom) ≫ eA.hom := by
          rw [pullback.lift_snd, Category.comp_id]
        _ = (SSet.opFunctor.map pbInc_op ≫ SSet.opFunctor.map (pullback.snd σ_op (qcatArrowCod (opQCat L)).hom)) ≫ eA.hom := by
          rw [Functor.map_comp]
        _ = SSet.opFunctor.map pbInc_op ≫ (SSet.opFunctor.map (pullback.snd σ_op (qcatArrowCod (opQCat L)).hom) ≫ eA.hom) :=
          Category.assoc _ _ _
        _ = SSet.opFunctor.map pbInc_op ≫ (eFull.hom ≫ pullback.snd σ (qcatArrowDom L).hom) := by
          rw [pullback.lift_snd]
        _ = (SSet.opFunctor.map pbInc_op ≫ eFull.hom) ≫ pullback.snd σ (qcatArrowDom L).hom :=
          (Category.assoc _ _ _).symm
  -- Transport `hcod_op` through `ihomOpDoubleIso`, `eFull`, and `eHorn`!
  have hrest_op : IsBicategoricalEquivalence (functorQCatRestriction (SSet.opFunctor.map pbInc_op) Q) := by
    have heq : functorQCatRestriction (SSet.opFunctor.map pbInc_op) Q =
        (ihomOpDoubleIso _ Q).inv ≫ opQCatMap (functorQCatRestriction pbInc_op (opQCat Q)) ≫
          (ihomOpDoubleIso _ Q).hom := by
      exact (Iso.eq_inv_comp (ihomOpDoubleIso _ Q)).2 (ihomOpDoubleIso_natural pbInc_op Q).symm
    rw [heq]
    exact (isBicategoricalEquivalence_of_qcatIso (ihomOpDoubleIso _ Q).symm).comp
      (hcod_op.comp (isBicategoricalEquivalence_of_qcatIso (ihomOpDoubleIso _ Q)))
  have hres_eq : functorQCatRestriction pbInc Q ≫ functorQCatRestriction eHorn.hom Q =
      functorQCatRestriction eFull.hom Q ≫ functorQCatRestriction (SSet.opFunctor.map pbInc_op) Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre pbInc).app Q.obj ≫ (MonoidalClosed.pre eHorn.hom).app Q.obj =
      (MonoidalClosed.pre eFull.hom).app Q.obj ≫ (MonoidalClosed.pre (SSet.opFunctor.map pbInc_op)).app Q.obj
    rw [pre_comp_app_eq, pre_comp_app_eq, hcomm]
  exact IsBicategoricalEquivalence.of_comp_right
    (@functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ _ eHorn.hom (Iso.isIso_hom eHorn) Q)
    (hres_eq ▸ (@functorQCatRestriction_isBicategoricalEquivalence_of_isIso _ _ eFull.hom (Iso.isIso_hom eFull) Q).comp hrest_op)

end Infinity
end LeanLCAExactChallenge
