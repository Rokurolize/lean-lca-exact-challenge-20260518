/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.InnerAnodyneMapping
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationTransfer
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.QCatArrowLocalizationBridge
import LeanLCAExactChallenge.Infinity.QCatFiberwisePStarProdEquiv
import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.SimplicialOppositeHorns

/-!
# Flatness of CoCartesian and Cartesian Fibrations (`pStarProdProj` Inner Fibration)

We prove that every coCartesian fibration `p : E ⟶ B` (an inner fibration admitting
`p`-coCartesian lifts for all edges of `B`) is flat in the Joyal model structure: for any
quasicategory `Q : SSet.QCat.{u}`, the pushforward projection
`pStarProdProj p Q.obj : pStarProd p Q.obj ⟶ B` is an `SSet.InnerFibration`.
By `SSet.opFunctor` duality, the same holds for every Cartesian fibration `p : E ⟶ B`.

The proof reduces via `pStarProdProj_innerFibration_of_simplex_horn_pullback` to showing that for
any coCartesian fibration `q : E' ⟶ Δ[m]` and inner horn `Λ[m, k] ↪ Δ[m]` (`0 < k < m`), the
restriction `Fun(E', Q) ⟶ Fun(E'|_{Λ[m, k]}, Q)` is a bicategorical equivalence. Setting
`M := relSub (lowerFiberSub q) ≅ E' ×_{Δ[m]} Arrow(Δ[m])` with vertical-coCartesian marking
`W_rel`, we construct a simplicial coCartesian pushforward homotopy `H : M ⊗ Δ[1] ⟶ E'` inducing
a deformation retract `(δ, r, K_hom)` over `Δ[m]` that restricts to `Λ[m, k]` and exhibits both
`Fun^{W_rel}(M, Q) ⟶ Fun(E', Q)` and `Fun^{W_rel}(M|_{Λ[m, k]}, Q) ⟶ Fun(E'|_{Λ[m, k]}, Q)` as
bicategorical equivalences. Since `M|_{Λ[m, k]} ↪ M` is inner anodyne and contains all edges of
`W_rel`, `Fun^{W_rel}(M, Q) ⟶ Fun^{W_rel}(M|_{Λ[m, k]}, Q)` is a trivial Kan fibration, closing
the square by 2-out-of-3.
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
open CoherentNerveMappingComparison
open FiberwisePStarProd
open MarkedCartesianLifts

/-! ## Section 1: Relative Subcomplex `relSub` and Inner-Anodyne Stability -/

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

/-! ## Section 2: CoCartesian Pushforward Deformation Retract on `relSub (lowerFiberSub q)` -/

private lemma stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) := by
  let e := (SSet.stdSimplex.isoNerve.{u} d).symm
  refine ⟨fun n i σ₀ h₀ hₙ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
  exact ⟨τ ≫ e.hom, by rw [← Category.assoc, ← hτ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- Over a standard simplex `Δ[m]`, every degenerate edge of an inner fibration `q : E' ⟶ Δ[m]`
is `q`-coCartesian (because any left-horn filler in the quasicategory `E'` automatically commutes
over the thin simplex `Δ[m]`). -/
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
  let vt : (Δ[n + 2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t)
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

/-- The `j`-th shuffle simplex `Δ[d + 1] ⟶ Δ[d] ⊗ Δ[1]` (`0 ≤ j ≤ d`), sending `t ≤ j` to
`(t, 0)` and `t > j` to `(t - 1, 1)`. -/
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
    naturality := fun U V φ ↦ by
      apply ConcreteCategory.hom_ext; intro s
      exact Prod.ext (by rfl) (by rfl) }

/-- The subcomplex `(Δ[d] ⊗ {0}) ∪ (∂Δ[d] ⊗ Δ[1]) ⊆ Δ[d] ⊗ Δ[1]`. -/
private def prismBaseSub (d : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1 ∈ (SSet.boundary.{u} d).obj U }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hb
    · left; intro t
      exact h0 (φ.unop.toOrderHom t)
    · right; exact (SSet.boundary.{u} d).map φ hb

/-- Filtration of `Δ[d] ⊗ Δ[1]` starting at `prismBaseSub d` (`r = 0`) and attaching the shuffles
`prismShuffle d j` in descending order `j = d, d - 1, ..., 0`. -/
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

/-- For `d ≥ 1` and an inner fibration `q : E' ⟶ B`, any lifting problem for
`(Δ[d] ⊗ {0}) ∪ (∂Δ[d] ⊗ Δ[1]) ↪ Δ[d] ⊗ Δ[1]` whose `{0} ⊗ Δ[1]` edge is `q`-coCartesian admits
a diagonal filler `Δ[d] ⊗ Δ[1] ⟶ E'` over `B`. -/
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
          · apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
            change (prismShuffleFst d 0 (sFun t)).val =
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [prismShuffleFst, sFun]
            simp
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
          · apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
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
  -- Build lifts inductively on `r = 0, 1, ..., d + 1`.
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
              dsimp only [prismShuffleFst, inc01]
              fin_cases t <;> simp [hjval]
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleSnd (d' + 1) j (inc01.toOrderHom t)).val = t.val
              dsimp only [prismShuffleSnd, inc01]
              fin_cases t <;> simp [hjval]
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
  · rw [← Category.assoc]
    exact hLtop_u
  · rw [Category.assoc, hLtop_v]
    rfl

/-- Evaluating `SSet.yonedaEquiv.symm y : Δ[d] ⟶ X` on a simplex `s : Δ[d].obj U` is simply
`X.map (SSet.stdSimplex.objEquiv s).op y`. -/
private lemma yonedaEquiv_symm_app {X : SSet.{u}} {d : ℕ} (y : X _⦋d⦌)
    {U : SimplexCategoryᵒᵖ} (s : (Δ[d] : SSet.{u}).obj U) :
    (SSet.yonedaEquiv.symm y).app U s = X.map (SSet.stdSimplex.objEquiv s).op y := by
  rfl

/-- Lower-fiber subcomplex `lowerFiberSub q i ⊆ E'` for `q : E' ⟶ Δ[m]`: simplices whose
projection to `Δ[m]` has all vertices `≤ i`. -/
private def lowerFiberSub {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    (i : Fin (m + 1)) : SSet.Subcomplex E' where
  obj U :=
    { σ : E'.obj U |
      ∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv (q.app U σ)).toOrderHom t ≤ i }
  map {_U _V} φ _σ hσ t := by
    have hnat : q.app _V (E'.map φ _σ) = (Δ[m] : SSet.{u}).map φ (q.app _U _σ) :=
      NatTrans.naturality_apply q φ _σ
    rw [hnat]
    exact hσ (φ.unop.toOrderHom t)

private lemma mem_relSub_lowerFiberSub_iff {m : ℕ} {E' : SSet.{u}}
    (q : E' ⟶ (Δ[m] : SSet.{u})) {U : SimplexCategoryᵒᵖ}
    (p : ((Δ[m] : SSet.{u}) ⊗ E').obj U) :
    p ∈ (relSub (lowerFiberSub q)).obj U ↔
      ∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv (q.app U p.2)).toOrderHom t ≤
          (SSet.stdSimplex.objEquiv p.1).toOrderHom t := by
  constructor
  · intro hp t
    let φ : U ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ U.unop t).op
    have hmem := hp ((SSet.stdSimplex.objEquiv p.1).toOrderHom t) φ (fun s ↦ le_rfl)
    have hnat : q.app (op ⦋0⦌) (E'.map φ p.2) = (Δ[m] : SSet.{u}).map φ (q.app U p.2) :=
      NatTrans.naturality_apply q φ p.2
    have h0 := hmem 0
    rw [hnat] at h0
    exact h0
  · intro hp i V φ hφ t
    have hnat : q.app V (E'.map φ p.2) = (Δ[m] : SSet.{u}).map φ (q.app U p.2) :=
      NatTrans.naturality_apply q φ p.2
    rw [hnat]
    exact le_trans (hp (φ.unop.toOrderHom t)) (hφ t)

/-- Diagonal inclusion `δ : E' ⟶ relSub (lowerFiberSub q)` sending `σ ↦ (q(σ), σ)`. -/
private def diagToRelSub {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) :
    E' ⟶ (relSub (lowerFiberSub q) : SSet.{u}) where
  app U := TypeCat.ofHom fun σ ↦
    ⟨(q.app U σ, σ), (mem_relSub_lowerFiberSub_iff q (q.app U σ, σ)).2 (fun _ ↦ le_rfl)⟩
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
    change (q.app V (E'.map φ σ), E'.map φ σ) =
      ((Δ[m] : SSet.{u}).map φ (q.app U σ), E'.map φ σ)
    exact Prod.ext (NatTrans.naturality_apply q φ σ) rfl

/-- The base homotopy `projH : relSub (lowerFiberSub q) ⊗ Δ[1] ⟶ Δ[m]` interpolating from
`q(σ)` at `0` to `α` at `1`. -/
private def projH {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) :
    (relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun t ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
              (SSet.stdSimplex.objEquiv (q.app U p.1.1.2)).toOrderHom t
            else
              (SSet.stdSimplex.objEquiv p.1.1.1).toOrderHom t,
          fun a b hab ↦ by
            dsimp only
            have hle := (mem_relSub_lowerFiberSub_iff q p.1.1).1 p.1.2
            have hq := (SSet.stdSimplex.objEquiv (q.app U p.1.1.2)).toOrderHom.monotone hab
            have ha1 := (SSet.stdSimplex.objEquiv p.1.1.1).toOrderHom.monotone hab
            have hε := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
            split_ifs with ha hb hb
            · exact hq
            · exact le_trans hq (hle b)
            · exfalso; apply ha; apply Fin.ext
              have : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≤
                  ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).val := hε
              rw [hb] at this; exact Nat.eq_zero_of_le_zero this
            · exact ha1⟩)
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro t
    have hnat : q.app V (E'.map φ p.1.1.2) = (Δ[m] : SSet.{u}).map φ (q.app U p.1.1.2) :=
      NatTrans.naturality_apply q φ p.1.1.2
    change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2)).toOrderHom t = 0 then
        (SSet.stdSimplex.objEquiv (q.app V (E'.map φ p.1.1.2))).toOrderHom t
      else (SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map φ p.1.1.1)).toOrderHom t) =
      (if (SSet.stdSimplex.objEquiv p.2).toOrderHom (φ.unop.toOrderHom t) = 0 then
        (SSet.stdSimplex.objEquiv (q.app U p.1.1.2)).toOrderHom (φ.unop.toOrderHom t)
      else (SSet.stdSimplex.objEquiv p.1.1.1).toOrderHom (φ.unop.toOrderHom t))
    rw [hnat]; rfl

/-- Skeletal filtration `skM d ⊆ relSub (lowerFiberSub q) ⊗ Δ[1]` used in the coCartesian
pushforward homotopy construction. -/
private def pushforwardSkM {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) (d : ℕ) :
    SSet.Subcomplex ((relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1.1.1 = q.app U p.1.1.2 ∨
      ∃ (r : ℕ) (_ : r < d) (f : U.unop ⟶ ⦋r⦌) (y : (relSub (lowerFiberSub q) : SSet.{u}) _⦋r⦌),
        p.1 = (relSub (lowerFiberSub q) : SSet.{u}).map f.op y }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hdiag | ⟨r, hr, f, y, hy⟩
    · exact Or.inl fun t ↦ h0 (φ.unop.toOrderHom t)
    · refine Or.inr (Or.inl ?_)
      change (Δ[m] : SSet.{u}).map φ _p.1.1.1 = q.app _V (E'.map φ _p.1.1.2)
      rw [hdiag]
      exact (NatTrans.naturality_apply q φ _p.1.1.2).symm
    · refine Or.inr (Or.inr ⟨r, hr, φ.unop ≫ f, y, ?_⟩)
      change (relSub (lowerFiberSub q) : SSet.{u}).map φ _p.1 = _
      rw [hy, sset_map_comp_apply]; rfl

private lemma pushforwardSkM_mono {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) (d : ℕ) :
    pushforwardSkM q d ≤ pushforwardSkM q (d + 1) := fun _ _ hp ↦
  hp.imp id (fun h ↦ h.imp id (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_succ_of_lt hr, f, y, hy⟩))

private lemma pushforward_nondeg_lt {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    {a d : ℕ} (x : (relSub (lowerFiberSub q) : SSet.{u}) _⦋a⦌)
    (hx : ∃ (r : ℕ) (_ : r < d) (f : ⦋a⦌ ⟶ ⦋r⦌)
      (y : (relSub (lowerFiberSub q) : SSet.{u}) _⦋r⦌),
      x = (relSub (lowerFiberSub q) : SSet.{u}).map f.op y)
    {r' : ℕ} (f' : ⦋a⦌ ⟶ ⦋r'⦌) [Epi f']
    (y' : (relSub (lowerFiberSub q) : SSet.{u}).nonDegenerate r')
    (hy' : x = (relSub (lowerFiberSub q) : SSet.{u}).map f'.op y'.1) : r' < d := by
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  rcases hx with ⟨r, hr, f, y, rfl⟩
  obtain ⟨c, hc_le, e, he_epi, m_f, rfl, _⟩ := simplex_epi_factor f
  have : Epi e := he_epi
  obtain ⟨r'', g, hg_epi, z, hz⟩ := M.exists_nonDegenerate (M.map m_f.op y)
  have : Epi g := hg_epi
  have hle_c : r'' ≤ c := by
    have hsurj := SimplexCategory.epi_iff_surjective.1 hg_epi
    have hcard := Fintype.card_le_of_surjective g.toOrderHom hsurj
    simp only [Fintype.card_fin] at hcard; omega
  have hx_eq : M.map (e ≫ m_f).op y = M.map (e ≫ g).op z.1 := by
    have h1 : M.map (e ≫ m_f).op y = M.map e.op (M.map m_f.op y) := by simp
    have h2 : M.map (e ≫ g).op z.1 = M.map e.op (M.map g.op z.1) := by simp
    rw [h1, hz, h2]
  have heq : r' = r'' :=
    M.unique_nonDegenerate_dim (M.map (e ≫ m_f).op y) f' y' hy' (e ≫ g) z hx_eq
  omega

/-- A lift on stage `d` of the skeletal filtration `pushforwardSkM q d`. -/
private abbrev PushforwardLiftAt {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) (d : ℕ) :=
  { L : (pushforwardSkM q d : SSet.{u}) ⟶ E' //
    L ≫ q = (pushforwardSkM q d).ι ≫ projH q ∧
    (∀ {U : SimplexCategoryᵒᵖ} (p : (relSub (lowerFiberSub q) : SSet.{u}).obj U),
      L.app U ⟨(p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        Or.inl (fun _ ↦ rfl)⟩ = p.1.2) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (σ : E'.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
      L.app U ⟨((diagToRelSub q).app U σ, ε), Or.inr (Or.inl rfl)⟩ = σ) }

/-- The base edge `q(v.2) → v.1` in `Δ[m]` associated to a vertex `v` of `relSub (lowerFiberSub q)`. -/
private def pushforwardEdgeOfVertex {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    (v : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌) : (Δ[m] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun t ↦ if t = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v.1.2)).toOrderHom 0
        else (SSet.stdSimplex.objEquiv v.1.1).toOrderHom 0,
        fun a b hab ↦ by
          have hle := (mem_relSub_lowerFiberSub_iff q v.1).1 v.2 0
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · exact hle
          · exact absurd hab (by decide)
          · exact le_rfl⟩)

private lemma exists_pushforward_L1 {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    (chosenCoCart : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌ → E' _⦋1⦌)
    (hchosen_q : ∀ v, q.app (op ⦋1⦌) (chosenCoCart v) = pushforwardEdgeOfVertex q v)
    (hchosen_src : ∀ v, E'.δ 1 (chosenCoCart v) = v.1.2)
    (hchosen_diag : ∀ v, v.1.1 = q.app (op ⦋0⦌) v.1.2 → chosenCoCart v = E'.σ (0 : Fin 1) v.1.2) :
    ∃ L1 : PushforwardLiftAt q 1, ∀ (v : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌),
      L1.1.app (op ⦋1⦌)
        ⟨((relSub (lowerFiberSub q) : SSet.{u}).σ (0 : Fin 1) v,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
         Or.inr (Or.inr ⟨0, Nat.zero_lt_one, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
        chosenCoCart v := by
  classical
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  have hL1_const : ∀ {U : SimplexCategoryᵒᵖ} (p : M.obj U) (f : U.unop ⟶ ⦋0⦌) (y : M _⦋0⦌),
      p = M.map f.op y → y = M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p := by
    intro U p f y hp
    rw [hp]
    have hid : SimplexCategory.const ⦋0⦌ U.unop 0 ≫ f = 𝟙 ⦋0⦌ := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [sset_map_comp_apply]
    change y = M.map (SimplexCategory.const ⦋0⦌ U.unop 0 ≫ f).op y
    rw [hid, op_id, M.map_id]; rfl
  let L1 : PushforwardLiftAt q 1 :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦
         if hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : M _⦋0⦌), p.1.1 = M.map f.op y then
           E'.map (SSet.stdSimplex.objEquiv p.1.2).op
             (chosenCoCart (M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1))
         else
           p.1.1.1.2
       naturality := fun U V φ ↦ by
         apply ConcreteCategory.hom_ext; intro p
         change (if hp' : ∃ (f : V.unop ⟶ ⦋0⦌) (y : M _⦋0⦌), M.map φ p.1.1 = M.map f.op y then
             E'.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).op
               (chosenCoCart (M.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (M.map φ p.1.1)))
           else E'.map φ p.1.1.1.2) =
           E'.map φ (if hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : M _⦋0⦌), p.1.1 = M.map f.op y then
             E'.map (SSet.stdSimplex.objEquiv p.1.2).op
               (chosenCoCart (M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1))
           else p.1.1.1.2)
         by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : M _⦋0⦌), p.1.1 = M.map f.op y
         · have ⟨f, y, hy⟩ := hp
           have hp' : ∃ (f' : V.unop ⟶ ⦋0⦌) (y' : M _⦋0⦌),
               M.map φ p.1.1 = M.map f'.op y' := ⟨φ.unop ≫ f, y, by rw [hy]; simp⟩
           have hv_eq : M.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (M.map φ p.1.1) =
               M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1 := by
             have h1 := hL1_const (M.map φ p.1.1) (φ.unop ≫ f) y (by rw [hy]; simp)
             have h2 := hL1_const p.1.1 f y hy
             exact h1.symm.trans h2
           simp only [hp', hp, ↓reduceDIte, hv_eq]
           rw [sset_map_comp_apply]; rfl
         · by_cases hp' : ∃ (f' : V.unop ⟶ ⦋0⦌) (y' : M _⦋0⦌),
               M.map φ p.1.1 = M.map f'.op y'
           · have ⟨f', y', hy'⟩ := hp'
             have hnot : ¬ (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : M _⦋r⦌),
                 p.1.1 = M.map f.op y) := by
               rintro ⟨r, hr, f, y, hy⟩
               obtain rfl : r = 0 := by omega
               exact hp ⟨f, y, hy⟩
             rcases p.2 with h0 | hdiag | h1
             · simp only [hp', hp, ↓reduceDIte]
               let v0 := M.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (M.map φ p.1.1)
               have hv0_eq : M.map φ p.1.1 = M.map f'.op v0 := by
                 have h1 := hL1_const (M.map φ p.1.1) f' y' hy'
                 dsimp only [v0]; rw [← h1]; exact hy'
               have hε0 : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) =
                   f' ≫ SimplexCategory.δ (1 : Fin 2) := by
                 ext t
                 change ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom (φ.unop.toOrderHom t)).val =
                   ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (f'.toOrderHom t)).val
                 rw [h0 (φ.unop.toOrderHom t), Fin.eq_zero (f'.toOrderHom t)]; rfl
               rw [hε0]
               rw [op_comp, E'.map_comp, ConcreteCategory.comp_apply]
               change E'.map f'.op (E'.δ 1 (chosenCoCart v0)) = _
               rw [hchosen_src v0]
               exact (congrArg (fun x : M.obj V ↦ x.1.2) hv0_eq).symm
             · simp only [hp', hp, ↓reduceDIte]
               let v0 := M.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (M.map φ p.1.1)
               have hv0_eq : M.map φ p.1.1 = M.map f'.op v0 := by
                 have h1 := hL1_const (M.map φ p.1.1) f' y' hy'
                 dsimp only [v0]; rw [← h1]; exact hy'
               have hv0_diag : v0.1.1 = q.app (op ⦋0⦌) v0.1.2 := by
                 dsimp only [v0]
                 change (Δ[m] : SSet.{u}).map _ ((Δ[m] : SSet.{u}).map φ p.1.1.1.1) =
                   q.app (op ⦋0⦌) (E'.map _ (E'.map φ p.1.1.1.2))
                 rw [hdiag]
                 rw [← NatTrans.naturality_apply q φ p.1.1.1.2,
                     ← NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ V.unop 0).op
                       (E'.map φ p.1.1.1.2)]
               have hch : chosenCoCart v0 = E'.σ (0 : Fin 1) v0.1.2 := hchosen_diag v0 hv0_diag
               rw [hch]
               have hσ_eq : E'.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).op
                   (E'.σ (0 : Fin 1) v0.1.2) =
                   E'.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) ≫
                     SimplexCategory.σ (0 : Fin 1)).op v0.1.2 := by
                 rw [op_comp, E'.map_comp, ConcreteCategory.comp_apply]; rfl
               rw [hσ_eq]
               have hcomp : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) ≫
                   SimplexCategory.σ (0 : Fin 1) = f' := by
                 ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
               rw [hcomp]
               exact (congrArg (fun x : M.obj V ↦ x.1.2) hv0_eq).symm
             · exact absurd h1 hnot
           · simp only [hp', hp, ↓reduceDIte] },
     by
       apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
       change q.app U (if hp : _ then _ else _) = (projH q).app U p.1
       by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : M _⦋0⦌), p.1.1 = M.map f.op y
       · have ⟨f, y, hy⟩ := hp
         let v0 := M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1
         have hv0_eq : p.1.1 = M.map f.op v0 := by
           have h1 := hL1_const p.1.1 f y hy
           dsimp only [v0]; rw [← h1]; exact hy
         simp only [hp, ↓reduceDIte]
         rw [NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart v0),
             hchosen_q v0]
         apply SSet.stdSimplex.ext; intro t
         have h1 : (SSet.stdSimplex.objEquiv p.1.1.1.1).toOrderHom t =
             (SSet.stdSimplex.objEquiv v0.1.1).toOrderHom 0 := by
           have hp1 : p.1.1.1.1 = (Δ[m] : SSet.{u}).map f.op v0.1.1 :=
             congrArg (fun x : M.obj U ↦ x.1.1) hv0_eq
           rw [hp1]
           change (SSet.stdSimplex.objEquiv v0.1.1).toOrderHom (f.toOrderHom t) = _
           rw [Fin.eq_zero (f.toOrderHom t)]
         have h2 : (SSet.stdSimplex.objEquiv (q.app U p.1.1.1.2)).toOrderHom t =
             (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v0.1.2)).toOrderHom 0 := by
           have hp2 : p.1.1.1.2 = E'.map f.op v0.1.2 := congrArg (fun x : M.obj U ↦ x.1.2) hv0_eq
           rw [hp2]
           rw [NatTrans.naturality_apply q f.op v0.1.2]
           change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v0.1.2)).toOrderHom (f.toOrderHom t) = _
           rw [Fin.eq_zero (f.toOrderHom t)]
         change (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
             (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v0.1.2)).toOrderHom 0
           else (SSet.stdSimplex.objEquiv v0.1.1).toOrderHom 0) =
           (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
             (SSet.stdSimplex.objEquiv (q.app U p.1.1.1.2)).toOrderHom t
           else (SSet.stdSimplex.objEquiv p.1.1.1.1).toOrderHom t)
         rw [h1, h2]
       · simp only [hp, ↓reduceDIte]
         have hnot : ¬ (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : M _⦋r⦌),
             p.1.1 = M.map f.op y) := by
           rintro ⟨r, hr, f, y, hy⟩
           obtain rfl : r = 0 := by omega
           exact hp ⟨f, y, hy⟩
         rcases p.2 with h0 | hdiag | h1
         · apply SSet.stdSimplex.ext; intro t
           change (SSet.stdSimplex.objEquiv (q.app U p.1.1.1.2)).toOrderHom t =
             if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then _ else _
           simp [h0 t]
         · apply SSet.stdSimplex.ext; intro t
           change (SSet.stdSimplex.objEquiv (q.app U p.1.1.1.2)).toOrderHom t =
             if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then _ else _
           rw [hdiag]; simp
         · exact absurd h1 hnot,
     by
       intro U p
       change (if hp : _ then _ else _) = p.1.2
       split_ifs with hp
       · obtain ⟨f, y, hy⟩ := hp
         let v0 := M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p
         have hv0_eq : p = M.map f.op v0 := by
           have h1 := hL1_const p f y hy
           dsimp only [v0]; rw [← h1]; exact hy
         have hε0 : SSet.stdSimplex.objEquiv
             (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) =
             f ≫ SimplexCategory.δ (1 : Fin 2) := by
           ext t
           change (0 : ℕ) = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (f.toOrderHom t)).val
           rw [Fin.eq_zero (f.toOrderHom t)]; rfl
         have hmap : E'.map (SSet.stdSimplex.objEquiv
               (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0))).op
               (chosenCoCart v0) =
             E'.map (f ≫ SimplexCategory.δ (1 : Fin 2)).op (chosenCoCart v0) := by
           rw [hε0]
         rw [hmap, op_comp, E'.map_comp, ConcreteCategory.comp_apply]
         change E'.map f.op (E'.δ 1 (chosenCoCart v0)) = _
         rw [hchosen_src v0]
         exact (congrArg (fun x : M.obj U ↦ x.1.2) hv0_eq).symm
       · rfl,
     by
       intro U σ ε
       change (if hp : _ then _ else _) = σ
       split_ifs with hp
       · obtain ⟨f, y, hy⟩ := hp
         let v0 := M.map (SimplexCategory.const ⦋0⦌ U.unop 0).op ((diagToRelSub q).app U σ)
         have hv0_eq : (diagToRelSub q).app U σ = M.map f.op v0 := by
           have h1 := hL1_const _ f y hy
           dsimp only [v0]; rw [← h1]; exact hy
         have hv0_diag : v0.1.1 = q.app (op ⦋0⦌) v0.1.2 := by
           dsimp only [v0, diagToRelSub]
           exact (NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ U.unop 0).op σ).symm
         have hch : chosenCoCart v0 = E'.σ (0 : Fin 1) v0.1.2 := hchosen_diag v0 hv0_diag
         rw [hch]
         have hσ_eq : E'.map (SSet.stdSimplex.objEquiv ε).op (E'.σ (0 : Fin 1) v0.1.2) =
             E'.map (SSet.stdSimplex.objEquiv ε ≫ SimplexCategory.σ (0 : Fin 1)).op v0.1.2 := by
           rw [op_comp, E'.map_comp, ConcreteCategory.comp_apply]; rfl
         rw [hσ_eq]
         have hcomp : SSet.stdSimplex.objEquiv ε ≫ SimplexCategory.σ (0 : Fin 1) = f := by
           ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
         rw [hcomp]
         exact (congrArg (fun x : M.obj U ↦ x.1.2) hv0_eq).symm
       · rfl⟩
  refine ⟨L1, ?_⟩
  intro v
  have hp : ∃ (f : ⦋1⦌ ⟶ ⦋0⦌) (y : M _⦋0⦌), M.σ (0 : Fin 1) v = M.map f.op y :=
    ⟨SimplexCategory.σ (0 : Fin 1), v, rfl⟩
  have hv_eq : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (M.σ (0 : Fin 1) v) = v :=
    (hL1_const (M.σ (0 : Fin 1) v) (SimplexCategory.σ (0 : Fin 1)) v rfl).symm
  change (if hp : _ then _ else _) = chosenCoCart v
  dsimp only [M] at *
  simp only [hp, ↓reduceDIte, hv_eq]
  have hid : SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 𝟙 ⦋1⦌ := rfl
  rw [hid, op_id, E'.map_id]; rfl

private lemma exists_pushforward_extendStep {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    [SSet.InnerFibration q]
    (chosenCoCart : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌ → E' _⦋1⦌)
    (hchosen_coCart : ∀ v, IsCoCartesianEdge q (chosenCoCart v))
    (d : ℕ) (hd : 1 ≤ d) (ih : PushforwardLiftAt q d)
    (hih_co : ∀ (v : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌),
      ih.1.app (op ⦋1⦌)
        ⟨((relSub (lowerFiberSub q) : SSet.{u}).σ (0 : Fin 1) v,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
         Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
        chosenCoCart v) :
    ∃ ih' : PushforwardLiftAt q (d + 1),
      ∀ {U : SimplexCategoryᵒᵖ} (p : (pushforwardSkM q d).obj U),
        ih'.1.app U ⟨p.1, pushforwardSkM_mono q d U p.2⟩ = ih.1.app U p := by
  classical
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  let skM := pushforwardSkM q
  have hnondeg_lt := @pushforward_nondeg_lt _ _ q
  obtain ⟨Ld, hLd_q, hLd_0, hLd_diag⟩ := ih
  ·
    let σy : M.nonDegenerate d → ((Δ[d] : SSet.{u}) ⟶ M) :=
      fun y ↦ SSet.yonedaEquiv.symm y.1
    have hbase_mem : ∀ (y : M.nonDegenerate d) {U : SimplexCategoryᵒᵖ}
        (s : (prismBaseSub.{u} d).obj U),
        ((σy y).app U s.1.1, s.1.2) ∈ (skM d).obj U := by
      intro y U s
      rcases s.2 with h0 | hb
      · exact Or.inl h0
      · refine Or.inr (Or.inr ?_)
        obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1.1).1 hb
        obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ :=
          simplex_epi_factor (SSet.stdSimplex.objEquiv s.1.1)
        have hne_epi : ¬ Epi (SSet.stdSimplex.objEquiv s.1.1) := by
          rw [SimplexCategory.epi_iff_surjective]
          intro hsurj; obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
        have hc_lt : c < d := hlt hne_epi
        refine ⟨c, hc_lt, e, M.map m_f.op y.1, ?_⟩
        have h1 : (σy y).app U s.1.1 = M.map (SSet.stdSimplex.objEquiv s.1.1).op y.1 :=
          yonedaEquiv_symm_app y.1 s.1.1
        rw [h1, hfac, sset_map_comp_apply]; rfl
    let baseMap (y : M.nonDegenerate d) : (prismBaseSub.{u} d : SSet.{u}) ⟶ (skM d : SSet.{u}) :=
      (skM d).lift ((prismBaseSub.{u} d).ι ≫ (σy y ▷ (Δ[1] : SSet.{u}))) (by
        rintro U _ ⟨s, rfl⟩; exact hbase_mem y s)
    let liftY : ∀ y : M.nonDegenerate d,
        { l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E' //
          (prismBaseSub.{u} d).ι ≫ l = baseMap y ≫ Ld ∧
          l ≫ q = (σy y ▷ (Δ[1] : SSet.{u})) ≫ projH q } := fun y ↦ by
      let uY : (prismBaseSub.{u} d : SSet.{u}) ⟶ E' := baseMap y ≫ Ld
      let vY : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
        (σy y ▷ (Δ[1] : SSet.{u})) ≫ projH q
      have hcommY : uY ≫ q = (prismBaseSub.{u} d).ι ≫ vY := by
        dsimp only [uY, vY]; rw [Category.assoc, hLd_q, ← Category.assoc]; rfl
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
        let v0 : M _⦋0⦌ := M.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
        have hσ0 : (σy y).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) =
            M.σ (0 : Fin 1) v0 := by
          rw [yonedaEquiv_symm_app]
          dsimp only [v0]
          change M.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            M.map (SimplexCategory.σ (0 : Fin 1)).op (M.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1)
          rw [sset_map_comp_apply]
          have hc : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 =
              SimplexCategory.const ⦋1⦌ ⦋d⦌ 0 := by ext t; fin_cases t <;> rfl
          change M.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            M.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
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
    -- Assemble `Lnext : skM (d + 1) ⟶ E'` on non-degenerate `d`-simplices.
    have hmem_d_of_not_sk : ∀ {U : SimplexCategoryᵒᵖ} (p : (skM (d + 1)).obj U),
        p.1 ∉ (skM d).obj U →
        ∀ {r : ℕ} (f : U.unop ⟶ ⦋r⦌) [Epi f] (y : M.nonDegenerate r),
          p.1.1 = M.map f.op y.1 → r = d := by
      intro U p hnot r f hf y hy
      rcases p.2 with h0 | hdiag | ⟨r0, hr0, f0, y0, hy0⟩
      · exact absurd (Or.inl h0) hnot
      · exact absurd (Or.inr (Or.inl hdiag)) hnot
      · have hlt_d1 : r < d + 1 := hnondeg_lt p.1.1 ⟨r0, hr0, f0, y0, hy0⟩ f y hy
        have hge_d : d ≤ r := by
          by_contra hlt; push Not at hlt
          exact hnot (Or.inr (Or.inr ⟨r, hlt, f, y.1, hy⟩))
        omega
    let pickD {U : SimplexCategoryᵒᵖ} (p : (skM (d + 1)).obj U) (h : p.1 ∉ (skM d).obj U) :
        { pair : (U.unop ⟶ ⦋d⦌) × M.nonDegenerate d //
          Epi pair.1 ∧ p.1.1 = M.map pair.1.op pair.2.1 } := by
      have ex : ∃ (f : U.unop ⟶ ⦋d⦌) (y : M.nonDegenerate d),
          Epi f ∧ p.1.1 = M.map f.op y.1 := by
        obtain ⟨r, f, hf, y, hy⟩ := M.exists_nonDegenerate p.1.1
        obtain rfl : r = d := hmem_d_of_not_sk p h f y hy
        exact ⟨f, y, hf, hy⟩
      exact ⟨(ex.choose, ex.choose_spec.choose), ex.choose_spec.choose_spec⟩
    let Lnext : (skM (d + 1) : SSet.{u}) ⟶ E' :=
      { app := fun U ↦ TypeCat.ofHom fun p ↦
          if h : p.1 ∈ (skM d).obj U then
            Ld.app U ⟨p.1, h⟩
          else
            let pk := pickD p h
            (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2)
        naturality := fun U V φ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          change (if h : (M ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skM d).obj V then
              Ld.app V ⟨(M ⊗ (Δ[1] : SSet.{u})).map φ p.1, h⟩
            else
              let pk := pickD ((skM (d + 1) : SSet.{u}).map φ p) h
              (liftY pk.1.2).1.app V (SSet.stdSimplex.objEquiv.symm pk.1.1, (Δ[1] : SSet.{u}).map φ p.1.2)) =
            E'.map φ (if h : p.1 ∈ (skM d).obj U then
              Ld.app U ⟨p.1, h⟩
            else
              let pk := pickD p h
              (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2))
          by_cases hp : p.1 ∈ (skM d).obj U
          · have hp' : (M ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skM d).obj V := (skM d).map φ hp
            simp only [hp', hp, ↓reduceDIte]
            exact NatTrans.naturality_apply Ld φ ⟨p.1, hp⟩
          · simp only [hp, ↓reduceDIte]
            set pk := pickD p hp
            let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
            let y' : M.nonDegenerate d := pk.1.2
            have hy' : p.1.1 = M.map f'.op y'.1 := pk.2.2
            have hnat_l : E'.map φ ((liftY y').1.app U (SSet.stdSimplex.objEquiv.symm f', p.1.2)) =
                (liftY y').1.app V
                  (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2) := by
              have h1 := NatTrans.naturality_apply (liftY y').1 φ
                ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
                  ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
              exact h1.symm
            rw [hnat_l]
            by_cases hp' : (M ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skM d).obj V
            · simp only [hp', ↓reduceDIte]
              have hbase : (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'),
                  (Δ[1] : SSet.{u}).map φ p.1.2) ∈ (prismBaseSub.{u} d).obj V := by
                rcases hp' with h0 | hdiag | ⟨r0, hr0, f0, y0, hy0⟩
                · exact Or.inl h0
                · by_cases hepi : Epi (φ.unop ≫ f')
                  · exfalso; apply hp; refine Or.inr (Or.inl ?_)
                    have hsurj := SimplexCategory.epi_iff_surjective.1 hepi
                    have hy'_diag : y'.1.1.1 = q.app (op ⦋d⦌) y'.1.1.2 := by
                      apply SSet.stdSimplex.ext; intro j
                      obtain ⟨t, ht⟩ := hsurj j
                      have hm : M.map φ p.1.1 = M.map (φ.unop ≫ f').op y'.1 := by
                        rw [hy']; simp
                      have h1 : (Δ[m] : SSet.{u}).map φ p.1.1.1.1 =
                          (Δ[m] : SSet.{u}).map (φ.unop ≫ f').op y'.1.1.1 :=
                        congrArg (fun x : M.obj V ↦ x.1.1) hm
                      have h2 : E'.map φ p.1.1.1.2 = E'.map (φ.unop ≫ f').op y'.1.1.2 :=
                        congrArg (fun x : M.obj V ↦ x.1.2) hm
                      change (Δ[m] : SSet.{u}).map φ p.1.1.1.1 =
                        q.app V (E'.map φ p.1.1.1.2) at hdiag
                      have hdiag' : (Δ[m] : SSet.{u}).map (φ.unop ≫ f').op y'.1.1.1 =
                          (Δ[m] : SSet.{u}).map (φ.unop ≫ f').op (q.app (op ⦋d⦌) y'.1.1.2) := by
                        rw [← h1, hdiag, h2]
                        exact NatTrans.naturality_apply q (φ.unop ≫ f').op y'.1.1.2
                      have ht_eq := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) hdiag'
                      change (SSet.stdSimplex.objEquiv y'.1.1.1).toOrderHom ((φ.unop ≫ f').toOrderHom t) =
                        (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y'.1.1.2)).toOrderHom
                          ((φ.unop ≫ f').toOrderHom t) at ht_eq
                      rwa [ht] at ht_eq
                    have hp1 : p.1.1.1.1 = (Δ[m] : SSet.{u}).map f'.op y'.1.1.1 :=
                      congrArg (fun x : M.obj U ↦ x.1.1) hy'
                    have hp2 : p.1.1.1.2 = E'.map f'.op y'.1.1.2 :=
                      congrArg (fun x : M.obj U ↦ x.1.2) hy'
                    rw [hp1, hy'_diag, hp2]
                    exact (NatTrans.naturality_apply q f'.op y'.1.1.2).symm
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
                  have hlt := hnondeg_lt (M.map φ p.1.1) ⟨r0, hr0, f0, y0, hy0⟩ (φ.unop ≫ f') y'
                    (by rw [hy', sset_map_comp_apply]; rfl)
                  omega
              have hbase_eq := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.1 V)
                ⟨(SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2), hbase⟩
              refine Eq.trans ?_ hbase_eq.symm
              change Ld.app V _ = Ld.app V _
              congr 1; apply Subtype.ext; apply Prod.ext
              · have h1 : (σy y').app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f')) =
                    M.map (φ.unop ≫ f').op y'.1 := yonedaEquiv_symm_app y'.1 _
                change M.map φ p.1.1 = (σy y').app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'))
                rw [h1, hy', sset_map_comp_apply]; rfl
              · rfl
            · simp only [hp', ↓reduceDIte]
              set pk2 := pickD ((skM (d + 1) : SSet.{u}).map φ p) hp'
              let f2' : V.unop ⟶ ⦋d⦌ := pk2.1.1
              let y2' : M.nonDegenerate d := pk2.1.2
              have : Epi f2' := pk2.2.1
              have hy2' : M.map φ p.1.1 = M.map f2'.op y2'.1 := pk2.2.2
              have hepi_φf : Epi (φ.unop ≫ f') := by
                by_contra hne
                obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ := simplex_epi_factor (φ.unop ≫ f')
                have hc_lt : c < d := hlt hne
                exact hp' (Or.inr (Or.inr ⟨c, hc_lt, e, M.map m_f.op y'.1, by
                  change M.map φ p.1.1 = _
                  rw [hy', sset_map_comp_apply]; change M.map (φ.unop ≫ f').op y'.1 = _
                  rw [hfac, sset_map_comp_apply]; rfl⟩))
              have hy_eq : y2' = y' :=
                M.unique_nonDegenerate_simplex (M.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                  (by rw [hy', sset_map_comp_apply]; rfl)
              have hf_eq : f2' = φ.unop ≫ f' :=
                M.unique_nonDegenerate_map (M.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                  (by rw [hy', sset_map_comp_apply]; rfl)
              change (liftY y2').1.app V (SSet.stdSimplex.objEquiv.symm f2', _) = _
              rw [hy_eq, hf_eq] }
    refine ⟨⟨Lnext, ?_, ?_, ?_⟩, ?_⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change q.app U (if h : _ then _ else _) = (projH q).app U p.1
      by_cases hp : p.1 ∈ (skM d).obj U
      · simp only [hp, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hLd_q U) ⟨p.1, hp⟩
      · simp only [hp, ↓reduceDIte]
        set pk := pickD p hp
        let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
        let y' : M.nonDegenerate d := pk.1.2
        have hy' : p.1.1 = M.map f'.op y'.1 := pk.2.2
        have hq_y := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.2 U)
          ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
            ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
        change ((liftY y').1 ≫ q).app U (SSet.stdSimplex.objEquiv.symm f', p.1.2) = _
        rw [hq_y]
        have hσ : (σy y').app U (SSet.stdSimplex.objEquiv.symm f') = p.1.1 := by
          rw [yonedaEquiv_symm_app, hy']; rfl
        change (projH q).app U ((σy y').app U (SSet.stdSimplex.objEquiv.symm f'), p.1.2) = _
        rw [hσ]; rfl
    · intro U p
      change (if h : _ then _ else _) = p.1.2
      have h0 : (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) ∈
          (skM d).obj U := Or.inl (fun _ ↦ rfl)
      simp only [h0, ↓reduceDIte]
      exact hLd_0 p
    · intro U σ ε
      change (if h : _ then _ else _) = σ
      have hdiag : ((diagToRelSub q).app U σ, ε) ∈ (skM d).obj U := Or.inr (Or.inl rfl)
      simp only [hdiag, ↓reduceDIte]
      exact hLd_diag σ ε
    · intro U p
      change (if h : _ then _ else _) = Ld.app U p
      have hp : p.1 ∈ (skM d).obj U := p.2
      simp only [hp, ↓reduceDIte]

/-- Skeletal construction of the coCartesian pushforward homotopy
`H : relSub (lowerFiberSub q) ⊗ Δ[1] ⟶ E'` over `projH q`, equal to `pr_E'` on `M ⊗ {0}` and
on `δ(E') ⊗ Δ[1]`, and sending every vertex edge `{v} ⊗ Δ[1]` to a `q`-coCartesian edge. -/
private lemma exists_coCartesian_pushforward_homotopy
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[m] : SSet.{u}) _⦋1⦌) (x : E' _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[m] : SSet.{u}).δ 1 e →
      ∃ u : E' _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E'.δ 1 u = x ∧ IsCoCartesianEdge q u) :
    ∃ H : (relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E',
      H ≫ q = projH q ∧
      (∀ {U : SimplexCategoryᵒᵖ} (p : (relSub (lowerFiberSub q) : SSet.{u}).obj U),
        H.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) =
          p.1.2) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (σ : E'.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
        H.app U ((diagToRelSub q).app U σ, ε) = σ) ∧
      (∀ (v : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge q
          (H.app (op ⦋1⦌)
            ((relSub (lowerFiberSub q) : SSet.{u}).σ (0 : Fin 1) v,
             SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  classical
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  let skM := pushforwardSkM q
  have hedge_src : ∀ v : M _⦋0⦌,
      q.app (op ⦋0⦌) v.1.2 = (Δ[m] : SSet.{u}).δ 1 (pushforwardEdgeOfVertex q v) := by
    intro v; apply SSet.stdSimplex.ext; intro t
    have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  let chosenCoCart (v : M _⦋0⦌) : E' _⦋1⦌ :=
    if h : v.1.1 = q.app (op ⦋0⦌) v.1.2 then
      E'.σ (0 : Fin 1) v.1.2
    else
      Classical.choose (hcoCart (pushforwardEdgeOfVertex q v) v.1.2 (hedge_src v))
  have hchosen_q : ∀ v : M _⦋0⦌, q.app (op ⦋1⦌) (chosenCoCart v) = pushforwardEdgeOfVertex q v := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with h
    · refine (NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v.1.2).trans ?_
      apply SSet.stdSimplex.ext; intro t
      fin_cases t
      · rfl
      · change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v.1.2)).toOrderHom 0 =
          (SSet.stdSimplex.objEquiv v.1.1).toOrderHom 0
        rw [h]
    · exact (Classical.choose_spec (hcoCart (pushforwardEdgeOfVertex q v) v.1.2 (hedge_src v))).1
  have hchosen_src : ∀ v : M _⦋0⦌, E'.δ 1 (chosenCoCart v) = v.1.2 := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with h
    · exact (SSet.Edge.id v.1.2).src_eq
    · exact (Classical.choose_spec (hcoCart (pushforwardEdgeOfVertex q v) v.1.2 (hedge_src v))).2.1
  have hchosen_diag : ∀ v : M _⦋0⦌, v.1.1 = q.app (op ⦋0⦌) v.1.2 →
      chosenCoCart v = E'.σ (0 : Fin 1) v.1.2 := by
    intro v hv; dsimp only [chosenCoCart]; simp [hv]
  have hchosen_coCart : ∀ v : M _⦋0⦌, IsCoCartesianEdge q (chosenCoCart v) := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with h
    · exact isCoCartesianEdge_degenerate_over_stdSimplex q v.1.2
    · exact (Classical.choose_spec (hcoCart (pushforwardEdgeOfVertex q v) v.1.2 (hedge_src v))).2.2
  obtain ⟨L1, hL1_coCart⟩ :=
    exists_pushforward_L1 q chosenCoCart hchosen_q hchosen_src hchosen_diag
  -- Build the tower of lifts `tower : ∀ d, LiftAt (d + 1)` starting at `L1`.
  let tower : ∀ d : ℕ,
      { L : PushforwardLiftAt q (d + 1) //
        ∀ (v : M _⦋0⦌),
          L.1.app (op ⦋1⦌)
            ⟨(M.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
             Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
            chosenCoCart v } :=
    Nat.rec ⟨L1, hL1_coCart⟩ fun d prev ↦
      let ex := exists_pushforward_extendStep q chosenCoCart hchosen_coCart
        (d + 1) (Nat.succ_pos d) prev.1 prev.2
      ⟨Classical.choose ex, fun v ↦ by
        have h := Classical.choose_spec ex (U := op ⦋1⦌)
          ⟨(M.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
           Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩
        exact h.trans (prev.2 v)⟩
  have htower_compat : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {U : SimplexCategoryᵒᵖ}
      (p : (skM (d₁ + 1)).obj U),
      (tower d₂).1.1.app U
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id
          (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ =
        (tower d₁).1.1.app U p := by
    intro d₁ d₂ h
    induction h with
    | refl => intro _ _; rfl
    | @step k hle ih =>
      intro U p
      let p' : (skM (k + 1)).obj U :=
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id
          (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_of_lt_of_le hr (Nat.add_le_add_right hle 1), f, y, hy⟩))⟩
      have hstep : (tower (k + 1)).1.1.app U ⟨p'.1, pushforwardSkM_mono q (k + 1) U p'.2⟩ =
          (tower k).1.1.app U p' :=
        Classical.choose_spec (exists_pushforward_extendStep q chosenCoCart hchosen_coCart
          (k + 1) (Nat.succ_pos k) (tower k).1 (tower k).2) p'
      exact hstep.trans (ih p)
  have hmem_self : ∀ {U : SimplexCategoryᵒᵖ} (p : (M ⊗ (Δ[1] : SSet.{u})).obj U),
      p ∈ (skM (U.unop.len + 1)).obj U := fun {U} p ↦
    Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)
  let H : M ⊗ (Δ[1] : SSet.{u}) ⟶ E' :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ (tower U.unop.len).1.1.app U ⟨p, hmem_self p⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let D := max U.unop.len V.unop.len
        have hU : U.unop.len ≤ D := le_max_left _ _
        have hV : V.unop.len ≤ D := le_max_right _ _
        have h1 := htower_compat hV ⟨(M ⊗ (Δ[1] : SSet.{u})).map φ p, hmem_self _⟩
        have h2 := htower_compat hU ⟨p, hmem_self p⟩
        have hnat := NatTrans.naturality_apply (tower D).1.1 φ
          ⟨p, Or.inr (Or.inr ⟨U.unop.len, by omega, 𝟙 U.unop, p.1, by simp⟩)⟩
        exact h1.symm.trans (hnat.trans (congrArg (E'.map φ) h2)) }
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower U.unop.len).1.2.1 U)
      ⟨p, hmem_self p⟩
  · intro U p
    exact (tower U.unop.len).1.2.2.1 p
  · intro U σ ε
    exact (tower U.unop.len).1.2.2.2 σ ε
  · intro v
    have h1 := htower_compat (show 0 ≤ 1 by omega)
      (U := op ⦋1⦌)
      ⟨(M.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
       Or.inr (Or.inr ⟨0, Nat.zero_lt_one, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩
    change IsCoCartesianEdge q ((tower 1).1.1.app (op ⦋1⦌) _)
    have heq : (tower 1).1.1.app (op ⦋1⦌) ⟨(M.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
        hmem_self _⟩ = chosenCoCart v := h1.trans (hL1_coCart v)
    rw [heq]
    exact hchosen_coCart v

/-! ### Section 2.3: Fiberwise Equivalence of `H(e, 1)` for Marked Edges -/

/-- Factor a simplex of `Δ[n + 1]` missing vertex `j` through `SimplexCategory.δ j`. -/
private lemma factor_through_face {n : ℕ} {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 1] : SSet.{u}).obj U) (j : Fin (n + 2))
    (hj : j ∉ Set.range (SSet.stdSimplex.objEquiv s).toOrderHom) :
    ∃ t : U.unop ⟶ ⦋n⦌, SSet.stdSimplex.objEquiv s = t ≫ SimplexCategory.δ j := by
  let f := (SSet.stdSimplex.objEquiv s).toOrderHom
  let g : Fin (U.unop.len + 1) → Fin (n + 1) := fun a ↦
    if hlt : f a < j then
      ⟨(f a).val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
    else
      ⟨(f a).val - 1, by
        have hne : f a ≠ j := fun h ↦ hj ⟨a, h⟩
        have hgt : j.val < (f a).val := lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ hne (Fin.ext h.symm))
        have hlt2 : (f a).val < n + 2 := (f a).isLt
        omega⟩
  have hδg : ∀ a, (SimplexCategory.δ j).toOrderHom (g a) = f a := by
    intro a
    dsimp only [g]
    split_ifs with hlt
    · apply Fin.ext
      change (j.succAbove ⟨(f a).val, _⟩).val = (f a).val
      rw [Fin.succAbove_of_castSucc_lt _ _ (by exact hlt)]
      rfl
    · have hne : f a ≠ j := fun h ↦ hj ⟨a, h⟩
      have hgt : j.val < (f a).val := lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ hne (Fin.ext h.symm))
      apply Fin.ext
      change (j.succAbove ⟨(f a).val - 1, _⟩).val = (f a).val
      rw [Fin.succAbove_of_le_castSucc _ _ (by change j.val ≤ (f a).val - 1; omega)]
      change (f a).val - 1 + 1 = (f a).val
      omega
  have hmono : Monotone g := by
    intro a b hab
    have hle : f a ≤ f b := f.monotone hab
    rw [← hδg a, ← hδg b] at hle
    exact (Fin.succAbove_le_succAbove_iff (p := j)).1 hle
  refine ⟨SimplexCategory.Hom.mk ⟨g, hmono⟩, ?_⟩
  ext a
  exact congrArg Fin.val (hδg a).symm

private lemma simplex_δ_mono {n : ℕ} (j : Fin (n + 2)) {U : SimplexCategory}
    {t₁ t₂ : U ⟶ ⦋n⦌} (h : t₁ ≫ SimplexCategory.δ j = t₂ ≫ SimplexCategory.δ j) :
    t₁ = t₂ := by
  ext a
  have ha : (SimplexCategory.δ j).toOrderHom (t₁.toOrderHom a) =
      (SimplexCategory.δ j).toOrderHom (t₂.toOrderHom a) := by
    have := congrArg (fun k : U ⟶ ⦋n + 1⦌ ↦ k.toOrderHom a) h
    exact this
  exact congrArg Fin.val (Fin.succAbove_right_injective ha)

private lemma horn_mem_of_missing {n : ℕ} {i : Fin (n + 3)} {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 2] : SSet.{u}).obj U) (j : Fin (n + 3)) (hji : j ≠ i)
    (hj : j ∉ Set.range (SSet.stdSimplex.objEquiv s).toOrderHom) :
    s ∈ (SSet.horn (n + 2) i : SSet.Subcomplex (Δ[n + 2] : SSet.{u})).obj U := by
  intro h
  have hmem : j ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {i} := by
    rw [h]; trivial
  rcases hmem with ⟨a, ha⟩ | heq
  · exact hj ⟨a, ha⟩
  · exact hji heq

private lemma horn_exists_face {n : ℕ} (i : Fin (n + 3)) {U : SimplexCategoryᵒᵖ}
    (s : (Λ[n + 2, i] : SSet.{u}).obj U) :
    ∃ (j : Fin (n + 3)) (_ : j ≠ i) (t : U.unop ⟶ ⦋n + 1⦌),
      SSet.stdSimplex.objEquiv s.1 = t ≫ SimplexCategory.δ j := by
  have hexj : ∃ j : Fin (n + 3), j ≠ i ∧
      j ∉ Set.range (SSet.stdSimplex.objEquiv s.1).toOrderHom := by
    by_contra hnot
    push Not at hnot
    apply s.2; ext j
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hji : j = i
    · exact Or.inr hji
    · exact Or.inl (hnot j hji)
  obtain ⟨j, hji, hj⟩ := hexj
  obtain ⟨t, ht⟩ := factor_through_face s.1 j hj
  exact ⟨j, hji, t, ht⟩

/-- Construct a horn map `Λ[n + 2, i] ⟶ X` from compatible `(n + 1)`-simplices on all faces
`j ≠ i`. -/
private def hornMapOfFaces {n : ℕ} (i : Fin (n + 3)) {X : SSet.{u}}
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 3)) (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋n + 1⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      X.map t₁.op (face j₁ h₁) = X.map t₂.op (face j₂ h₂)) :
    (Λ[n + 2, i] : SSet.{u}) ⟶ X := by
  classical
  refine
    { app := fun U ↦ TypeCat.ofHom fun s ↦
        let h := horn_exists_face i s
        X.map h.choose_spec.choose_spec.choose.op (face h.choose h.choose_spec.choose)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro s
        let h1 := horn_exists_face i ((Λ[n + 2, i] : SSet.{u}).map φ s)
        let h2 := horn_exists_face i s
        change X.map h1.choose_spec.choose_spec.choose.op
            (face h1.choose h1.choose_spec.choose) =
          X.map φ (X.map h2.choose_spec.choose_spec.choose.op
            (face h2.choose h2.choose_spec.choose))
        rw [sset_map_comp_apply]
        refine hcompat _ _ _ _ _ (φ.unop ≫ h2.choose_spec.choose_spec.choose) ?_
        have heq1 := h1.choose_spec.choose_spec.choose_spec
        have heq2 := h2.choose_spec.choose_spec.choose_spec
        rw [← heq1, Category.assoc, ← heq2]
        rfl }

private lemma hornMapOfFaces_face {n : ℕ} (i : Fin (n + 3)) {X : SSet.{u}}
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 3)) (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋n + 1⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      X.map t₁.op (face j₁ h₁) = X.map t₂.op (face j₂ h₂))
    (j : Fin (n + 3)) (hj : j ≠ i)
    {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, i] : SSet.{u}).obj U)
    (t : U.unop ⟶ ⦋n + 1⦌) (ht : SSet.stdSimplex.objEquiv s.1 = t ≫ SimplexCategory.δ j) :
    (hornMapOfFaces i face hcompat).app U s = X.map t.op (face j hj) := by
  classical
  dsimp only [hornMapOfFaces]
  refine hcompat _ j _ hj _ t ?_
  have heq := (horn_exists_face i s).choose_spec.choose_spec.choose_spec
  rw [← ht]
  exact heq.symm

/-- Filling a `Λ[2, 0]`-horn `(d₂ = u, d₁ = v)` over `q : E' ⟶ Δ[m]` when `u` is `q`-coCartesian. -/
private lemma coCartesian_horn20_exists {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    (u v : E' _⦋1⦌) (huv : E'.δ 1 u = E'.δ 1 v) (hu : IsCoCartesianEdge q u)
    (b : (Δ[m] : SSet.{u}) _⦋2⦌)
    (hb2 : (Δ[m] : SSet.{u}).δ 2 b = q.app (op ⦋1⦌) u)
    (hb1 : (Δ[m] : SSet.{u}).δ 1 b = q.app (op ⦋1⦌) v) :
    ∃ σ : E' _⦋2⦌, q.app (op ⦋2⦌) σ = b ∧ E'.δ 2 σ = u ∧ E'.δ 1 σ = v := by
  let face : ∀ j : Fin 3, j ≠ (0 : Fin 3) → E' _⦋1⦌ := fun j _ ↦
    if j = 2 then u else v
  have hcompat : ∀ (j₁ j₂ : Fin 3) (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋1⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      E'.map t₁.op (face j₁ h₁) = E'.map t₂.op (face j₂ h₂) := by
    intro j₁ j₂ h₁ h₂ U t₁ t₂ hEq
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h₁
    · exact absurd rfl h₁
    · exact absurd rfl h₁
    · exact absurd rfl h₂
    · have ht := simplex_δ_mono (1 : Fin 3) hEq; subst ht; rfl
    · have h0 : ∀ a : Fin (U.len + 1), t₁.toOrderHom a = 0 ∧ t₂.toOrderHom a = 0 := by
        intro a
        have ha := congrArg (fun k : U ⟶ ⦋2⦌ ↦ (k.toOrderHom a).val) hEq
        have h2a : (t₂.toOrderHom a).val < 2 := (t₂.toOrderHom a).isLt
        have hv1 : ∀ x : Fin 2, ((SimplexCategory.δ (1 : Fin 3)).toOrderHom x).val =
            if x.val = 0 then 0 else 2 := fun x ↦ by fin_cases x <;> rfl
        have hv2 : ∀ x : Fin 2, ((SimplexCategory.δ (2 : Fin 3)).toOrderHom x).val = x.val :=
          fun x ↦ by fin_cases x <;> rfl
        change ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (t₁.toOrderHom a)).val =
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (t₂.toOrderHom a)).val at ha
        rw [hv1, hv2] at ha
        split_ifs at ha with hz
        · exact ⟨Fin.ext hz, Fin.ext ha.symm⟩
        · omega
      have ht1 : t₁ = SimplexCategory.const U ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext a; exact congrArg Fin.val (h0 a).1
      have ht2 : t₂ = SimplexCategory.const U ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext a; exact congrArg Fin.val (h0 a).2
      dsimp only [face]
      rw [ht1, ht2, op_comp, E'.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact congrArg (E'.map (SimplexCategory.const U ⦋0⦌ 0).op) huv.symm
    · exact absurd rfl h₂
    · have h0 : ∀ a : Fin (U.len + 1), t₁.toOrderHom a = 0 ∧ t₂.toOrderHom a = 0 := by
        intro a
        have ha := congrArg (fun k : U ⟶ ⦋2⦌ ↦ (k.toOrderHom a).val) hEq
        have h1a : (t₁.toOrderHom a).val < 2 := (t₁.toOrderHom a).isLt
        have hv1 : ∀ x : Fin 2, ((SimplexCategory.δ (2 : Fin 3)).toOrderHom x).val = x.val :=
          fun x ↦ by fin_cases x <;> rfl
        have hv2 : ∀ x : Fin 2, ((SimplexCategory.δ (1 : Fin 3)).toOrderHom x).val =
            if x.val = 0 then 0 else 2 := fun x ↦ by fin_cases x <;> rfl
        change ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (t₁.toOrderHom a)).val =
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (t₂.toOrderHom a)).val at ha
        rw [hv1, hv2] at ha
        split_ifs at ha with hz
        · exact ⟨Fin.ext ha, Fin.ext hz⟩
        · omega
      have ht1 : t₁ = SimplexCategory.const U ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext a; exact congrArg Fin.val (h0 a).1
      have ht2 : t₂ = SimplexCategory.const U ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext a; exact congrArg Fin.val (h0 a).2
      dsimp only [face]
      rw [ht1, ht2, op_comp, E'.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact congrArg (E'.map (SimplexCategory.const U ⦋0⦌ 0).op) huv
    · have ht := simplex_δ_mono (2 : Fin 3) hEq; subst ht; rfl
  let f : (Λ[2, 0] : SSet.{u}) ⟶ E' := hornMapOfFaces (0 : Fin 3) face hcompat
  let g : (Δ[2] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) := SSet.yonedaEquiv.symm b
  have hcomm : f ≫ q = (SSet.horn 2 (0 : Fin 3)).ι ≫ g := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    obtain ⟨j, hji, t, ht⟩ := horn_exists_face (0 : Fin 3) s
    change q.app U (f.app U s) = g.app U s.1
    rw [hornMapOfFaces_face (0 : Fin 3) face hcompat j hji s t ht,
        NatTrans.naturality_apply q t.op (face j hji),
        yonedaEquiv_symm_app, ht, op_comp, (Δ[m] : SSet.{u}).map_comp, ConcreteCategory.comp_apply]
    fin_cases j
    · exact absurd rfl hji
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb1.symm
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb2.symm
  have hedge : specialLeftHornEdge f = u := by
    unfold specialLeftHornEdge
    let s2 : (Λ[2, 0] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)),
        horn_mem_of_missing _ (2 : Fin 3) (by decide) (by rintro ⟨a, ha⟩; exact Fin.succAbove_ne 2 a ha)⟩
    have h1 : f.app (op ⦋1⦌) s2 = u := by
      rw [hornMapOfFaces_face (0 : Fin 3) face hcompat 2 (by decide) s2 (𝟙 ⦋1⦌)
        (by simp [s2])]
      simp [face]
    rw [SSet.yonedaEquiv_comp]
    convert h1 using 2
    apply Subtype.ext; apply SSet.stdSimplex.ext; intro a; fin_cases a <;> rfl
  obtain ⟨l, hl_left, hl_right⟩ := (isCoCartesianEdge_iff_leftHorn q u).1 hu 0 f g hcomm hedge
  let σ : E' _⦋2⦌ := SSet.yonedaEquiv l
  refine ⟨σ, ?_, ?_, ?_⟩
  · have := congrArg SSet.yonedaEquiv hl_right
    simpa [σ, g, SSet.yonedaEquiv_comp] using this
  · let s2 : (Λ[2, 0] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)),
        horn_mem_of_missing _ (2 : Fin 3) (by decide) (by rintro ⟨a, ha⟩; exact Fin.succAbove_ne 2 a ha)⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hl_left (op ⦋1⦌)) s2
    have h2 : l.app (op ⦋1⦌) s2.1 = E'.δ 2 σ := by
      have := yonedaEquiv_symm_app σ s2.1
      simpa [σ, s2, SimplicialObject.δ] using this
    rw [← h2]
    change ((SSet.horn 2 0).ι ≫ l).app (op ⦋1⦌) s2 = u
    rw [h1]
    rw [hornMapOfFaces_face (0 : Fin 3) face hcompat 2 (by decide) s2 (𝟙 ⦋1⦌) (by simp [s2])]
    simp [face]
  · let s1 : (Λ[2, 0] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)),
        horn_mem_of_missing _ (1 : Fin 3) (by decide) (by rintro ⟨a, ha⟩; exact Fin.succAbove_ne 1 a ha)⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hl_left (op ⦋1⦌)) s1
    have h2 : l.app (op ⦋1⦌) s1.1 = E'.δ 1 σ := by
      have := yonedaEquiv_symm_app σ s1.1
      simpa [σ, s1, SimplicialObject.δ] using this
    rw [← h2]
    change ((SSet.horn 2 0).ι ≫ l).app (op ⦋1⦌) s1 = v
    rw [h1]
    rw [hornMapOfFaces_face (0 : Fin 3) face hcompat 1 (by decide) s1 (𝟙 ⦋1⦌) (by simp [s1])]
    simp [face]

/-- Helper: when `t₁ ≫ δ j₁ = t₂ ≫ δ j₂` for `j₁ < j₂` in `Fin 4`, both factor through the
common edge `δ j₂.pred ≫ δ j₁ = δ j₁.castPred ≫ δ j₂`. -/
private lemma factor_face_overlap3 {j₁ j₂ : Fin 4} (h : j₁ < j₂)
    {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋2⦌)
    (hEq : t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂) :
    ∃ (k₁ k₂ : Fin 3) (s : U ⟶ ⦋1⦌),
      t₁ = s ≫ SimplexCategory.δ k₁ ∧ t₂ = s ≫ SimplexCategory.δ k₂ ∧
      SimplexCategory.δ k₁ ≫ SimplexCategory.δ j₁ =
        SimplexCategory.δ k₂ ≫ SimplexCategory.δ j₂ := by
  let k₁ : Fin 3 := j₂.pred (Fin.ne_zero_of_lt h)
  let k₂ : Fin 3 := j₁.castPred (Fin.ne_last_of_lt h)
  have hcomm : SimplexCategory.δ k₁ ≫ SimplexCategory.δ j₁ =
      SimplexCategory.δ k₂ ≫ SimplexCategory.δ j₂ := by
    ext a
    have := SimplexCategory.δ_comp_δ (n := 1) (i := k₂) (j := k₁)
      (by
        change j₁.val ≤ j₂.val - 1
        have : j₁.val < j₂.val := h
        omega)
    have hjk2 : k₂.castSucc = j₁ := Fin.castSucc_castPred j₁ (Fin.ne_last_of_lt h)
    have hjk1 : k₁.succ = j₂ := Fin.succ_pred j₂ (Fin.ne_zero_of_lt h)
    rw [hjk2, hjk1] at this
    exact congrArg (fun m : ⦋1⦌ ⟶ ⦋3⦌ ↦ (m.toOrderHom a).val) this.symm
  have hmiss : k₁ ∉ Set.range t₁.toOrderHom := by
    rintro ⟨a, ha⟩
    have h1 := congrArg (fun m : U ⟶ ⦋3⦌ ↦ m.toOrderHom a) hEq
    change (SimplexCategory.δ j₁).toOrderHom (t₁.toOrderHom a) =
      (SimplexCategory.δ j₂).toOrderHom (t₂.toOrderHom a) at h1
    rw [ha] at h1
    have hj1 : (SimplexCategory.δ j₁).toOrderHom k₁ = j₂ := by
      apply Fin.ext
      change (j₁.succAbove k₁).val = j₂.val
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        change j₁.val ≤ j₂.val - 1; have : j₁.val < j₂.val := h; omega)]
      change (j₂.val - 1) + 1 = j₂.val
      have : j₁.val < j₂.val := h; omega
    rw [hj1] at h1
    exact Fin.succAbove_ne j₂ (t₂.toOrderHom a) h1.symm
  obtain ⟨s, hs⟩ := factor_through_face (SSet.stdSimplex.objEquiv.{0}.symm t₁) k₁ hmiss
  have hs1 : t₁ = s ≫ SimplexCategory.δ k₁ := hs
  have hs2 : t₂ = s ≫ SimplexCategory.δ k₂ := by
    apply simplex_δ_mono j₂
    rw [← hEq, hs1, Category.assoc, hcomm, Category.assoc]
  exact ⟨k₁, k₂, s, hs1, hs2, hcomm⟩

/-- Filling a `Λ[3, 0]`-horn `(d₃ = f₃, d₂ = f₂, d₁ = f₁)` over `q : E' ⟶ Δ[m]` when `d₂(f₃)`
is `q`-coCartesian. -/
private lemma coCartesian_horn30_exists {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    (f₃ f₂ f₁ : E' _⦋2⦌)
    (h32 : E'.δ 2 f₃ = E'.δ 2 f₂)
    (h31 : E'.δ 1 f₃ = E'.δ 2 f₁)
    (h21 : E'.δ 1 f₂ = E'.δ 1 f₁)
    (hu : IsCoCartesianEdge q (E'.δ 2 f₃))
    (b : (Δ[m] : SSet.{u}) _⦋3⦌)
    (hb3 : (Δ[m] : SSet.{u}).δ 3 b = q.app (op ⦋2⦌) f₃)
    (hb2 : (Δ[m] : SSet.{u}).δ 2 b = q.app (op ⦋2⦌) f₂)
    (hb1 : (Δ[m] : SSet.{u}).δ 1 b = q.app (op ⦋2⦌) f₁) :
    ∃ θ : E' _⦋3⦌, q.app (op ⦋3⦌) θ = b ∧
      E'.δ 3 θ = f₃ ∧ E'.δ 2 θ = f₂ ∧ E'.δ 1 θ = f₁ := by
  let face : ∀ j : Fin 4, j ≠ (0 : Fin 4) → E' _⦋2⦌ := fun j _ ↦
    if j = 3 then f₃ else if j = 2 then f₂ else f₁
  have hpair : ∀ (j₁ j₂ : Fin 4) (h : j₁ < j₂) (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋2⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      E'.map t₁.op (face j₁ h₁) = E'.map t₂.op (face j₂ h₂) := by
    intro j₁ j₂ h h₁ h₂ U t₁ t₂ hEq
    obtain ⟨k₁, k₂, s, hs1, hs2, hcomm⟩ := factor_face_overlap3 h t₁ t₂ hEq
    rw [hs1, hs2, op_comp, op_comp, E'.map_comp, E'.map_comp,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    apply congrArg (E'.map s.op)
    fin_cases j₁ <;> fin_cases j₂
    all_goals try exact absurd rfl h₁
    all_goals try exact absurd rfl h₂
    all_goals try exact absurd h (by decide)
    · -- j₁ = 1, j₂ = 2
      have hk1 : k₁ = 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h21.symm
    · -- j₁ = 1, j₂ = 3
      have hk1 : k₁ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h31.symm
    · -- j₁ = 2, j₂ = 3
      have hk1 : k₁ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h32.symm
  have hcompat : ∀ (j₁ j₂ : Fin 4) (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋2⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      E'.map t₁.op (face j₁ h₁) = E'.map t₂.op (face j₂ h₂) := by
    intro j₁ j₂ h₁ h₂ U t₁ t₂ hEq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hpair j₁ j₂ hlt h₁ h₂ t₁ t₂ hEq
    · have ht := simplex_δ_mono j₁ hEq; subst ht; rfl
    · exact (hpair j₂ j₁ hgt h₂ h₁ t₂ t₁ hEq.symm).symm
  let f : (Λ[3, 0] : SSet.{u}) ⟶ E' := hornMapOfFaces (0 : Fin 4) face hcompat
  let g : (Δ[3] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) := SSet.yonedaEquiv.symm b
  have hcomm : f ≫ q = (SSet.horn 3 (0 : Fin 4)).ι ≫ g := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    obtain ⟨j, hji, t, ht⟩ := horn_exists_face (0 : Fin 4) s
    change q.app U (f.app U s) = g.app U s.1
    rw [hornMapOfFaces_face (0 : Fin 4) face hcompat j hji s t ht,
        NatTrans.naturality_apply q t.op (face j hji),
        yonedaEquiv_symm_app, ht, op_comp, (Δ[m] : SSet.{u}).map_comp, ConcreteCategory.comp_apply]
    fin_cases j
    · exact absurd rfl hji
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb1.symm
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb2.symm
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb3.symm
  have hedge : specialLeftHornEdge f = E'.δ 2 f₃ := by
    unfold specialLeftHornEdge
    let s01 : (Λ[3, 0] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)),
        horn_mem_of_missing _ (3 : Fin 4) (by decide) (by
          rintro ⟨a, ha⟩; exact Fin.succAbove_ne (3 : Fin 4) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a) ha)⟩
    have h1 : f.app (op ⦋1⦌) s01 = E'.δ 2 f₃ := by
      rw [hornMapOfFaces_face (0 : Fin 4) face hcompat 3 (by decide) s01 (SimplexCategory.δ (2 : Fin 3))
        (by simp [s01])]
      rfl
    rw [SSet.yonedaEquiv_comp]
    convert h1 using 2
    apply Subtype.ext; apply SSet.stdSimplex.ext; intro a; fin_cases a <;> rfl
  obtain ⟨l, hl_left, hl_right⟩ := (isCoCartesianEdge_iff_leftHorn q (E'.δ 2 f₃)).1 hu 1 f g hcomm hedge
  let θ : E' _⦋3⦌ := SSet.yonedaEquiv l
  have hface_eq : ∀ (j : Fin 4) (hj : j ≠ 0), E'.δ j θ = face j hj := by
    intro j hj
    let sj : (Λ[3, 0] : SSet.{u}) _⦋2⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j),
        horn_mem_of_missing _ j hj (by rintro ⟨a, ha⟩; exact Fin.succAbove_ne j a ha)⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hl_left (op ⦋2⦌)) sj
    have h2 : l.app (op ⦋2⦌) sj.1 = E'.δ j θ := by
      have := yonedaEquiv_symm_app θ sj.1
      simpa [θ, sj, SimplicialObject.δ] using this
    rw [← h2]
    change ((SSet.horn 3 0).ι ≫ l).app (op ⦋2⦌) sj = face j hj
    rw [h1, hornMapOfFaces_face (0 : Fin 4) face hcompat j hj sj (𝟙 ⦋2⦌) (by simp [sj])]
    simp
  refine ⟨θ, ?_, hface_eq 3 (by decide), hface_eq 2 (by decide), hface_eq 1 (by decide)⟩
  have := congrArg SSet.yonedaEquiv hl_right
  simpa [θ, g, SSet.yonedaEquiv_comp] using this

/-- Filling an inner horn `Λ[3, 1]` `(d₃ = f₃, d₂ = f₂, d₀ = f₀)` over an inner fibration
`q : E' ⟶ Δ[m]`. -/
private lemma inner_horn31_exists {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    [SSet.InnerFibration q]
    (f₃ f₂ f₀ : E' _⦋2⦌)
    (h32 : E'.δ 2 f₃ = E'.δ 2 f₂)
    (h30 : E'.δ 0 f₃ = E'.δ 2 f₀)
    (h20 : E'.δ 0 f₂ = E'.δ 1 f₀)
    (b : (Δ[m] : SSet.{u}) _⦋3⦌)
    (hb3 : (Δ[m] : SSet.{u}).δ 3 b = q.app (op ⦋2⦌) f₃)
    (hb2 : (Δ[m] : SSet.{u}).δ 2 b = q.app (op ⦋2⦌) f₂)
    (hb0 : (Δ[m] : SSet.{u}).δ 0 b = q.app (op ⦋2⦌) f₀) :
    ∃ θ : E' _⦋3⦌, q.app (op ⦋3⦌) θ = b ∧
      E'.δ 3 θ = f₃ ∧ E'.δ 2 θ = f₂ ∧ E'.δ 0 θ = f₀ := by
  let face : ∀ j : Fin 4, j ≠ (1 : Fin 4) → E' _⦋2⦌ := fun j _ ↦
    if j = 3 then f₃ else if j = 2 then f₂ else f₀
  have hpair : ∀ (j₁ j₂ : Fin 4) (h : j₁ < j₂) (h₁ : j₁ ≠ 1) (h₂ : j₂ ≠ 1)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋2⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      E'.map t₁.op (face j₁ h₁) = E'.map t₂.op (face j₂ h₂) := by
    intro j₁ j₂ h h₁ h₂ U t₁ t₂ hEq
    obtain ⟨k₁, k₂, s, hs1, hs2, hcomm⟩ := factor_face_overlap3 h t₁ t₂ hEq
    rw [hs1, hs2, op_comp, op_comp, E'.map_comp, E'.map_comp,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    apply congrArg (E'.map s.op)
    fin_cases j₁ <;> fin_cases j₂
    all_goals try exact absurd rfl h₁
    all_goals try exact absurd rfl h₂
    all_goals try exact absurd h (by decide)
    · -- j₁ = 0, j₂ = 2
      have hk1 : k₁ = 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 0 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h20.symm
    · -- j₁ = 0, j₂ = 3
      have hk1 : k₁ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 0 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h30.symm
    · -- j₁ = 2, j₂ = 3
      have hk1 : k₁ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      have hk2 : k₂ = 2 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hcomm; decide)
      subst hk1; subst hk2; exact h32.symm
  have hcompat : ∀ (j₁ j₂ : Fin 4) (h₁ : j₁ ≠ 1) (h₂ : j₂ ≠ 1)
      {U : SimplexCategory} (t₁ t₂ : U ⟶ ⦋2⦌),
      t₁ ≫ SimplexCategory.δ j₁ = t₂ ≫ SimplexCategory.δ j₂ →
      E'.map t₁.op (face j₁ h₁) = E'.map t₂.op (face j₂ h₂) := by
    intro j₁ j₂ h₁ h₂ U t₁ t₂ hEq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hpair j₁ j₂ hlt h₁ h₂ t₁ t₂ hEq
    · have ht := simplex_δ_mono j₁ hEq; subst ht; rfl
    · exact (hpair j₂ j₁ hgt h₂ h₁ t₂ t₁ hEq.symm).symm
  let f : (Λ[3, 1] : SSet.{u}) ⟶ E' := hornMapOfFaces (1 : Fin 4) face hcompat
  let g : (Δ[3] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) := SSet.yonedaEquiv.symm b
  have hcomm : f ≫ q = (SSet.horn 3 (1 : Fin 4)).ι ≫ g := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    obtain ⟨j, hji, t, ht⟩ := horn_exists_face (1 : Fin 4) s
    change q.app U (f.app U s) = g.app U s.1
    rw [hornMapOfFaces_face (1 : Fin 4) face hcompat j hji s t ht,
        NatTrans.naturality_apply q t.op (face j hji),
        yonedaEquiv_symm_app, ht, op_comp, (Δ[m] : SSet.{u}).map_comp, ConcreteCategory.comp_apply]
    fin_cases j
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb0.symm
    · exact absurd rfl hji
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb2.symm
    · exact congrArg ((Δ[m] : SSet.{u}).map t.op) hb3.symm
  have hlp : HasLiftingProperty (SSet.horn.{u} 3 (1 : Fin 4)).ι q :=
    (SSet.innerFibration_iff q).mp inferInstance _
      (SSet.innerHornInclusions.intro (1 : Fin 4) (by decide) (by decide))
  have sq : CommSq f (SSet.horn.{u} 3 (1 : Fin 4)).ι q g := ⟨hcomm⟩
  have : sq.HasLift := hlp.sq_hasLift sq
  let θ : E' _⦋3⦌ := SSet.yonedaEquiv sq.lift
  have hface_eq : ∀ (j : Fin 4) (hj : j ≠ 1), E'.δ j θ = face j hj := by
    intro j hj
    let sj : (Λ[3, 1] : SSet.{u}) _⦋2⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j),
        horn_mem_of_missing _ j hj (by rintro ⟨a, ha⟩; exact Fin.succAbove_ne j a ha)⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋2⦌)) sj
    have h2 : sq.lift.app (op ⦋2⦌) sj.1 = E'.δ j θ := by
      have := yonedaEquiv_symm_app θ sj.1
      simpa [θ, sj, SimplicialObject.δ] using this
    rw [← h2]
    change ((SSet.horn 3 1).ι ≫ sq.lift).app (op ⦋2⦌) sj = face j hj
    rw [h1, hornMapOfFaces_face (1 : Fin 4) face hcompat j hj sj (𝟙 ⦋2⦌) (by simp [sj])]
    simp
  refine ⟨θ, ?_, hface_eq 3 (by decide), hface_eq 2 (by decide), hface_eq 0 (by decide)⟩
  have h := congrArg SSet.yonedaEquiv sq.fac_right
  rw [SSet.yonedaEquiv_comp] at h
  simpa [θ, g] using h

/-- Any `1`-simplex `e` in a simplicial set `X` equipped with a two-sided inverse `w` witnessed
by `2`-simplices `τ_L` (`w ∘ e = id`) and `τ_R` (`e ∘ w = id`) is an equivalence edge. -/
private lemma edgeIsEquivalence_of_twoSimplex_witness {X : SSet.{u}}
    (e w : X _⦋1⦌) (τ_L τ_R : X _⦋2⦌)
    (hL2 : X.δ 2 τ_L = e) (hL0 : X.δ 0 τ_L = w) (hL1 : X.δ 1 τ_L = X.σ (0 : Fin 1) (X.δ 1 e))
    (hR2 : X.δ 2 τ_R = w) (hR0 : X.δ 0 τ_R = e) (hR1 : X.δ 1 τ_R = X.σ (0 : Fin 1) (X.δ 0 e)) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  have hw1 : X.δ 1 w = X.δ 0 e := by
    rw [← hL0, ← hL2]
    have h := congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ_L)
      (SimplexCategory.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
    simpa [SimplicialObject.δ] using h.symm
  have hw0 : X.δ 0 w = X.δ 1 e := by
    rw [← hR2, ← hR0]
    have h := congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ_R)
      (SimplexCategory.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
    simpa [SimplicialObject.δ] using h
  let e' : SSet.Edge (X.δ 1 e) (X.δ 0 e) := SSet.Edge.mk' e
  let w' : SSet.Edge (X.δ 0 e) (X.δ 1 e) := SSet.Edge.mk w hw1 hw0
  let cL : SSet.Edge.CompStruct e' w' (SSet.Edge.id (X.δ 1 e)) :=
    { simplex := τ_L
      d₂ := hL2
      d₀ := hL0
      d₁ := hL1 }
  let cR : SSet.Edge.CompStruct w' e' (SSet.Edge.id (X.δ 0 e)) :=
    { simplex := τ_R
      d₂ := hR2
      d₀ := hR0
      d₁ := hR1 }
  exact ⟨⟨edgeHomotopyClass w',
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cL.toTruncated).trans (by
      rw [SSet.Edge.toTruncated_id]; exact SSet.Truncated.HomotopyCategory.homMk_id _),
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cR.toTruncated).trans (by
      rw [SSet.Edge.toTruncated_id]; exact SSet.Truncated.HomotopyCategory.homMk_id _)⟩⟩

private lemma q_δ_apply {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    {n : ℕ} (j : Fin (n + 2)) (x : E' _⦋n + 1⦌) :
    q.app (op ⦋n⦌) (E'.δ j x) = (Δ[m] : SSet.{u}).δ j (q.app (op ⦋n + 1⦌) x) :=
  NatTrans.naturality_apply q (SimplexCategory.δ j).op x

private lemma q_σ_apply {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u}))
    {n : ℕ} (j : Fin (n + 1)) (x : E' _⦋n⦌) :
    q.app (op ⦋n + 1⦌) (E'.σ j x) = (Δ[m] : SSet.{u}).σ j (q.app (op ⦋n⦌) x) :=
  NatTrans.naturality_apply q (SimplexCategory.σ j).op x

private lemma sset_δ_comp_δ {X : SSet.{u}} {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (x : X _⦋n + 2⦌) : X.δ i (X.δ j.succ x) = X.δ j (X.δ i.castSucc x) := by
  have := congrArg (fun φ : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ X.map φ.op x)
    (SimplexCategory.δ_comp_δ (n := n) (i := i) (j := j) h)
  simpa [SimplicialObject.δ] using this

private lemma sset_δ_σ_eq {X : SSet.{u}} (x : X _⦋1⦌) :
    X.δ 2 (X.σ (1 : Fin 2) x) = x ∧ X.δ 1 (X.σ (1 : Fin 2) x) = x ∧
    X.δ 0 (X.σ (1 : Fin 2) x) = X.σ (0 : Fin 1) (X.δ 0 x) := by
  refine ⟨?_, ?_, ?_⟩
  · change X.map (SimplexCategory.δ (2 : Fin 3)).op (X.map (SimplexCategory.σ (1 : Fin 2)).op x) = x
    rw [sset_map_comp_apply]
    have : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext t; fin_cases t <;> rfl
    change X.map (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op x = x
    rw [this, op_id, X.map_id]; rfl
  · change X.map (SimplexCategory.δ (1 : Fin 3)).op (X.map (SimplexCategory.σ (1 : Fin 2)).op x) = x
    rw [sset_map_comp_apply]
    have : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext t; fin_cases t <;> rfl
    change X.map (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op x = x
    rw [this, op_id, X.map_id]; rfl
  · change X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map (SimplexCategory.σ (1 : Fin 2)).op x) =
      X.map (SimplexCategory.σ (0 : Fin 1)).op (X.map (SimplexCategory.δ (0 : Fin 2)).op x)
    rw [sset_map_comp_apply, sset_map_comp_apply]
    have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
      ext t; fin_cases t <;> rfl
    change X.map (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op x =
      X.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)).op x
    rw [this]

/-- **Fiberwise equivalence witness for `H(e_M, 1)`**: for any `q`-coCartesian edge `u` with
`q(u) ≤ const i`, the pushed-forward edge `r_e := H((const i, u), 1)` admits an inverse `w` and
two `2`-simplices `τ_L, τ_R` ALL lying strictly over `const i` in `Δ[m]`. -/
private lemma coCartesian_square_edge_fiberwise_inverse
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (H : (relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E')
    (hHq : H ≫ q = projH q)
    (hH0 : ∀ {U : SimplexCategoryᵒᵖ} (p : (relSub (lowerFiberSub q) : SSet.{u}).obj U),
      H.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = p.1.2)
    (hHco : ∀ (v : (relSub (lowerFiberSub q) : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q
        (H.app (op ⦋1⦌)
          ((relSub (lowerFiberSub q) : SSet.{u}).σ (0 : Fin 1) v,
           SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
    (i : Fin (m + 1)) (u : E' _⦋1⦌)
    (hle : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) u)).toOrderHom t ≤ i)
    (hu : IsCoCartesianEdge q u) :
    let eM : (relSub (lowerFiberSub q) : SSet.{u}) _⦋1⦌ :=
      ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i), u),
        (mem_relSub_lowerFiberSub_iff q _).2 hle⟩
    let r_e : E' _⦋1⦌ :=
      H.app (op ⦋1⦌) (eM, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
    ∃ (w : E' _⦋1⦌) (τ_L τ_R : E' _⦋2⦌),
      q.app (op ⦋1⦌) r_e = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ∧
      q.app (op ⦋1⦌) w = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ∧
      q.app (op ⦋2⦌) τ_L = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋m⦌ i) ∧
      q.app (op ⦋2⦌) τ_R = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋m⦌ i) ∧
      E'.δ 2 τ_L = r_e ∧ E'.δ 0 τ_L = w ∧ E'.δ 1 τ_L = E'.σ (0 : Fin 1) (E'.δ 1 r_e) ∧
      E'.δ 2 τ_R = w ∧ E'.δ 0 τ_R = r_e ∧ E'.δ 1 τ_R = E'.σ (0 : Fin 1) (E'.δ 0 r_e) := by
  intro eM r_e
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  -- Vertices of `q(u)` in `Fin (m + 1)`.
  let a0 : Fin (m + 1) := (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) u)).toOrderHom 0
  let a1 : Fin (m + 1) := (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) u)).toOrderHom 1
  have ha01 : a0 ≤ a1 := (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) u)).toOrderHom.monotone (by decide)
  have ha1i : a1 ≤ i := hle 1
  have ha0i : a0 ≤ i := le_trans ha01 ha1i
  -- Two 2-simplices of `H(eM × Δ[1])`:
  -- `σ₁` on `(0,0) → (1,0) → (1,1)` and `σ₀` on `(0,0) → (0,1) → (1,1)`.
  let s1_M : M _⦋2⦌ := M.map (SimplexCategory.σ (1 : Fin 2)).op eM
  let s1_I : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))
  let σ₁ : E' _⦋2⦌ := H.app (op ⦋2⦌) (s1_M, s1_I)
  let s0_M : M _⦋2⦌ := M.map (SimplexCategory.σ (0 : Fin 2)).op eM
  let s0_I : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))
  let σ₀ : E' _⦋2⦌ := H.app (op ⦋2⦌) (s0_M, s0_I)
  -- Vertex edges `v₀ = H(M.δ 1 eM, 0→1)` and `v₁ = H(M.δ 0 eM, 0→1)`.
  let v0 : E' _⦋1⦌ := H.app (op ⦋1⦌) (M.σ (0 : Fin 1) (M.δ 1 eM), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let v1 : E' _⦋1⦌ := H.app (op ⦋1⦌) (M.σ (0 : Fin 1) (M.δ 0 eM), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hv0_co : IsCoCartesianEdge q v0 := hHco (M.δ 1 eM)
  have hv1_co : IsCoCartesianEdge q v1 := hHco (M.δ 0 eM)
  -- Compute all 6 faces of `σ₁` and `σ₀`.
  let p1 : ((relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (s1_M, s1_I)
  let p0 : ((relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ := (s0_M, s0_I)
  have hσ₁_d2 : E'.δ 2 σ₁ = u := by
    dsimp only [σ₁]
    change E'.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) p1) = u
    rw [← NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op p1]
    have hm : M.map (SimplexCategory.δ (2 : Fin 3)).op s1_M = eM := by
      dsimp only [s1_M]; rw [sset_map_comp_apply]
      have : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op eM = eM
      rw [this, op_id, M.map_id]; rfl
    have hi : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (2 : Fin 3)).op s1_I =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    change H.app (op ⦋1⦌) (M.map _ s1_M, (Δ[1] : SSet.{u}).map _ s1_I) = u
    rw [hm, hi, hH0 eM]
  have hσ₁_d0 : E'.δ 0 σ₁ = v1 := by
    dsimp only [σ₁, v1]
    change E'.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) p1) = _
    rw [← NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op p1]
    have hm : M.map (SimplexCategory.δ (0 : Fin 3)).op s1_M = M.σ (0 : Fin 1) (M.δ 0 eM) := by
      change M.map (SimplexCategory.δ (0 : Fin 3)).op (M.map (SimplexCategory.σ (1 : Fin 2)).op eM) =
        M.map (SimplexCategory.σ (0 : Fin 1)).op (M.map (SimplexCategory.δ (0 : Fin 2)).op eM)
      rw [sset_map_comp_apply, sset_map_comp_apply]
      have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op eM =
        M.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)).op eM
      rw [this]
    have hi : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 3)).op s1_I =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    change H.app (op ⦋1⦌) (M.map _ s1_M, (Δ[1] : SSet.{u}).map _ s1_I) = _
    rw [hm, hi]
  have hσ₀_d2 : E'.δ 2 σ₀ = v0 := by
    dsimp only [σ₀, v0]
    change E'.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) p0) = _
    rw [← NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op p0]
    have hm : M.map (SimplexCategory.δ (2 : Fin 3)).op s0_M = M.σ (0 : Fin 1) (M.δ 1 eM) := by
      change M.map (SimplexCategory.δ (2 : Fin 3)).op (M.map (SimplexCategory.σ (0 : Fin 2)).op eM) =
        M.map (SimplexCategory.σ (0 : Fin 1)).op (M.map (SimplexCategory.δ (1 : Fin 2)).op eM)
      rw [sset_map_comp_apply, sset_map_comp_apply]
      have : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op eM =
        M.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)).op eM
      rw [this]
    have hi : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (2 : Fin 3)).op s0_I =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    change H.app (op ⦋1⦌) (M.map _ s0_M, (Δ[1] : SSet.{u}).map _ s0_I) = _
    rw [hm, hi]
  have hσ₀_d0 : E'.δ 0 σ₀ = r_e := by
    dsimp only [σ₀, r_e]
    change E'.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) p0) = _
    rw [← NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op p0]
    have hm : M.map (SimplexCategory.δ (0 : Fin 3)).op s0_M = eM := by
      dsimp only [s0_M]; rw [sset_map_comp_apply]
      have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op eM = eM
      rw [this, op_id, M.map_id]; rfl
    have hi : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 3)).op s0_I =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    change H.app (op ⦋1⦌) (M.map _ s0_M, (Δ[1] : SSet.{u}).map _ s0_I) = _
    rw [hm, hi]
  have hσ_diag : E'.δ 1 σ₁ = E'.δ 1 σ₀ := by
    dsimp only [σ₁, σ₀]
    change E'.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) p1) =
      E'.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) p0)
    rw [← NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op p1,
        ← NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op p0]
    have hm1 : M.map (SimplexCategory.δ (1 : Fin 3)).op s1_M = eM := by
      dsimp only [s1_M]; rw [sset_map_comp_apply]
      have : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op eM = eM
      rw [this, op_id, M.map_id]; rfl
    have hm0 : M.map (SimplexCategory.δ (1 : Fin 3)).op s0_M = eM := by
      dsimp only [s0_M]; rw [sset_map_comp_apply]
      have : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext t; fin_cases t <;> rfl
      change M.map (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op eM = eM
      rw [this, op_id, M.map_id]; rfl
    have hi1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 3)).op s1_I =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    have hi0 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 3)).op s0_I =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    change H.app (op ⦋1⦌) (M.map _ s1_M, (Δ[1] : SSet.{u}).map _ s1_I) =
      H.app (op ⦋1⦌) (M.map _ s0_M, (Δ[1] : SSet.{u}).map _ s0_I)
    rw [hm1, hm0, hi1, hi0]
  -- Compute base images `q(u), q(v0), q(v1), q(r_e), q(σ₁), q(σ₀)`.
  have hq_re : q.app (op ⦋1⦌) r_e =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) := by
    let pre : ((relSub (lowerFiberSub q) : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋1⦌ :=
      (eM, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHq (op ⦋1⦌)) pre
    change q.app (op ⦋1⦌) r_e = (projH q).app (op ⦋1⦌) pre at h1
    rw [h1]; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
  have hq_σ₁ : ∀ t : Fin 3, (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) σ₁)).toOrderHom t =
      match t with | 0 => a0 | 1 => a1 | 2 => i := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHq (op ⦋2⦌)) p1
    change q.app (op ⦋2⦌) σ₁ = (projH q).app (op ⦋2⦌) p1 at h1
    intro t; rw [h1]
    have hnat : q.app (op ⦋2⦌) s1_M.1.2 =
        (Δ[m] : SSet.{u}).map (SimplexCategory.σ (1 : Fin 2)).op (q.app (op ⦋1⦌) u) :=
      NatTrans.naturality_apply q (SimplexCategory.σ (1 : Fin 2)).op u
    fin_cases t
    · change (if (0 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s1_M.1.2)).toOrderHom 0 else i) = a0
      simp only [↓reduceIte, hnat]; rfl
    · change (if (0 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s1_M.1.2)).toOrderHom 1 else i) = a1
      simp only [↓reduceIte, hnat]; rfl
    · change (if (1 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s1_M.1.2)).toOrderHom 2 else i) = i; rfl
  have hq_σ₀ : ∀ t : Fin 3, (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) σ₀)).toOrderHom t =
      match t with | 0 => a0 | 1 => i | 2 => i := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHq (op ⦋2⦌)) p0
    change q.app (op ⦋2⦌) σ₀ = (projH q).app (op ⦋2⦌) p0 at h1
    intro t; rw [h1]
    have hnat : q.app (op ⦋2⦌) s0_M.1.2 =
        (Δ[m] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 2)).op (q.app (op ⦋1⦌) u) :=
      NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 2)).op u
    fin_cases t
    · change (if (0 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s0_M.1.2)).toOrderHom 0 else i) = a0
      simp only [↓reduceIte, hnat]; rfl
    · change (if (1 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s0_M.1.2)).toOrderHom 1 else i) = i; rfl
    · change (if (1 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv (q.app (op ⦋2⦌) s0_M.1.2)).toOrderHom 2 else i) = i; rfl
  have hq_v0 : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) v0)).toOrderHom t =
      match t with | 0 => a0 | 1 => i := by
    intro t
    rw [← hσ₀_d2, q_δ_apply]
    fin_cases t
    · exact hq_σ₀ 0
    · exact hq_σ₀ 1
  have hq_v1 : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) v1)).toOrderHom t =
      match t with | 0 => a1 | 1 => i := by
    intro t
    rw [← hσ₁_d0, q_δ_apply]
    fin_cases t
    · exact hq_σ₁ 1
    · exact hq_σ₁ 2
  -- Step 1: Fill `Λ[2, 0]` for `u` with `(d₂ = u, d₁ = v0)` over `(a0, a1, i)` → `α`, `e1 := d₀(α)`.
  have huv0 : E'.δ 1 u = E'.δ 1 v0 := by
    rw [← hσ₁_d2, ← hσ₀_d2]
    have h1 : E'.δ 1 (E'.δ 2 σ₁) = E'.δ 1 (E'.δ 1 σ₁) :=
      sset_δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide) σ₁
    have h2 : E'.δ 1 (E'.δ 2 σ₀) = E'.δ 1 (E'.δ 1 σ₀) :=
      sset_δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide) σ₀
    rw [h1, h2, hσ_diag]
  let b_a0a1i : (Δ[m] : SSet.{u}) _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun t ↦ match t with | 0 => a0 | 1 => a1 | 2 => i,
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y
          all_goals first | exact le_rfl | exact ha01 | exact ha1i | exact ha0i | exact absurd hxy (by decide)⟩)
  obtain ⟨α, hα_q, hα_d2, hα_d1⟩ := coCartesian_horn20_exists q u v0 huv0 hu b_a0a1i
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_v0 0).symm; exact (hq_v0 1).symm)
  let e1 : E' _⦋1⦌ := E'.δ 0 α
  -- Step 2: Fill `Λ[2, 0]` for `v1` with `(d₂ = v1, d₁ = e1)` over `(a1, i, i)` → `β`, `w := d₀(β)`.
  have hv1e1 : E'.δ 1 v1 = E'.δ 1 e1 := by
    rw [← hσ₁_d0]; dsimp only [e1]
    have h1 : E'.δ 1 (E'.δ 0 σ₁) = E'.δ 0 (E'.δ 2 σ₁) :=
      (sset_δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) σ₁).symm
    have h2 : E'.δ 1 (E'.δ 0 α) = E'.δ 0 (E'.δ 2 α) :=
      (sset_δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) α).symm
    rw [h1, h2, hσ₁_d2, hα_d2]
  let b_a1ii : (Δ[m] : SSet.{u}) _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun t ↦ match t with | 0 => a1 | 1 => i | 2 => i,
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y
          all_goals first | exact le_rfl | exact ha1i | exact absurd hxy (by decide)⟩)
  obtain ⟨β, hβ_q, hβ_d2, hβ_d1⟩ := coCartesian_horn20_exists q v1 e1 hv1e1 hv1_co b_a1ii
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_v1 0).symm; exact (hq_v1 1).symm)
    (by
      dsimp only [e1]; rw [q_δ_apply, hα_q]
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
  let w : E' _⦋1⦌ := E'.δ 0 β
  have hq_w : q.app (op ⦋1⦌) w =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) := by
    dsimp only [w]; rw [q_δ_apply, hβ_q]
    apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
  -- Step 3: Fill `Λ[3, 1]` `(d₃ = σ₁, d₂ = α, d₀ = β)` over `(a0, a1, i, i)` → `Ξ`, `σ_inv := d₁(Ξ)`.
  let b_a0a1ii : (Δ[m] : SSet.{u}) _⦋3⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun t ↦ match t with | 0 => a0 | 1 => a1 | 2 => i | 3 => i,
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y
          all_goals first | exact le_rfl | exact ha01 | exact ha1i | exact ha0i | exact absurd hxy (by decide)⟩)
  obtain ⟨Ξ, hΞ_q, hΞ_d3, hΞ_d2, hΞ_d0⟩ := inner_horn31_exists q σ₁ α β
    (by rw [hσ₁_d2, hα_d2])
    (by rw [hσ₁_d0, hβ_d2])
    (by rw [hβ_d1])
    b_a0a1ii
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_σ₁ 0).symm; exact (hq_σ₁ 1).symm; exact (hq_σ₁ 2).symm)
    (by rw [hα_q]; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
    (by rw [hβ_q]; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
  let σ_inv : E' _⦋2⦌ := E'.δ 1 Ξ
  have hσinv_d2 : E'.δ 2 σ_inv = E'.δ 1 σ₁ := by
    dsimp only [σ_inv]; rw [← hΞ_d3]; exact (sset_δ_comp_δ (i := 1) (j := 2) (by decide) Ξ).symm
  have hσinv_d1 : E'.δ 1 σ_inv = v0 := by
    dsimp only [σ_inv]; rw [← hα_d1, ← hΞ_d2]; exact (sset_δ_comp_δ (i := 1) (j := 1) (by decide) Ξ).symm
  have hσinv_d0 : E'.δ 0 σ_inv = w := by
    dsimp only [σ_inv, w]; rw [← hΞ_d0]; exact sset_δ_comp_δ (i := 0) (j := 0) (by decide) Ξ
  -- Step 4: Fill `Λ[3, 0]` for `v0` `(d₃ = σ₀, d₂ = s₁(v0), d₁ = σ_inv)` over `(a0, i, i, i)` → `Θ_L`, `τ_L := d₀(Θ_L)`.
  let b_a0iii : (Δ[m] : SSet.{u}) _⦋3⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun t ↦ match t with | 0 => a0 | 1 => i | 2 => i | 3 => i,
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y
          all_goals first | exact le_rfl | exact ha0i | exact absurd hxy (by decide)⟩)
  have hs1_v0_d2 : E'.δ 2 (E'.σ (1 : Fin 2) v0) = v0 := (sset_δ_σ_eq v0).1
  have hs1_v0_d1 : E'.δ 1 (E'.σ (1 : Fin 2) v0) = v0 := (sset_δ_σ_eq v0).2.1
  have hs1_v0_d0 : E'.δ 0 (E'.σ (1 : Fin 2) v0) = E'.σ (0 : Fin 1) (E'.δ 1 r_e) := by
    have htgt : E'.δ 0 v0 = E'.δ 1 r_e := by
      rw [← hσ₀_d2, ← hσ₀_d0]
      exact sset_δ_comp_δ (i := 0) (j := 1) (by decide) σ₀
    rw [← htgt]; exact (sset_δ_σ_eq v0).2.2
  obtain ⟨Θ_L, hΘL_q, hΘL_d3, hΘL_d2, hΘL_d1⟩ := coCartesian_horn30_exists q
    σ₀ (E'.σ (1 : Fin 2) v0) σ_inv
    (by rw [hσ₀_d2, hs1_v0_d2])
    (by rw [hσinv_d2, hσ_diag])
    (by rw [hs1_v0_d1, hσinv_d1])
    (by rw [hσ₀_d2]; exact hv0_co)
    b_a0iii
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_σ₀ 0).symm; exact (hq_σ₀ 1).symm; exact (hq_σ₀ 2).symm)
    (by
      rw [q_σ_apply]
      apply SSet.stdSimplex.ext; intro t
      fin_cases t
      · exact (hq_v0 0).symm
      · exact (hq_v0 1).symm
      · exact (hq_v0 1).symm)
    (by
      dsimp only [σ_inv]; rw [q_δ_apply, hΞ_q]
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
  let τ_L : E' _⦋2⦌ := E'.δ 0 Θ_L
  -- Step 5: Fill `Λ[3, 0]` for `u` `(d₃ = α, d₂ = σ₁, d₁ = σ₀)` over `(a0, a1, i, i)` → `Φ`, `γ := d₀(Φ)`.
  obtain ⟨Φ, hΦ_q, hΦ_d3, hΦ_d2, hΦ_d1⟩ := coCartesian_horn30_exists q α σ₁ σ₀
    (by rw [hα_d2, hσ₁_d2])
    (by rw [hα_d1, hσ₀_d2])
    (by rw [hσ_diag])
    (by rw [hα_d2]; exact hu)
    b_a0a1ii
    (by rw [hα_q]; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_σ₁ 0).symm; exact (hq_σ₁ 1).symm; exact (hq_σ₁ 2).symm)
    (by apply SSet.stdSimplex.ext; intro t; fin_cases t; exact (hq_σ₀ 0).symm; exact (hq_σ₀ 1).symm; exact (hq_σ₀ 2).symm)
  let γ : E' _⦋2⦌ := E'.δ 0 Φ
  have hγ_d2 : E'.δ 2 γ = e1 := by
    dsimp only [γ, e1]; rw [← hΦ_d3]; exact (sset_δ_comp_δ (i := 0) (j := 2) (by decide) Φ).symm
  have hγ_d1 : E'.δ 1 γ = v1 := by
    dsimp only [γ]; rw [← hσ₁_d0, ← hΦ_d2]; exact (sset_δ_comp_δ (i := 0) (j := 1) (by decide) Φ).symm
  have hγ_d0 : E'.δ 0 γ = r_e := by
    dsimp only [γ]; rw [← hσ₀_d0, ← hΦ_d1]; exact (sset_δ_comp_δ (i := 0) (j := 0) (by decide) Φ).symm
  -- Step 6: Fill `Λ[3, 0]` for `v1` `(d₃ = β, d₂ = s₁(v1), d₁ = γ)` over `(a1, i, i, i)` → `Ψ`, `τ_R := d₀(Ψ)`.
  let b_a1iii : (Δ[m] : SSet.{u}) _⦋3⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun t ↦ match t with | 0 => a1 | 1 => i | 2 => i | 3 => i,
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y
          all_goals first | exact le_rfl | exact ha1i | exact absurd hxy (by decide)⟩)
  have hs1_v1_d2 : E'.δ 2 (E'.σ (1 : Fin 2) v1) = v1 := (sset_δ_σ_eq v1).1
  have hs1_v1_d1 : E'.δ 1 (E'.σ (1 : Fin 2) v1) = v1 := (sset_δ_σ_eq v1).2.1
  have hs1_v1_d0 : E'.δ 0 (E'.σ (1 : Fin 2) v1) = E'.σ (0 : Fin 1) (E'.δ 0 r_e) := by
    have htgt : E'.δ 0 v1 = E'.δ 0 r_e := by
      rw [← hσ₁_d0, ← hσ₀_d0]
      have h1 : E'.δ 0 (E'.δ 1 σ₁) = E'.δ 0 (E'.δ 0 σ₁) :=
        sset_δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide) σ₁
      have h2 : E'.δ 0 (E'.δ 1 σ₀) = E'.δ 0 (E'.δ 0 σ₀) :=
        sset_δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide) σ₀
      rw [← h1, ← h2, hσ_diag]
    rw [← htgt]; exact (sset_δ_σ_eq v1).2.2
  obtain ⟨Ψ, hΨ_q, hΨ_d3, hΨ_d2, hΨ_d1⟩ := coCartesian_horn30_exists q
    β (E'.σ (1 : Fin 2) v1) γ
    (by rw [hβ_d2, hs1_v1_d2])
    (by rw [hβ_d1, hγ_d2])
    (by rw [hs1_v1_d1, hγ_d1])
    (by rw [hβ_d2]; exact hv1_co)
    b_a1iii
    (by rw [hβ_q]; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
    (by
      rw [q_σ_apply]
      apply SSet.stdSimplex.ext; intro t
      fin_cases t
      · exact (hq_v1 0).symm
      · exact (hq_v1 1).symm
      · exact (hq_v1 1).symm)
    (by
      dsimp only [γ]; rw [q_δ_apply, hΦ_q]
      apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl)
  let τ_R : E' _⦋2⦌ := E'.δ 0 Ψ
  refine ⟨w, τ_L, τ_R, hq_re, hq_w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [τ_L]
    rw [q_δ_apply, hΘL_q]
    apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
  · dsimp only [τ_R]
    rw [q_δ_apply, hΨ_q]
    apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
  · dsimp only [τ_L]; rw [← hσ₀_d0, ← hΘL_d3]
    exact (sset_δ_comp_δ (i := 0) (j := 2) (by decide) Θ_L).symm
  · dsimp only [τ_L]; rw [← hσinv_d0, ← hΘL_d1]
    exact (sset_δ_comp_δ (i := 0) (j := 0) (by decide) Θ_L).symm
  · dsimp only [τ_L]; rw [← hs1_v0_d0, ← hΘL_d2]
    exact (sset_δ_comp_δ (i := 0) (j := 1) (by decide) Θ_L).symm
  · dsimp only [τ_R, w]; rw [← hΨ_d3]
    exact (sset_δ_comp_δ (i := 0) (j := 2) (by decide) Ψ).symm
  · dsimp only [τ_R]; rw [← hγ_d0, ← hΨ_d1]
    exact (sset_δ_comp_δ (i := 0) (j := 0) (by decide) Ψ).symm
  · dsimp only [τ_R]; rw [← hs1_v1_d0, ← hΨ_d2]
    exact (sset_δ_comp_δ (i := 0) (j := 1) (by decide) Ψ).symm

/-! ### Section 2.4: Marked Deformation Retract Induces a Bicategorical Equivalence -/

private def compStructOfHomotopyCompEq_ccf {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₀ x₁ x₂ : Q _⦋0⦌}
    (e₀₁ : SSet.Edge x₀ x₁) (e₁₂ : SSet.Edge x₁ x₂) (e₀₂ : SSet.Edge x₀ x₂)
    (h : edgeHomotopyClass e₀₁ ≫ edgeHomotopyClass e₁₂ = edgeHomotopyClass e₀₂) :
    SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ := by
  refine SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ?_)
  have hmap := congrArg (hoFunctorToHomotopyCategory₂ Q).map h
  have hmk : ∀ {a b : SSet.OneTruncation₂ ((SSet.truncation 2).obj Q)} (e : a ⟶ b),
      (hoFunctorToHomotopyCategory₂ Q).map (SSet.Truncated.HomotopyCategory.homMk e) =
        SSet.Truncated.HomotopyCategory₂.homMk e := fun e ↦ by
    simp [hoFunctorToHomotopyCategory₂, SSet.Truncated.HomotopyCategory.lift,
      SSet.Truncated.HomotopyCategory.homMk, SSet.Truncated.HomotopyCategory.quotientFunctor,
      Cat.FreeRefl.lift', Cat.FreeRefl.lift, Cat.FreeRefl.homMk,
      Cat.FreeRefl.quotientFunctor, CategoryTheory.Quotient.lift_map_functor_map]
  rw [Functor.map_comp] at hmap
  simpa only [edgeHomotopyClass, hmk] using hmap

/-- An edge in a full subcomplex `fullSubcomplexOnVertices Z P` of a quasicategory `Z` is an
equivalence whenever its image in `Z` is an equivalence. -/
private lemma fullSubcomplexOnVertices_edgeIsEquivalence_of_map {Z : SSet.{u}}
    [SSet.Quasicategory Z] (P : Z _⦋0⦌ → Prop)
    (e : (fullSubcomplexOnVertices Z P : SSet.{u}) _⦋1⦌)
    (he : EdgeIsEquivalence ((SSet.Edge.mk' e).map (fullSubcomplexOnVertices Z P).ι)) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let A := fullSubcomplexOnVertices Z P
  have hδ0 : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext j; fin_cases j; rfl
  have hδ1 : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext j; fin_cases j; rfl
  have hA0 : P (Z.δ 0 e.1) := by
    have := e.2 (1 : Fin 2)
    simpa [SimplicialObject.δ, hδ0] using this
  have hA1 : P (Z.δ 1 e.1) := by
    have := e.2 (0 : Fin 2)
    simpa [SimplicialObject.δ, hδ1] using this
  have : IsIso (edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι)) := he
  let invHom :=
    CategoryTheory.inv (edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι))
  obtain ⟨w_trunc, hw_cls⟩ := homotopyCategory_homMk_surjective_of_quasicategory invHom
  let w_edge := SSet.Edge.ofTruncated w_trunc
  let w : Z _⦋1⦌ := w_edge.edge
  have hw_d1 : Z.δ 1 w = Z.δ 0 e.1 := w_edge.src_eq
  have hw_d0 : Z.δ 0 w = Z.δ 1 e.1 := w_edge.tgt_eq
  have hw_toTr : w_edge.toTruncated = w_trunc := by cases w_trunc; rfl
  have hL_eq : edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) ≫ edgeHomotopyClass w_edge =
      edgeHomotopyClass (SSet.Edge.id (Z.δ 1 e.1)) := by
    have h1 : edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) ≫ edgeHomotopyClass w_edge = 𝟙 _ := by
      change edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) ≫
        SSet.Truncated.HomotopyCategory.homMk w_edge.toTruncated = 𝟙 _
      rw [hw_toTr, hw_cls]; exact IsIso.hom_inv_id _
    exact h1.trans (by
      change 𝟙 _ = SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id (Z.δ 1 e.1)).toTruncated
      rw [SSet.Edge.toTruncated_id]; exact (SSet.Truncated.HomotopyCategory.homMk_id _).symm)
  have hR_eq : edgeHomotopyClass w_edge ≫ edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) =
      edgeHomotopyClass (SSet.Edge.id (Z.δ 0 e.1)) := by
    have h1 : edgeHomotopyClass w_edge ≫ edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) = 𝟙 _ := by
      change SSet.Truncated.HomotopyCategory.homMk w_edge.toTruncated ≫
        edgeHomotopyClass ((SSet.Edge.mk' e).map A.ι) = 𝟙 _
      rw [hw_toTr, hw_cls]; exact IsIso.inv_hom_id _
    exact h1.trans (by
      change 𝟙 _ = SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id (Z.δ 0 e.1)).toTruncated
      rw [SSet.Edge.toTruncated_id]; exact (SSet.Truncated.HomotopyCategory.homMk_id _).symm)
  let csL := compStructOfHomotopyCompEq_ccf
    ((SSet.Edge.mk' e).map A.ι) w_edge (SSet.Edge.id (Z.δ 1 e.1)) hL_eq
  let csR := compStructOfHomotopyCompEq_ccf
    w_edge ((SSet.Edge.mk' e).map A.ι) (SSet.Edge.id (Z.δ 0 e.1)) hR_eq
  let τ_L : Z _⦋2⦌ := csL.simplex
  let τ_R : Z _⦋2⦌ := csR.simplex
  have hL2 : Z.δ 2 τ_L = e.1 := csL.d₂
  have hL0 : Z.δ 0 τ_L = w := csL.d₀
  have hL1 : Z.δ 1 τ_L = Z.σ (0 : Fin 1) (Z.δ 1 e.1) := csL.d₁
  have hR2 : Z.δ 2 τ_R = w := csR.d₂
  have hR0 : Z.δ 0 τ_R = e.1 := csR.d₀
  have hR1 : Z.δ 1 τ_R = Z.σ (0 : Fin 1) (Z.δ 0 e.1) := csR.d₁
  -- All vertices of `w, τ_L, τ_R` are `Z.δ 0 e.1` or `Z.δ 1 e.1`, so all three lie in `A`.
  have hw_mem : w ∈ A.obj (op ⦋1⦌) := fun j ↦ by
    fin_cases j
    · change P (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op w)
      rw [← hδ1]; change P (Z.δ 1 w); rw [hw_d1]; exact hA0
    · change P (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op w)
      rw [← hδ0]; change P (Z.δ 0 w); rw [hw_d0]; exact hA1
  have hτL_mem : τ_L ∈ A.obj (op ⦋2⦌) := fun j ↦ by
    fin_cases j
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ_L = Z.δ 1 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact congrArg (Z.δ 1) hL2
      simpa [hv] using hA1
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ_L = Z.δ 0 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact congrArg (Z.δ 0) hL2
      simpa [hv] using hA0
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ_L = Z.δ 1 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact (congrArg (Z.δ 0) hL0).trans hw_d0
      simpa [hv] using hA1
  have hτR_mem : τ_R ∈ A.obj (op ⦋2⦌) := fun j ↦ by
    fin_cases j
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ_R = Z.δ 0 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact (congrArg (Z.δ 1) hR2).trans hw_d1
      simpa [hv] using hA0
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ_R = Z.δ 1 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact (congrArg (Z.δ 0) hR2).trans hw_d0
      simpa [hv] using hA1
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext a; fin_cases a; rfl
      have hv : Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ_R = Z.δ 0 e.1 := by
        rw [hc, op_comp, Z.map_comp, ConcreteCategory.comp_apply]; exact congrArg (Z.δ 0) hR0
      simpa [hv] using hA0
  exact edgeIsEquivalence_of_twoSimplex_witness e ⟨w, hw_mem⟩ ⟨τ_L, hτL_mem⟩ ⟨τ_R, hτR_mem⟩
    (Subtype.ext hL2) (Subtype.ext hL0) (Subtype.ext hL1)
    (Subtype.ext hR2) (Subtype.ext hR0) (Subtype.ext hR1)

/-- **Marked deformation retract equivalence**: if `i : X ⟶ Y` and `r : Y ⟶ X` satisfy
`i ≫ r = 𝟙 X` with a homotopy `K : Y ⊗ Δ[1] ⟶ Y` from `𝟙 Y` to `r ≫ i` whose vertex tracks
lie in `W : EdgeMarking Y`, and `r` sends every `W`-marked edge to an equivalence in `X`
(so `r ≫ f` inverts `W` for every `f : X ⟶ Q`), then restriction
`Fun^W(Y, Q) ⟶ Fun(X, Q)` along `i` is a bicategorical equivalence. -/
private lemma castEndpoints_edge_ccf {X : SSet.{u}} {x x' y y' : X _⦋0⦌}
    (hx : x' = x) (hy : y' = y) (e : SSet.Edge x y) :
    (SSet.Edge.castEndpoints hx hy e).edge = e.edge := by
  subst hx; subst hy; rfl

private lemma app_δ {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (X.δ i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

private lemma app_σ {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    Y.σ i (f.app (op ⦋n⦌) x) = f.app (op ⦋n + 1⦌) (X.σ i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.σ i).op x).symm

private theorem relativeInternalHom_retract_isBicategoricalEquivalence
    {X Y : SSet.{u}} (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    (W : EdgeMarking Y)
    (K : Y ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (hK0 : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      K.app U (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = y)
    (hK1 : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      K.app U (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) =
        i.app U (r.app U y))
    (hKW : ∀ y : Y _⦋0⦌,
      W.marked (K.app (op ⦋1⦌) (Y.σ (0 : Fin 1) y, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
    (Q : SSet.QCat.{u})
    (hW_r : ∀ f : X ⟶ Q.obj, InvertsMarkedEdges W (r ≫ f)) :
    haveI : SSet.Quasicategory Q.obj := Q.property
    haveI : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
    haveI : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
    haveI : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory W Q.obj
    IsBicategoricalEquivalence
      (ObjectProperty.homMk ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp i Q.obj) :
        relativeInternalHomQCat W Q.obj inferInstance ⟶
          internalHomQCat X Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory W Q.obj
  let R : SSet.QCat.{u} := relativeInternalHomQCat W Q.obj inferInstance
  let FX : SSet.QCat.{u} := internalHomQCat X Q.obj inferInstance
  let F : R ⟶ FX := ObjectProperty.homMk ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp i Q.obj)
  -- Lift `internalHomPrecomp r Q.obj` into `relativeInternalHom W Q.obj`.
  have hG_range : SSet.Subcomplex.range (internalHomPrecomp r Q.obj) ≤ relativeInternalHom W Q.obj := by
    rintro U _ ⟨s, rfl⟩ j
    rw [← NatTrans.naturality_apply (internalHomPrecomp r Q.obj)
      (SimplexCategory.const ⦋0⦌ U.unop j).op s, internalHomVertexMap_precomp]
    exact hW_r _
  let G_hom : (ihom X).obj Q.obj ⟶ R.obj :=
    SSet.Subcomplex.lift (internalHomPrecomp r Q.obj) hG_range
  have hG_ι : G_hom ≫ (relativeInternalHom W Q.obj).ι = internalHomPrecomp r Q.obj :=
    SSet.Subcomplex.lift_ι _ _
  let G : FX ⟶ R := ObjectProperty.homMk G_hom
  -- Strict identity `G ≫ F = 𝟙 FX`.
  have hGF : G ≫ F = 𝟙 FX := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change G_hom ≫ (relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp i Q.obj = 𝟙 _
    rw [← Category.assoc, hG_ι, internalHomPrecomp_comp, hir]
    simp [internalHomPrecomp]
  -- Build the homotopy `η : R.obj ⊗ Δ[1] ⟶ R.obj` from `𝟙 R` to `F ≫ G`.
  let swap_assoc : Y ⊗ (R.obj ⊗ (Δ[1] : SSet.{u})) ⟶ (Y ⊗ (Δ[1] : SSet.{u})) ⊗ R.obj :=
    (Y ◁ (β_ R.obj (Δ[1] : SSet.{u})).hom) ≫ (α_ Y (Δ[1] : SSet.{u}) R.obj).inv
  let ψ : Y ⊗ (R.obj ⊗ (Δ[1] : SSet.{u})) ⟶ Q.obj :=
    swap_assoc ≫ (K ⊗ₘ (relativeInternalHom W Q.obj).ι) ≫ (ihom.ev Y).app Q.obj
  let η_amb : R.obj ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Q.obj := MonoidalClosed.curry ψ
  -- Endpoint formulas for `η_amb` at `0` and `1`.
  let const0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  let const1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  have hK0_map : (ρ_ Y).inv ≫ (Y ◁ const0) ≫ K = 𝟙 Y := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    exact hK0 y
  have hK1_map : (ρ_ Y).inv ≫ (Y ◁ const1) ≫ K = r ≫ i := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    exact hK1 y
  have hη0_amb : (ρ_ R.obj).inv ≫ (R.obj ◁ const0) ≫ η_amb = (relativeInternalHom W Q.obj).ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
    have h1 : (Y ◁ (ρ_ R.obj).inv) ≫ (Y ◁ (R.obj ◁ const0)) ≫ swap_assoc ≫
        (K ⊗ₘ (relativeInternalHom W Q.obj).ι) =
        (𝟙 Y ⊗ₘ (relativeInternalHom W Q.obj).ι) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨y, v⟩
      change (K.app U (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        v.1) = (y, v.1)
      rw [hK0 y]
    dsimp only [ψ]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    have h1' : (((Y ◁ (ρ_ R.obj).inv) ≫ (Y ◁ (R.obj ◁ const0))) ≫ swap_assoc) ≫
        (K ⊗ₘ (relativeInternalHom W Q.obj).ι) =
        (𝟙 Y ⊗ₘ (relativeInternalHom W Q.obj).ι) := by
      simpa only [Category.assoc] using h1
    rw [h1']
    rw [MonoidalCategory.id_tensorHom, MonoidalClosed.uncurry_eq]
  have hη1_amb : (ρ_ R.obj).inv ≫ (R.obj ◁ const1) ≫ η_amb =
      (F ≫ G).hom ≫ (relativeInternalHom W Q.obj).ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
    have hFG_ι : (F ≫ G).hom ≫ (relativeInternalHom W Q.obj).ι =
        (relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp (r ≫ i) Q.obj := by
      change ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp i Q.obj) ≫ G_hom ≫
          (relativeInternalHom W Q.obj).ι = _
      rw [hG_ι, Category.assoc, internalHomPrecomp_comp]
    rw [hFG_ι]
    have h1 : (Y ◁ (ρ_ R.obj).inv) ≫ (Y ◁ (R.obj ◁ const1)) ≫ swap_assoc ≫
        (K ⊗ₘ (relativeInternalHom W Q.obj).ι) =
        ((r ≫ i) ⊗ₘ (relativeInternalHom W Q.obj).ι) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨y, v⟩
      change (K.app U (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
        v.1) = (i.app U (r.app U y), v.1)
      rw [hK1 y]
    dsimp only [ψ]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    have h1' : (((Y ◁ (ρ_ R.obj).inv) ≫ (Y ◁ (R.obj ◁ const1))) ≫ swap_assoc) ≫
        (K ⊗ₘ (relativeInternalHom W Q.obj).ι) =
        ((r ≫ i) ⊗ₘ (relativeInternalHom W Q.obj).ι) := by
      simpa only [Category.assoc] using h1
    rw [h1']
    rw [MonoidalClosed.uncurry_natural_left]
    rw [MonoidalClosed.uncurry_eq]
    have hpre : (Y ◁ (MonoidalClosed.pre (r ≫ i)).app Q.obj) ≫ (ihom.ev Y).app Q.obj =
        ((r ≫ i) ▷ ((ihom Y).obj Q.obj)) ≫ (ihom.ev Y).app Q.obj := by
      exact MonoidalClosed.uncurry_curry (((r ≫ i) ▷ ((ihom Y).obj Q.obj)) ≫ (ihom.ev Y).app Q.obj)
    dsimp only [internalHomPrecomp]
    rw [hpre, ← Category.assoc, ← MonoidalCategory.tensorHom_def']
  -- Lift `η_amb` into the full subcomplex `relativeInternalHom W Q.obj`.
  have hη_range : SSet.Subcomplex.range η_amb ≤ relativeInternalHom W Q.obj := by
    rintro U _ ⟨p, rfl⟩ j
    let v : R.obj.obj U := p.1
    let ε : (Δ[1] : SSet.{u}).obj U := p.2
    change InvertsMarkedEdges W
      (internalHomVertexMap Y Q.obj
        (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop j).op
          (η_amb.app U p)))
    rw [← NatTrans.naturality_apply η_amb (SimplexCategory.const ⦋0⦌ U.unop j).op p]
    let v0 : R.obj _⦋0⦌ := R.obj.map (SimplexCategory.const ⦋0⦌ U.unop j).op v
    let ε0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op ε
    have hε0 : ε0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ∨
        ε0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
      match h : (SSet.stdSimplex.objEquiv ε0).toOrderHom 0 with
      | ⟨0, _⟩ => left; apply SSet.stdSimplex.ext; intro t; fin_cases t; exact h
      | ⟨1, _⟩ => right; apply SSet.stdSimplex.ext; intro t; fin_cases t; exact h
    change InvertsMarkedEdges W (internalHomVertexMap Y Q.obj (η_amb.app (op ⦋0⦌) (v0, ε0)))
    rcases hε0 with h0 | h1
    · rw [h0]
      have heq := ConcreteCategory.congr_hom (NatTrans.congr_app hη0_amb (op ⦋0⦌)) v0
      change η_amb.app (op ⦋0⦌) (v0, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) =
        v0.1 at heq
      rw [heq]; exact (mem_relativeInternalHom_zero_iff W Q.obj v0.1).1 v0.2
    · rw [h1]
      have heq := ConcreteCategory.congr_hom (NatTrans.congr_app hη1_amb (op ⦋0⦌)) v0
      change η_amb.app (op ⦋0⦌) (v0, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
        ((F ≫ G).hom.app (op ⦋0⦌) v0).1 at heq
      rw [heq]; exact (mem_relativeInternalHom_zero_iff W Q.obj _).1 ((F ≫ G).hom.app (op ⦋0⦌) v0).2
  let η : R.obj ⊗ (Δ[1] : SSet.{u}) ⟶ R.obj := SSet.Subcomplex.lift η_amb hη_range
  have hη_ι : η ≫ (relativeInternalHom W Q.obj).ι = η_amb := SSet.Subcomplex.lift_ι _ _
  have hη0 : (ρ_ R.obj).inv ≫ (R.obj ◁ const0) ≫ η = 𝟙 R.obj := by
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    rw [Category.assoc, Category.assoc, hη_ι, hη0_amb, Category.id_comp]
  have hη1 : (ρ_ R.obj).inv ≫ (R.obj ◁ const1) ≫ η = (F ≫ G).hom := by
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    rw [Category.assoc, Category.assoc, hη_ι, hη1_amb]
  -- Transpose `η` to an edge `e_η` in `(ihom R.obj).obj R.obj` from `𝟙 R` to `F ≫ G`.
  let η_map : (Δ[1] : SSet.{u}) ⟶ (ihom R.obj).obj R.obj := MonoidalClosed.curry η
  let e_η_raw : ((ihom R.obj).obj R.obj) _⦋1⦌ := SSet.yonedaEquiv η_map
  have he_src : ((ihom R.obj).obj R.obj).δ 1 e_η_raw =
      SSet.unitHomEquiv ((ihom R.obj).obj R.obj) (MonoidalClosed.curry' (𝟙 R : R ⟶ R).hom) := by
    apply (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    have h1 : (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).symm
        (((ihom R.obj).obj R.obj).δ 1 e_η_raw) = const0 ≫ η_map := by
      apply (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).injective
      rw [Equiv.apply_symm_apply]
      change ((ihom R.obj).obj R.obj).δ 1 e_η_raw =
        η_map.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      have hδ1 : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
        ext j; fin_cases j; rfl
      have := SSet.yonedaEquiv_symm_app e_η_raw
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      simpa [e_η_raw, SimplicialObject.δ, hδ1] using this.symm
    rw [h1]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change (R.obj ◁ const0) ≫ η = (ρ_ R.obj).hom ≫ 𝟙 R.obj
    rw [Category.comp_id]
    exact (Iso.inv_comp_eq (ρ_ R.obj)).1 hη0
  have he_tgt : ((ihom R.obj).obj R.obj).δ 0 e_η_raw =
      SSet.unitHomEquiv ((ihom R.obj).obj R.obj) (MonoidalClosed.curry' (F ≫ G).hom) := by
    apply (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    have h1 : (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).symm
        (((ihom R.obj).obj R.obj).δ 0 e_η_raw) = const1 ≫ η_map := by
      apply (SSet.unitHomEquiv ((ihom R.obj).obj R.obj)).injective
      rw [Equiv.apply_symm_apply]
      change ((ihom R.obj).obj R.obj).δ 0 e_η_raw =
        η_map.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      have hδ0 : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
        ext j; fin_cases j; rfl
      have := SSet.yonedaEquiv_symm_app e_η_raw
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      simpa [e_η_raw, SimplicialObject.δ, hδ0] using this.symm
    rw [h1]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change (R.obj ◁ const1) ≫ η = (ρ_ R.obj).hom ≫ (F ≫ G).hom
    exact (Iso.inv_comp_eq (ρ_ R.obj)).1 hη1
  let e_η : SSet.Edge
      (SSet.unitHomEquiv ((ihom R.obj).obj R.obj) (MonoidalClosed.curry' (𝟙 R : R ⟶ R).hom))
      (SSet.unitHomEquiv ((ihom R.obj).obj R.obj) (MonoidalClosed.curry' (F ≫ G).hom)) :=
    SSet.Edge.mk e_η_raw he_src he_tgt
  -- Show `e_η` is a pointwise equivalence at every vertex `v : R.obj _⦋0⦌`.
  have he_pw : ∀ v : R.obj _⦋0⦌, EdgeIsEquivalence (internalHomEdgeApp e_η v) := by
    intro v
    refine edgeIsEquivalence_of_edge_eq (internalHomEdgeApp e_η v)
      (SSet.Edge.mk' ((internalHomEvaluationAtVertex R.obj R.obj v).app (op ⦋1⦌) e_η_raw))
      (castEndpoints_edge_ccf _ _ _) ?_
    apply fullSubcomplexOnVertices_edgeIsEquivalence_of_map
    -- Image in `(ihom Y).obj Q.obj` is a pointwise equivalence by `pointwiseEquivalence_isEquivalence`.
    apply pointwiseEquivalence_isEquivalence Y
    intro y
    -- Compute the evaluated edge in `Q.obj` via `yonedaEquiv`.
    let ev_edge_map : (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      η_map ≫ internalHomEvaluationAtVertex R.obj R.obj v ≫
        (relativeInternalHom W Q.obj).ι ≫ internalHomEvaluationAtVertex Y Q.obj y
    have hev_eq : (internalHomEvaluationAtVertex Y Q.obj y).app (op ⦋1⦌)
        (((SSet.Edge.mk' ((internalHomEvaluationAtVertex R.obj R.obj v).app (op ⦋1⦌) e_η_raw)).map
          (relativeInternalHom W Q.obj).ι).edge) = SSet.yonedaEquiv ev_edge_map := by
      dsimp only [ev_edge_map, e_η_raw]
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hev_map_eq : ev_edge_map =
        (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          K ≫ internalHomVertexMap Y Q.obj v.1 := by
      dsimp only [ev_edge_map, internalHomEvaluationAtVertex, internalHomVertexMap]
      -- First simplify `η_map ≫ ev_v` to `(λ_ Δ[1]).inv ≫ (v ⊗ₘ 𝟙 Δ[1]) ≫ η`.
      have h_evR : η_map ≫ (λ_ ((ihom R.obj).obj R.obj)).inv ≫
          ((SSet.unitHomEquiv R.obj).symm v ⊗ₘ 𝟙 _) ≫ (ihom.ev R.obj).app R.obj =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv R.obj).symm v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ η := by
        rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
            MonoidalCategory.whisker_exchange_assoc]
        have hcur : (R.obj ◁ η_map) ≫ (ihom.ev R.obj).app R.obj = η :=
          MonoidalClosed.uncurry_curry η
        rw [hcur, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      have h1_assoc :
          η_map ≫ ((λ_ ((ihom R.obj).obj R.obj)).inv ≫
            ((SSet.unitHomEquiv R.obj).symm v ⊗ₘ 𝟙 _) ≫ (ihom.ev R.obj).app R.obj) ≫
          (relativeInternalHom W Q.obj).ι ≫
          ((λ_ ((ihom Y).obj Q.obj)).inv ≫
            ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 _) ≫ (ihom.ev Y).app Q.obj) =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv R.obj).symm v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          η_amb ≫
          ((λ_ ((ihom Y).obj Q.obj)).inv ≫
            ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 _) ≫ (ihom.ev Y).app Q.obj) := by
        rw [← Category.assoc η_map, h_evR, Category.assoc, Category.assoc, ← Category.assoc η, hη_ι]
      rw [h1_assoc]
      -- Next simplify `η_amb ≫ ev_y` to `(λ_ Δ[1]).inv ≫ (y ⊗ₘ 𝟙 _) ≫ ψ`.
      have h_evY : η_amb ≫ (λ_ ((ihom Y).obj Q.obj)).inv ≫
          ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 _) ≫ (ihom.ev Y).app Q.obj =
          (λ_ _).inv ≫ ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 _) ≫ ψ := by
        rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
            MonoidalCategory.whisker_exchange_assoc]
        have hcur : (Y ◁ η_amb) ≫ (ihom.ev Y).app Q.obj = ψ :=
          MonoidalClosed.uncurry_curry ψ
        rw [hcur, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [h_evY]
      -- Both sides now evaluate on `U, ε` to `ev_Y (K(y, ε), v.1)`.
      have htrack : (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv R.obj).symm v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          (λ_ (R.obj ⊗ (Δ[1] : SSet.{u}))).inv ≫
          ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 _) ≫ swap_assoc ≫
          (K ⊗ₘ (relativeInternalHom W Q.obj).ι) =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          K ≫ (ρ_ Y).inv ≫ (Y ◁ (SSet.unitHomEquiv ((ihom Y).obj Q.obj)).symm v.1) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ε
        rfl
      have h_uncurry : MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom Y).obj Q.obj)).symm v.1) =
          (ρ_ Y).inv ≫ (Y ◁ (SSet.unitHomEquiv ((ihom Y).obj Q.obj)).symm v.1) ≫
            (ihom.ev Y).app Q.obj := rfl
      rw [h_uncurry]
      dsimp only [ψ]
      simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev Y).app Q.obj) htrack
    refine edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (SSet.yonedaEquiv ev_edge_map)) hev_eq ?_
    rw [hev_map_eq]
    have htrack_edge : SSet.yonedaEquiv
        ((λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv Y).symm y ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          K ≫ internalHomVertexMap Y Q.obj v.1) =
        (internalHomVertexMap Y Q.obj v.1).app (op ⦋1⦌)
          (K.app (op ⦋1⦌) (Y.σ (0 : Fin 1) y, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      congr 1
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply Prod.ext
      · change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = Y.map (SimplexCategory.σ (0 : Fin 1)).op y
        have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext a; fin_cases a <;> rfl
        rw [hconst]
      · rfl
    rw [htrack_edge]
    exact edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.mk' (K.app (op ⦋1⦌) (Y.σ (0 : Fin 1) y, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).map
        (internalHomVertexMap Y Q.obj v.1)) rfl
      ((mem_relativeInternalHom_zero_iff W Q.obj v.1).1 v.2 _ (hKW y))
  let unit : 𝟙 R ≅ F ≫ G := twoIsoOfInternalHomPointwiseEquivalence e_η he_pw
  let counit : G ≫ F ≅ 𝟙 FX := eqToIso hGF
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-! ## Section 3: Flatness of CoCartesian and Cartesian Fibrations -/

/-- Every constant simplex `const U ⦋n + 2⦌ i` lies in the inner horn `Λ[n + 2, k]`. -/
private lemma const_mem_innerHorn {n : ℕ} (k i : Fin (n + 3)) (hk0 : 0 < k)
    (hkn : k < Fin.last (n + 2)) (U : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋n + 2⦌ i) ∈
      (SSet.horn.{u} (n + 2) k).obj U := by
  -- Since `n + 3 ≥ 3`, there exists `j : Fin (n + 3)` with `j ≠ k` and `j ≠ i`.
  have hj_ex : ∃ j : Fin (n + 3), j ≠ k ∧ j ≠ i := by
    by_cases h0 : (0 : Fin (n + 3)) ≠ i
    · exact ⟨0, ne_of_lt hk0, h0⟩
    · push Not at h0
      refine ⟨Fin.last (n + 2), ne_of_gt hkn, ?_⟩
      rw [← h0]; exact ne_of_gt (lt_trans hk0 hkn)
  obtain ⟨j, hjk, hji⟩ := hj_ex
  exact horn_mem_of_missing _ j hjk (by rintro ⟨a, ha⟩; exact hji ha.symm)

/-- Pulling back `IsCoCartesianEdge` along any pullback square. -/
private lemma isCoCartesianEdge_of_pullback {P X Y Z : SSet.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) {u : P _⦋1⦌}
    (hu : IsCoCartesianEdge g (snd.app (op ⦋1⦌) u)) :
    IsCoCartesianEdge fst u := by
  unfold IsCoCartesianEdge at hu ⊢
  have hpbOp := hpb.map SSet.opFunctor.{u}
  exact IsCartesianEdge.of_pullback hpbOp hu

/-- Helper avoiding `whnf` unfolding of `ihom` / `relativeInternalHom` when extracting pointwise
values from `f ≫ g = v ≫ S.ι`. -/
private lemma comp_subcomplex_ι_app_apply {B X Y : SSet.{u}} {S : SSet.Subcomplex X}
    {f : B ⟶ Y} {g : Y ⟶ X} {v : B ⟶ (S : SSet.{u})}
    (h : f ≫ g = v ≫ S.ι) (U : SimplexCategoryᵒᵖ) (b : B.obj U) :
    g.app U (f.app U b) = (v.app U b).1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h U) b

/-- If `jM : M_Λ ⟶ M` is inner anodyne and every `W_rel`-marked edge of `M` lies in the image of
`jM`, then restriction `Fun^{W_rel}(M, Q) ⟶ Fun^{jM^* W_rel}(M_Λ, Q)` has the right lifting
property against all monomorphisms, hence is a bicategorical equivalence. -/
private lemma relativeInternalHom_precomp_isBicategoricalEquivalence
    {M M_Λ : SSet.{u}} (jM : M_Λ ⟶ M) (W_rel : EdgeMarking M)
    (hjM_anod : SSet.innerAnodyneExtensions jM)
    (hW_in : ∀ e : M _⦋1⦌, W_rel.marked e → ∃ eΛ : M_Λ _⦋1⦌, jM.app (op ⦋1⦌) eΛ = e)
    (Q : SSet.QCat.{u}) :
    haveI : SSet.Quasicategory Q.obj := Q.property
    haveI : SSet.Quasicategory (relativeInternalHom W_rel Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory W_rel Q.obj
    haveI : SSet.Quasicategory
        (relativeInternalHom (pullbackEdgeMarkingAlong jM W_rel) Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory (pullbackEdgeMarkingAlong jM W_rel) Q.obj
    ∃ R_res_hom : (relativeInternalHom W_rel Q.obj : SSet.{u}) ⟶
        (relativeInternalHom (pullbackEdgeMarkingAlong jM W_rel) Q.obj : SSet.{u}),
      R_res_hom ≫ (relativeInternalHom (pullbackEdgeMarkingAlong jM W_rel) Q.obj).ι =
        (relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp jM Q.obj ∧
      IsBicategoricalEquivalence
        (ObjectProperty.homMk R_res_hom :
          relativeInternalHomQCat W_rel Q.obj inferInstance ⟶
            relativeInternalHomQCat (pullbackEdgeMarkingAlong jM W_rel) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom M).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom M_Λ).obj Q.obj) := quasicategory_ihom
  let W_rel_Λ : EdgeMarking M_Λ := pullbackEdgeMarkingAlong jM W_rel
  have : SSet.Quasicategory (relativeInternalHom W_rel Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory W_rel Q.obj
  have : SSet.Quasicategory (relativeInternalHom W_rel_Λ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory W_rel_Λ Q.obj
  have hR_range : SSet.Subcomplex.range
      ((relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp jM Q.obj) ≤
      relativeInternalHom W_rel_Λ Q.obj := by
    rintro U _ ⟨s, rfl⟩ j
    change InvertsMarkedEdges W_rel_Λ
      (internalHomVertexMap M_Λ Q.obj
        (((ihom M_Λ).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop j).op
          ((internalHomPrecomp jM Q.obj).app U s.1)))
    rw [← NatTrans.naturality_apply (internalHomPrecomp jM Q.obj)
      (SimplexCategory.const ⦋0⦌ U.unop j).op s.1, internalHomVertexMap_precomp]
    intro e he
    exact edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.mk' (jM.app (op ⦋1⦌) e)).map
        (internalHomVertexMap M Q.obj
          (((ihom M).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop j).op s.1)))
      rfl (s.2 j (jM.app (op ⦋1⦌) e) he)
  let R_res_hom : (relativeInternalHom W_rel Q.obj : SSet.{u}) ⟶
      (relativeInternalHom W_rel_Λ Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift ((relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp jM Q.obj) hR_range
  have hR_res_ι : R_res_hom ≫ (relativeInternalHom W_rel_Λ Q.obj).ι =
      (relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp jM Q.obj :=
    SSet.Subcomplex.lift_ι _ _
  have hR_rlp : (monomorphisms SSet.{u}).rlp R_res_hom := by
    have hAmb : (monomorphisms SSet.{u}).rlp (internalHomPrecomp jM Q.obj) :=
      pre_innerAnodyne_mem_monomorphisms_rlp hjM_anod
    intro A B mono hMono
    constructor
    intro u v sq
    have : HasLiftingProperty mono (internalHomPrecomp jM Q.obj) := hAmb mono hMono
    have sqAmb : CommSq (u ≫ (relativeInternalHom W_rel Q.obj).ι) mono
        (internalHomPrecomp jM Q.obj) (v ≫ (relativeInternalHom W_rel_Λ Q.obj).ι) :=
      ⟨by rw [Category.assoc, ← hR_res_ι, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨⟨lAmb, hlAmb_left, hlAmb_right⟩⟩ := (hAmb mono hMono).sq_hasLift sqAmb
    have hlAmb_range : SSet.Subcomplex.range lAmb ≤ relativeInternalHom W_rel Q.obj := by
      rintro U _ ⟨b, rfl⟩ j
      intro e he
      obtain ⟨eΛ, heΛ_map⟩ := hW_in e he
      have heΛ_W : W_rel_Λ.marked eΛ := by
        change W_rel.marked (jM.app (op ⦋1⦌) eΛ)
        rw [heΛ_map]; exact he
      have hcomm_b : (internalHomPrecomp jM Q.obj).app U (lAmb.app U b) = (v.app U b).1 :=
        comp_subcomplex_ι_app_apply hlAmb_right U b
      have hv_inv : InvertsMarkedEdges W_rel_Λ
          (internalHomVertexMap M_Λ Q.obj
            (((ihom M_Λ).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop j).op
              ((internalHomPrecomp jM Q.obj).app U (lAmb.app U b)))) := by
        rw [hcomm_b]
        exact (v.app U b).2 j
      rw [← NatTrans.naturality_apply (internalHomPrecomp jM Q.obj)
        (SimplexCategory.const ⦋0⦌ U.unop j).op (lAmb.app U b),
        internalHomVertexMap_precomp] at hv_inv
      exact edgeIsEquivalence_of_edge_eq _
        ((SSet.Edge.mk' eΛ).map
          (jM ≫ internalHomVertexMap M Q.obj
            (((ihom M).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop j).op (lAmb.app U b))))
        (by
          change (internalHomVertexMap M Q.obj _).app (op ⦋1⦌) e =
            (internalHomVertexMap M Q.obj _).app (op ⦋1⦌) (jM.app (op ⦋1⦌) eΛ)
          rw [heΛ_map])
        (hv_inv eΛ heΛ_W)
    let l : B ⟶ (relativeInternalHom W_rel Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift lAmb hlAmb_range
    refine ⟨⟨l, ?_, ?_⟩⟩
    · apply (cancel_mono (relativeInternalHom W_rel Q.obj).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hlAmb_left
    · apply (cancel_mono (relativeInternalHom W_rel_Λ Q.obj).ι).1
      rw [Category.assoc, hR_res_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]; exact hlAmb_right
  exact ⟨R_res_hom, hR_res_ι,
    monoRLP_isBicategoricalEquivalence
      (ObjectProperty.homMk R_res_hom :
        relativeInternalHomQCat W_rel Q.obj inferInstance ⟶
          relativeInternalHomQCat W_rel_Λ Q.obj inferInstance)
      hR_rlp⟩

set_option maxHeartbeats 800000 in
/-- **Simplex inner-horn pullback stability for any coCartesian fibration** `q : E' ⟶ Δ[n + 2]`.
For any inner horn `Λ[n + 2, k] ↪ Δ[n + 2]` (`0 < k < n + 2`) and any quasicategory `Q`,
precomposition along `pullback Λ[n + 2, k].ι q ⟶ E'` is a bicategorical equivalence
`Fun(E', Q) ⟶ Fun(pullback Λ[n + 2, k].ι q, Q)`. -/
theorem simplex_horn_pullback_coCartesianFibration_isBicategoricalEquivalence
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E' : SSet.{u}} (q : E' ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E' _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E' _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E'.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let m := n + 2
  let M : SSet.{u} := (relSub (lowerFiberSub q) : SSet.{u})
  let M_Λ : SSet.{u} := (relSubHorn (lowerFiberSub q) k : SSet.{u})
  let jM : M_Λ ⟶ M := SSet.Subcomplex.homOfLE (fun _ _ hp ↦ hp.1)
  let E'_Λ : SSet.{u} := pullback (SSet.horn m k).ι q
  let jE : E'_Λ ⟶ E' := pullback.snd (SSet.horn m k).ι q
  have hjM_anod : SSet.innerAnodyneExtensions jM :=
    relSub_horn_mem_innerAnodyneExtensions k hk0 hkn (lowerFiberSub q)
  -- Obtain the simplicial coCartesian pushforward homotopy `H : M ⊗ Δ[1] ⟶ E'`.
  obtain ⟨H, hHq, hH0, hHdiag, hHco⟩ := exists_coCartesian_pushforward_homotopy q hcoCart
  -- Define the vertical-coCartesian marking `W_rel` on `M`.
  let W_rel : EdgeMarking M :=
    { marked := fun e ↦
        ∃ i : Fin (m + 1),
          e.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ∧
          IsCoCartesianEdge q e.1.2
      id_marked := fun v ↦ by
        refine ⟨(SSet.stdSimplex.objEquiv v.1.1).toOrderHom 0, ?_, ?_⟩
        · apply SSet.stdSimplex.ext; intro t
          change (SSet.stdSimplex.objEquiv v.1.1).toOrderHom
            ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t) = _
          have h0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom t = 0 := Fin.eq_zero _
          rw [h0]; rfl
        · exact isCoCartesianEdge_degenerate_over_stdSimplex q v.1.2 }
  -- Define `r : M ⟶ E'`, `i : E' ⟶ M`, and `K : M ⊗ Δ[1] ⟶ M`.
  let r : M ⟶ E' :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        H.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let p1 : (M ⊗ (Δ[1] : SSet.{u})).obj U :=
          (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))
        exact ConcreteCategory.congr_hom (H.naturality f) p1 }
  have hrq : ∀ {U : SimplexCategoryᵒᵖ} (p : M.obj U), q.app U (r.app U p) = p.1.1 := by
    intro U p
    let p1 : (M ⊗ (Δ[1] : SSet.{u})).obj U :=
      (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHq U) p1
    change q.app U (r.app U p) = (projH q).app U (p, _) at h1
    rw [h1]; apply SSet.stdSimplex.ext; intro t; rfl
  let i : E' ⟶ M := diagToRelSub q
  have hir : i ≫ r = 𝟙 E' := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
    exact hHdiag σ _
  let K : M ⊗ (Δ[1] : SSet.{u}) ⟶ M :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨(p.1.1.1, H.app U p), (mem_relSub_lowerFiberSub_iff q _).2 (fun t ↦ by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHq U) p
          change q.app U (H.app U p) = (projH q).app U p at h1
          rw [h1]
          change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            then (SSet.stdSimplex.objEquiv (q.app U p.1.1.2)).toOrderHom t
            else (SSet.stdSimplex.objEquiv p.1.1.1).toOrderHom t) ≤ _
          split_ifs
          · exact (mem_relSub_lowerFiberSub_iff q p.1.1).1 p.1.2 t
          · exact le_rfl)⟩
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact ConcreteCategory.congr_hom (H.naturality f) p }
  have hK0 : ∀ {U : SimplexCategoryᵒᵖ} (p : M.obj U),
      K.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = p := by
    intro U p; apply Subtype.ext; apply Prod.ext
    · rfl
    · exact hH0 p
  have hK1 : ∀ {U : SimplexCategoryᵒᵖ} (p : M.obj U),
      K.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) =
        i.app U (r.app U p) := by
    intro U p; apply Subtype.ext; apply Prod.ext
    · exact (hrq p).symm
    · rfl
  have hKW : ∀ v : M _⦋0⦌,
      W_rel.marked (K.app (op ⦋1⦌) (M.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
    intro v
    refine ⟨(SSet.stdSimplex.objEquiv v.1.1).toOrderHom 0, ?_, hHco v⟩
    apply SSet.stdSimplex.ext; intro t
    change (SSet.stdSimplex.objEquiv v.1.1).toOrderHom
      ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t) = _
    have h0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom t = 0 := Fin.eq_zero _
    rw [h0]; rfl
  have hW_r : ∀ f : E' ⟶ Q.obj, InvertsMarkedEdges W_rel (r ≫ f) := by
    intro f e ⟨i_idx, he1, he2⟩
    have hle : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) e.1.2)).toOrderHom t ≤ i_idx := by
      intro t
      have h := (mem_relSub_lowerFiberSub_iff q e.1).1 e.2 t
      rw [he1] at h; exact h
    obtain ⟨w, τ_L, τ_R, _, _, _, _, hL2, hL0, hL1, hR2, hR0, hR1⟩ :=
      coCartesian_square_edge_fiberwise_inverse q H hHq hH0 hHco i_idx e.1.2 hle he2
    have he_eq : e = ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx), e.1.2),
        (mem_relSub_lowerFiberSub_iff q _).2 hle⟩ := by
      apply Subtype.ext; apply Prod.ext; exact he1; rfl
    have hre_eq : r.app (op ⦋1⦌) e =
        H.app (op ⦋1⦌) (⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx), e.1.2),
          (mem_relSub_lowerFiberSub_iff q _).2 hle⟩,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
      exact congrArg
        (fun x : M _⦋1⦌ ↦ H.app (op ⦋1⦌) (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)))
        he_eq
    refine edgeIsEquivalence_of_edge_eq ((SSet.Edge.mk' e).map (r ≫ f))
      (SSet.Edge.mk' (f.app (op ⦋1⦌)
        (H.app (op ⦋1⦌) (⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx), e.1.2),
          (mem_relSub_lowerFiberSub_iff q _).2 hle⟩,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)))))
      (by change f.app (op ⦋1⦌) (r.app (op ⦋1⦌) e) = _; rw [hre_eq]; rfl) ?_
    exact edgeIsEquivalence_of_twoSimplex_witness
      (f.app (op ⦋1⦌) _) (f.app (op ⦋1⦌) w) (f.app (op ⦋2⦌) τ_L) (f.app (op ⦋2⦌) τ_R)
      (by rw [app_δ, hL2])
      (by rw [app_δ, hL0])
      (by rw [app_δ, hL1, ← app_σ, ← app_δ])
      (by rw [app_δ, hR2])
      (by rw [app_δ, hR0])
      (by rw [app_δ, hR1, ← app_σ, ← app_δ])
  have hF_full := relativeInternalHom_retract_isBicategoricalEquivalence
    i r hir W_rel K hK0 hK1 hKW Q hW_r
  -- Restrict `(i, r, K, W_rel)` to the inner horn `Λ[m, k]`.
  let W_rel_Λ : EdgeMarking M_Λ := pullbackEdgeMarkingAlong jM W_rel
  let i_Λ : E'_Λ ⟶ M_Λ :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨(q.app U (jE.app U x), jE.app U x),
          ⟨(i.app U (jE.app U x)).2, by
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := (SSet.horn m k).ι) (g := q)) U) x
            change ((SSet.horn m k).ι.app U ((pullback.fst (SSet.horn m k).ι q).app U x)) =
              q.app U (jE.app U x) at hcond
            rw [← hcond]; exact ((pullback.fst (SSet.horn m k).ι q).app U x).2⟩⟩
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom ((jE ≫ q).naturality f) x
        · exact ConcreteCategory.congr_hom (jE.naturality f) x }
  have hi_comm : i_Λ ≫ jM = jE ≫ i := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rfl
  let projM_Λ : M_Λ ⟶ (SSet.horn.{u} m k : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p.1.1, p.2.2⟩
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro p; rfl }
  let r_Λ : M_Λ ⟶ E'_Λ :=
    pullback.lift projM_Λ (jM ≫ r) (by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact (hrq (jM.app U p)).symm)
  have hr_comm : r_Λ ≫ jE = jM ≫ r := pullback.lift_snd _ _ _
  have hir_Λ : i_Λ ≫ r_Λ = 𝟙 E'_Λ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (SSet.horn m k).ι).1
      rw [Category.assoc]
      have hcond : pullback.fst (SSet.horn m k).ι q ≫ (SSet.horn m k).ι = jE ≫ q :=
        pullback.condition
      rw [hcond]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    · rw [Category.assoc, hr_comm, ← Category.assoc, hi_comm, Category.assoc, hir,
          Category.comp_id, Category.id_comp]
  let K_Λ : M_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ M_Λ :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨(K.app U (jM.app U p.1, p.2)).1, ⟨(K.app U (jM.app U p.1, p.2)).2, p.1.2.2⟩⟩
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply Subtype.ext; apply Prod.ext
        · rfl
        · let q1 : (M ⊗ (Δ[1] : SSet.{u})).obj U := (jM.app U p.1, p.2)
          exact ConcreteCategory.congr_hom (H.naturality f) q1 }
  have hK0_Λ : ∀ {U : SimplexCategoryᵒᵖ} (p : M_Λ.obj U),
      K_Λ.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = p := by
    intro U p; apply Subtype.ext; apply Prod.ext
    · rfl
    · exact hH0 (jM.app U p)
  have hK1_Λ : ∀ {U : SimplexCategoryᵒᵖ} (p : M_Λ.obj U),
      K_Λ.app U (p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) =
        i_Λ.app U (r_Λ.app U p) := by
    intro U p
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hi_comm U) (r_Λ.app U p)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hr_comm U) p
    change jM.app U (i_Λ.app U (r_Λ.app U p)) = i.app U (jE.app U (r_Λ.app U p)) at h1
    change jE.app U (r_Λ.app U p) = r.app U (jM.app U p) at h2
    apply Subtype.ext
    change (K.app U (jM.app U p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))).1 =
      (jM.app U (i_Λ.app U (r_Λ.app U p))).1
    rw [hK1 (jM.app U p), h1, h2]
  have hKW_Λ : ∀ v : M_Λ _⦋0⦌,
      W_rel_Λ.marked (K_Λ.app (op ⦋1⦌) (M_Λ.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
    intro v
    change W_rel.marked (K.app (op ⦋1⦌) (M.σ (0 : Fin 1) (jM.app (op ⦋0⦌) v),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    exact hKW (jM.app (op ⦋0⦌) v)
  have hW_r_Λ : ∀ f : E'_Λ ⟶ Q.obj, InvertsMarkedEdges W_rel_Λ (r_Λ ≫ f) := by
    intro f e he
    rcases he with ⟨i_idx, he1, he2⟩
    change e.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx) at he1
    change IsCoCartesianEdge q e.1.2 at he2
    have hle : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) e.1.2)).toOrderHom t ≤ i_idx := by
      intro t
      have h := (mem_relSub_lowerFiberSub_iff q e.1).1 e.2.1 t
      rw [he1] at h; exact h
    obtain ⟨w, τ_L, τ_R, hqr, hqw, hqL, hqR, hL2, hL0, hL1, hR2, hR0, hR1⟩ :=
      coCartesian_square_edge_fiberwise_inverse q H hHq hH0 hHco i_idx e.1.2 hle he2
    -- Lift `w`, `τ_L`, `τ_R` into `E'_Λ = pullback (horn m k).ι q` using `const_mem_innerHorn`.
    let liftToPB : ∀ {d : ℕ} (σ : E' _⦋d⦌),
        q.app (op ⦋d⦌) σ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋m⦌ i_idx) →
        E'_Λ _⦋d⦌ := fun {d} σ hqσ ↦
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋m⦌ i_idx),
          const_mem_innerHorn k i_idx hk0 hkn (op ⦋d⦌)⟩)
        (SSet.yonedaEquiv.symm σ)
        (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
          exact hqσ.symm))
    have hlift_snd : ∀ {d : ℕ} (σ : E' _⦋d⦌) (hqσ),
        jE.app (op ⦋d⦌) (liftToPB σ hqσ) = σ := by
      intro d σ hqσ
      dsimp only [liftToPB]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have hjE_inj : ∀ {d : ℕ} (x y : E'_Λ _⦋d⦌),
        jE.app (op ⦋d⦌) x = jE.app (op ⦋d⦌) y → x = y := by
      intro d x y hxy
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply (cancel_mono (SSet.horn m k).ι).1
        rw [Category.assoc, Category.assoc, pullback.condition]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        change q.app (op ⦋d⦌) (jE.app (op ⦋d⦌) x) = q.app (op ⦋d⦌) (jE.app (op ⦋d⦌) y)
        rw [hxy]
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        exact hxy
    let w_Λ : E'_Λ _⦋1⦌ := liftToPB w hqw
    let τL_Λ : E'_Λ _⦋2⦌ := liftToPB τ_L hqL
    let τR_Λ : E'_Λ _⦋2⦌ := liftToPB τ_R hqR
    have he_eq : jM.app (op ⦋1⦌) e =
        ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx), e.1.2),
          (mem_relSub_lowerFiberSub_iff q _).2 hle⟩ := by
      apply Subtype.ext; apply Prod.ext; exact he1; rfl
    have hrΛ_snd : jE.app (op ⦋1⦌) (r_Λ.app (op ⦋1⦌) e) =
        H.app (op ⦋1⦌) (⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋m⦌ i_idx), e.1.2),
          (mem_relSub_lowerFiberSub_iff q _).2 hle⟩,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hr_comm (op ⦋1⦌)) e
      change jE.app (op ⦋1⦌) (r_Λ.app (op ⦋1⦌) e) = r.app (op ⦋1⦌) (jM.app (op ⦋1⦌) e) at h1
      rw [h1]
      exact congrArg
        (fun x : M _⦋1⦌ ↦ H.app (op ⦋1⦌) (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)))
        he_eq
    have hL2_Λ : E'_Λ.δ 2 τL_Λ = r_Λ.app (op ⦋1⦌) e :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_L hqL, hL2, hrΛ_snd])
    have hL0_Λ : E'_Λ.δ 0 τL_Λ = w_Λ :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_L hqL, hlift_snd w hqw, hL0])
    have hL1_Λ : E'_Λ.δ 1 τL_Λ = E'_Λ.σ (0 : Fin 1) (E'_Λ.δ 1 (r_Λ.app (op ⦋1⦌) e)) :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_L hqL, hL1, ← hrΛ_snd, app_δ, app_σ])
    have hR2_Λ : E'_Λ.δ 2 τR_Λ = w_Λ :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_R hqR, hlift_snd w hqw, hR2])
    have hR0_Λ : E'_Λ.δ 0 τR_Λ = r_Λ.app (op ⦋1⦌) e :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_R hqR, hR0, hrΛ_snd])
    have hR1_Λ : E'_Λ.δ 1 τR_Λ = E'_Λ.σ (0 : Fin 1) (E'_Λ.δ 0 (r_Λ.app (op ⦋1⦌) e)) :=
      hjE_inj _ _ (by rw [← app_δ, hlift_snd τ_R hqR, hR1, ← hrΛ_snd, app_δ, app_σ])
    refine edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.mk' (f.app (op ⦋1⦌) (r_Λ.app (op ⦋1⦌) e))) rfl ?_
    exact edgeIsEquivalence_of_twoSimplex_witness
      (f.app (op ⦋1⦌) (r_Λ.app (op ⦋1⦌) e)) (f.app (op ⦋1⦌) w_Λ)
      (f.app (op ⦋2⦌) τL_Λ) (f.app (op ⦋2⦌) τR_Λ)
      (by rw [app_δ, hL2_Λ])
      (by rw [app_δ, hL0_Λ])
      (by rw [app_δ, hL1_Λ, ← app_σ, ← app_δ])
      (by rw [app_δ, hR2_Λ])
      (by rw [app_δ, hR0_Λ])
      (by rw [app_δ, hR1_Λ, ← app_σ, ← app_δ])
  have hF_horn := relativeInternalHom_retract_isBicategoricalEquivalence
    i_Λ r_Λ hir_Λ W_rel_Λ K_Λ hK0_Λ hK1_Λ hKW_Λ Q hW_r_Λ
  -- Show `R_res : Fun^{W_rel}(M, Q) ⟶ Fun^{W_rel_Λ}(M_Λ, Q)` has `(monomorphisms SSet).rlp`.
  have : SSet.Quasicategory ((ihom M).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom M_Λ).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W_rel Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory W_rel Q.obj
  have : SSet.Quasicategory (relativeInternalHom W_rel_Λ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory W_rel_Λ Q.obj
  obtain ⟨R_res_hom, hR_res_ι, hR_equiv⟩ :=
    relativeInternalHom_precomp_isBicategoricalEquivalence jM W_rel hjM_anod
      (fun e ⟨i_idx, he1, _⟩ ↦
        ⟨⟨e.1, ⟨e.2, by rw [he1]; exact const_mem_innerHorn k i_idx hk0 hkn (op ⦋1⦌)⟩⟩, rfl⟩)
      Q
  -- Close the commuting square by 2-out-of-3.
  have hsq :
      (ObjectProperty.homMk ((relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp i Q.obj) :
        relativeInternalHomQCat W_rel Q.obj inferInstance ⟶
          internalHomQCat E' Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp jE Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat E'_Λ Q.obj inferInstance) =
      (ObjectProperty.homMk R_res_hom :
        relativeInternalHomQCat W_rel Q.obj inferInstance ⟶
          relativeInternalHomQCat W_rel_Λ Q.obj inferInstance) ≫
      (ObjectProperty.homMk ((relativeInternalHom W_rel_Λ Q.obj).ι ≫ internalHomPrecomp i_Λ Q.obj) :
        relativeInternalHomQCat W_rel_Λ Q.obj inferInstance ⟶
          internalHomQCat E'_Λ Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change ((relativeInternalHom W_rel Q.obj).ι ≫ internalHomPrecomp i Q.obj) ≫
        internalHomPrecomp jE Q.obj =
      R_res_hom ≫ (relativeInternalHom W_rel_Λ Q.obj).ι ≫ internalHomPrecomp i_Λ Q.obj
    rw [← Category.assoc R_res_hom, hR_res_ι, Category.assoc, Category.assoc,
        internalHomPrecomp_comp, internalHomPrecomp_comp, hi_comm]
  exact IsBicategoricalEquivalence.of_comp_left hF_full (hsq ▸ hR_equiv.comp hF_horn)

/-- **Flatness of every coCartesian fibration**: if `p : E ⟶ B` is an inner fibration admitting
`p`-coCartesian lifts for all edges of `B`, then `pStarProdProj p Q.obj` is an inner fibration for
every quasicategory `Q`. -/
theorem pStarProdProj_innerFibration_of_coCartesianFibration
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (hcoCart : ∀ (e : B _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  apply VerticalFiberClosure.pStarProdProj_innerFibration_of_simplex_horn_pullback p Q
  intro n k hk0 hkn g
  let q := pullback.fst g p
  have : SSet.InnerFibration q :=
    ⟨SSet.innerFibrations.pullback_fst g p SSet.InnerFibration.mem⟩
  have hq_coCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : (pullback g p) _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : (pullback g p) _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ (pullback g p).δ 1 u = x ∧
        IsCoCartesianEdge q u := by
    intro e x hx
    have hpx : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) x) = B.δ 1 (g.app (op ⦋1⦌) e) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) x
      change g.app (op ⦋0⦌) (q.app (op ⦋0⦌) x) = p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) x) at h1
      rw [← h1, hx]
      exact NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op e
    obtain ⟨uE, huE_p, huE_d1, huE_co⟩ := hcoCart (g.app (op ⦋1⦌) e) ((pullback.snd g p).app (op ⦋0⦌) x) hpx
    let u : (pullback g p) _⦋1⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm uE) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        exact huE_p.symm))
    have hu_fst : q.app (op ⦋1⦌) u = e := by
      dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hu_snd : (pullback.snd g p).app (op ⦋1⦌) u = uE := by
      dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    refine ⟨u, hu_fst, ?_, isCoCartesianEdge_of_pullback (IsPullback.of_hasPullback g p) (hu_snd ▸ huE_co)⟩
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change q.app (op ⦋0⦌) ((pullback g p).δ 1 u) = q.app (op ⦋0⦌) x
      rw [hx, ← hu_fst]
      exact NatTrans.naturality_apply q (SimplexCategory.δ (1 : Fin 2)).op u
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).δ 1 u) = (pullback.snd g p).app (op ⦋0⦌) x
      rw [← huE_d1, ← hu_snd]
      exact NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (1 : Fin 2)).op u
  exact simplex_horn_pullback_coCartesianFibration_isBicategoricalEquivalence n k hk0 hkn q hq_coCart Q

/-- Helper: `IsCoCartesianEdge` for `SSet.opFunctor.map q ≫ eΔ.hom` from `IsCartesianEdge q`. -/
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

private def ihomOpDoubleIso_ccf (A : SSet.{u}) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
    opQCat (internalHomQCat A (opQCat Q).obj inferInstance) ≅
      internalHomQCat A.op Q.obj inferInstance :=
  ObjectProperty.isoMk _
    (ihomOpIso A Q.obj.op ≪≫ (ihom A.op).mapIso (SSet.opFunctorCompOpFunctorIso.app Q.obj))

private lemma ihomOpDoubleIso_ccf_natural {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
    opQCatMap
        (ObjectProperty.homMk (internalHomPrecomp f (opQCat Q).obj) :
          internalHomQCat B (opQCat Q).obj inferInstance ⟶
            internalHomQCat A (opQCat Q).obj inferInstance) ≫
      (ihomOpDoubleIso_ccf A Q).hom =
    (ihomOpDoubleIso_ccf B Q).hom ≫
      (ObjectProperty.homMk (internalHomPrecomp (SSet.opFunctor.map f) Q.obj) :
        internalHomQCat B.op Q.obj inferInstance ⟶
          internalHomQCat A.op Q.obj inferInstance) := by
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

private lemma isBicategoricalEquivalence_internalHomPrecomp_of_isIso_ccf
    {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat B Q.obj inferInstance ⟶
          internalHomQCat A Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let e : internalHomQCat B Q.obj inferInstance ≅ internalHomQCat A Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp f Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp (inv f) Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp f Q.obj ≫ internalHomPrecomp (inv f) Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.inv_hom_id]
        dsimp only [internalHomPrecomp]; simp
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (inv f) Q.obj ≫ internalHomPrecomp f Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.hom_inv_id]
        dsimp only [internalHomPrecomp]; simp }
  exact isBicategoricalEquivalence_of_qcatIso e

/-- **Simplex inner-horn pullback stability for any Cartesian fibration** `q : E' ⟶ Δ[n + 2]`
(exact dual of `simplex_horn_pullback_coCartesianFibration_isBicategoricalEquivalence` via
`SSet.opFunctor`). -/
theorem simplex_horn_pullback_cartesianFibration_isBicategoricalEquivalence
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E' : SSet.{u}} (q : E' ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (y : E' _⦋0⦌),
      q.app (op ⦋0⦌) y = (Δ[n + 2] : SSet.{u}).δ 0 e →
      ∃ u : E' _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E'.δ 0 u = y ∧ IsCartesianEdge q u)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
  let eΔ : ((Δ[n + 2] : SSet.{u}).op : SSet.{u}) ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.stdSimplex.opIso (SimplexCategory.mk (n + 2))
  let eH : ((SSet.horn.{u} (n + 2) k).op : SSet.{u}) ≅ SSet.horn.{u} (n + 2) k.rev :=
    hornOpIso (n + 2) k
  let qOp : E'.op ⟶ (Δ[n + 2] : SSet.{u}) := SSet.opFunctor.map q ≫ eΔ.hom
  have : SSet.InnerFibration (SSet.opFunctor.map q) := innerFibration_opFunctor q
  have : SSet.InnerFibration qOp := by
    let eArr : Arrow.mk qOp ≅ Arrow.mk (SSet.opFunctor.{u}.map q) :=
      Arrow.isoMk (Iso.refl E'.op) eΔ.symm (by simp [qOp])
    exact ⟨(SSet.innerFibrations.{u}.arrow_mk_iso_iff eArr).mpr SSet.InnerFibration.mem⟩
  have hqOp_coCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E'.op _⦋0⦌),
      qOp.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E'.op _⦋1⦌, qOp.app (op ⦋1⦌) u = e ∧ E'.op.δ 1 u = x ∧ IsCoCartesianEdge qOp u := by
    intro e x hx
    let e_orig : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := SSet.opObjEquiv (eΔ.inv.app (op ⦋1⦌) e)
    let y_orig : E' _⦋0⦌ := SSet.opObjEquiv x
    have hqy : q.app (op ⦋0⦌) y_orig = (Δ[n + 2] : SSet.{u}).δ 0 e_orig := by
      have h1 : (SSet.opFunctor.map q).app (op ⦋0⦌) x = eΔ.inv.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u}).δ 1 e) := by
        have hinv := congrArg (eΔ.inv.app (op ⦋0⦌)) hx
        have hcancel : eΔ.inv.app (op ⦋0⦌) (qOp.app (op ⦋0⦌) x) = (SSet.opFunctor.map q).app (op ⦋0⦌) x := by
          change (SSet.opFunctor.map q ≫ eΔ.hom ≫ eΔ.inv).app (op ⦋0⦌) x = _
          rw [eΔ.hom_inv_id, Category.comp_id]
        rw [← hcancel]; exact hinv
      have hnat : eΔ.inv.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u}).δ 1 e) =
          (Δ[n + 2] : SSet.{u}).op.δ 1 (eΔ.inv.app (op ⦋1⦌) e) :=
        (app_δ eΔ.inv (1 : Fin 2) e).symm
      rw [hnat] at h1
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
        ext a; fin_cases a; rfl
      have h2 := congrArg SSet.opObjEquiv h1
      change q.app (op ⦋0⦌) y_orig =
        (Δ[n + 2] : SSet.{u}).map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op e_orig at h2
      rw [hrev] at h2
      exact h2
    obtain ⟨u_orig, hu_q, hu_d0, hu_cart⟩ := hCart e_orig y_orig hqy
    let u : E'.op _⦋1⦌ := SSet.opObjEquiv.symm u_orig
    refine ⟨u, ?_, ?_, isCoCartesianEdge_op_comp_iso q eΔ (by simpa [u] using hu_cart)⟩
    · change eΔ.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm (q.app (op ⦋1⦌) u_orig)) = e
      rw [hu_q]; dsimp only [e_orig]; rw [Equiv.symm_apply_apply]
      change (eΔ.inv ≫ eΔ.hom).app (op ⦋1⦌) e = e
      rw [eΔ.inv_hom_id]; rfl
    · apply SSet.opObjEquiv.injective
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
        ext a; fin_cases a; rfl
      change E'.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op u_orig = y_orig
      rw [hrev]; exact hu_d0
  have hkrev0 : 0 < k.rev := by
    change 0 < k.rev.val; rw [Fin.val_rev]; have : k.val < n + 2 := hkn; omega
  have hkrevn : k.rev < Fin.last (n + 2) := by
    change k.rev.val < n + 2; rw [Fin.val_rev]; have : 0 < k.val := hk0; omega
  have hCoCart := simplex_horn_pullback_coCartesianFibration_isBicategoricalEquivalence
    n k.rev hkrev0 hkrevn qOp hqOp_coCart (opQCat Q)
  have hCoCartOp := isBicategoricalEquivalence_opQCatMap hCoCart
  have hMapOp : IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
          Q.obj) :
        internalHomQCat E'.op.op Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) := by
    have heq :
        (ObjectProperty.homMk
          (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
            Q.obj) :
          internalHomQCat E'.op.op Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) =
        (ihomOpDoubleIso_ccf E'.op Q).inv ≫
          opQCatMap
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) (opQCat Q).obj) :
              internalHomQCat E'.op (opQCat Q).obj inferInstance ⟶
                internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp)
                  (opQCat Q).obj inferInstance) ≫
          (ihomOpDoubleIso_ccf (pullback (SSet.horn (n + 2) k.rev).ι qOp) Q).hom :=
      (Iso.eq_inv_comp (ihomOpDoubleIso_ccf E'.op Q)).2
        (ihomOpDoubleIso_ccf_natural (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) Q).symm
    rw [heq]
    exact (isBicategoricalEquivalence_of_qcatIso (ihomOpDoubleIso_ccf E'.op Q).symm).comp
      (hCoCartOp.comp (isBicategoricalEquivalence_of_qcatIso _))
  let eE : E'.op.op ≅ E' := SSet.opFunctorCompOpFunctorIso.app E'
  let eΔ2 : (Δ[n + 2] : SSet.{u}).op ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.opFunctor.mapIso eΔ.symm ≪≫ SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})
  let eH2 : (SSet.horn.{u} (n + 2) k.rev : SSet.{u}).op ≅ (SSet.horn.{u} (n + 2) k : SSet.{u}) :=
    SSet.opFunctor.mapIso eH.symm ≪≫
      SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})
  have hsq_q : eE.hom ≫ q = SSet.opFunctor.map qOp ≫ eΔ2.hom := by
    dsimp only [eE, qOp, eΔ2]
    rw [Functor.map_comp, Iso.trans_hom, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map eΔ.hom)]
    change (SSet.opFunctorCompOpFunctorIso.hom.app E') ≫ q =
      SSet.opFunctor.map (SSet.opFunctor.map q) ≫
        (SSet.opFunctor.map eΔ.hom ≫ SSet.opFunctor.map eΔ.inv) ≫ _
    rw [← Functor.map_comp, eΔ.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality q).symm
  have hsq_h : eH2.hom ≫ (SSet.horn (n + 2) k).ι =
      SSet.opFunctor.map (SSet.horn (n + 2) k.rev).ι ≫ eΔ2.hom := by
    dsimp only [eH2, eΔ2]
    have hnat : (SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})).hom ≫
        (SSet.horn (n + 2) k).ι =
        SSet.opFunctor.map (SSet.opFunctor.map (SSet.horn.{u} (n + 2) k).ι) ≫
          (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom :=
      (SSet.opFunctorCompOpFunctorIso.hom.naturality (SSet.horn.{u} (n + 2) k).ι).symm
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hnat, ← Category.assoc, ← Category.assoc]
    congr 1
  let pbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.horn (n + 2) k.rev).ι qOp))
      (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
      (SSet.opFunctor.map (SSet.horn (n + 2) k.rev).ι)
      (SSet.opFunctor.map qOp) :=
    (IsPullback.of_hasPullback (SSet.horn (n + 2) k.rev).ι qOp).map SSet.opFunctor.{u}
  let ePB : (pullback (SSet.horn (n + 2) k.rev).ι qOp).op ≅
      pullback (SSet.horn (n + 2) k).ι q :=
    (IsPullback.of_iso pbOp (Iso.refl _) eH2 eE eΔ2
      (fst' := SSet.opFunctor.map (pullback.fst (SSet.horn (n + 2) k.rev).ι qOp) ≫ eH2.hom)
      (snd' := SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) ≫ eE.hom)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (by simpa using hsq_h.symm) (by simpa using hsq_q.symm)).isoPullback
  have hcomm : ePB.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι q =
      SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) ≫ eE.hom :=
    IsPullback.isoPullback_hom_snd _
  have hcomp :
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp ePB.hom Q.obj) :
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecomp eE.hom Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat E'.op.op Q.obj inferInstance) ≫
      (ObjectProperty.homMk
        (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
          Q.obj) :
        internalHomQCat E'.op.op Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj ≫
        internalHomPrecomp ePB.hom Q.obj =
      internalHomPrecomp eE.hom Q.obj ≫
        internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp)) Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hcomm]
  have : IsIso eE.hom := Iso.isIso_hom eE
  have : IsIso ePB.hom := Iso.isIso_hom ePB
  exact IsBicategoricalEquivalence.of_comp_right
    (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_ccf ePB.hom Q)
    (hcomp ▸ (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_ccf eE.hom Q).comp hMapOp)

/-- **Flatness of every Cartesian fibration**: if `p : E ⟶ B` is an inner fibration admitting
`p`-Cartesian lifts for all edges of `B`, then `pStarProdProj p Q.obj` is an inner fibration for
every quasicategory `Q`. -/
theorem pStarProdProj_innerFibration_of_cartesianFibration
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (hCart : ∀ (e : B _⦋1⦌) (y : E _⦋0⦌),
      p.app (op ⦋0⦌) y = B.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  apply VerticalFiberClosure.pStarProdProj_innerFibration_of_simplex_horn_pullback p Q
  intro n k hk0 hkn g
  let q := pullback.fst g p
  have : SSet.InnerFibration q :=
    ⟨SSet.innerFibrations.pullback_fst g p SSet.InnerFibration.mem⟩
  have hq_Cart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (y : (pullback g p) _⦋0⦌),
      q.app (op ⦋0⦌) y = (Δ[n + 2] : SSet.{u}).δ 0 e →
      ∃ u : (pullback g p) _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ (pullback g p).δ 0 u = y ∧
        IsCartesianEdge q u := by
    intro e y hy
    have hpy : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) y) = B.δ 0 (g.app (op ⦋1⦌) e) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) y
      change g.app (op ⦋0⦌) (q.app (op ⦋0⦌) y) = p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) y) at h1
      rw [← h1, hy]
      exact NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op e
    obtain ⟨uE, huE_p, huE_d0, huE_cart⟩ := hCart (g.app (op ⦋1⦌) e) ((pullback.snd g p).app (op ⦋0⦌) y) hpy
    let u : (pullback g p) _⦋1⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm uE) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        exact huE_p.symm))
    have hu_fst : q.app (op ⦋1⦌) u = e := by
      dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hu_snd : (pullback.snd g p).app (op ⦋1⦌) u = uE := by
      dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    refine ⟨u, hu_fst, ?_, IsCartesianEdge.of_pullback (IsPullback.of_hasPullback g p) (hu_snd ▸ huE_cart)⟩
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change q.app (op ⦋0⦌) ((pullback g p).δ 0 u) = q.app (op ⦋0⦌) y
      rw [hy, ← hu_fst]
      exact NatTrans.naturality_apply q (SimplexCategory.δ (0 : Fin 2)).op u
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).δ 0 u) = (pullback.snd g p).app (op ⦋0⦌) y
      rw [← huE_d0, ← hu_snd]
      exact NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (0 : Fin 2)).op u
  exact simplex_horn_pullback_cartesianFibration_isBicategoricalEquivalence n k hk0 hkn q hq_Cart Q

/-! ## Section 4: Instantiations for `vfMarkedPStarProdProj` and Roof Projections (`hInner.1`) -/

/-- **Flatness of `vfMarkedPStarProdProj` for any coCartesian fibration**:
if `p : E ⟶ B` is an inner fibration admitting `p`-coCartesian lifts for all edges of `B`,
then for any edge marking `W` on `E` and any quasicategory `Q`,
`vfMarkedPStarProdProj W p Q.obj` is an inner fibration. -/
theorem vfMarkedPStarProdProj_innerFibration_of_coCartesianFibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) [SSet.InnerFibration p]
    (hcoCart : ∀ (e : B _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (VerticalFiberClosure.vfMarkedPStarProdProj W p Q.obj) :=
  VerticalFiberClosure.vfMarkedPStarProdProj_innerFibration W p Q.obj
    (pStarProdProj_innerFibration_of_coCartesianFibration p hcoCart Q)

/-- **Flatness of `vfMarkedPStarProdProj` for any Cartesian fibration**:
if `p : E ⟶ B` is an inner fibration admitting `p`-Cartesian lifts for all edges of `B`,
then for any edge marking `W` on `E` and any quasicategory `Q`,
`vfMarkedPStarProdProj W p Q.obj` is an inner fibration. -/
theorem vfMarkedPStarProdProj_innerFibration_of_cartesianFibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) [SSet.InnerFibration p]
    (hCart : ∀ (e : B _⦋1⦌) (y : E _⦋0⦌),
      p.app (op ⦋0⦌) y = B.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (VerticalFiberClosure.vfMarkedPStarProdProj W p Q.obj) :=
  VerticalFiberClosure.vfMarkedPStarProdProj_innerFibration W p Q.obj
    (pStarProdProj_innerFibration_of_cartesianFibration p hCart Q)

/-- **`hInner.1` for `underSliceLeftRoofRightEval` (saturated marking)**:
if `p := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x` admits `p`-coCartesian
lifts for all edges of `A`, then `pStarProdProj p Q.obj` is an inner fibration for every
quasicategory `Q` — matching the first conjunct of `hInner` in
`underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`. -/
theorem pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hcoCart :
      let p := UnderSliceLeftRoofFibration.underSliceLeftRoofRightEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (UnderSliceLocalization.underSliceLeftRoof A
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (UnderSliceLeftRoofFibration.underSliceLeftRoofRightEval A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        Q.obj) := by
  have : SSet.InnerFibration
      (UnderSliceLeftRoofFibration.underSliceLeftRoofRightEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x) :=
    (LeftRoofRightPullbackEquiv.underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x).innerFibration
  exact pStarProdProj_innerFibration_of_coCartesianFibration _ hcoCart Q

/-- Marked variant of `pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts`
for `vfMarkedPStarProdProj` with `underSliceLeftRoofMarking`. -/
theorem vfMarkedPStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hcoCart :
      let p := UnderSliceLeftRoofFibration.underSliceLeftRoofRightEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (UnderSliceLocalization.underSliceLeftRoof A
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (VerticalFiberClosure.vfMarkedPStarProdProj
        (UnderSliceLocalization.underSliceLeftRoofMarking A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        (UnderSliceLeftRoofFibration.underSliceLeftRoofRightEval A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        Q.obj) :=
  VerticalFiberClosure.vfMarkedPStarProdProj_innerFibration _ _ Q.obj
    (pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts ell x hcoCart Q)

/-- **`hInner.1` for `overSliceRightRoofLeftEval` (saturated marking)**:
if `p := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x` admits `p`-Cartesian lifts
for all edges of `A`, then `pStarProdProj p Q.obj` is an inner fibration for every quasicategory
`Q` — matching the first conjunct of `hInner` in
`overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`. -/
theorem pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hCart :
      let p := UnderSliceLeftRoofFibration.overSliceRightRoofLeftEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (UnderSliceLocalization.overSliceRightRoof A
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x).δ 0 u = v ∧
          IsCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (UnderSliceLeftRoofFibration.overSliceRightRoofLeftEval A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        Q.obj) := by
  have : SSet.InnerFibration
      (UnderSliceLeftRoofFibration.overSliceRightRoofLeftEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x) :=
    (LeftRoofRightPullbackEquiv.overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x).innerFibration
  exact pStarProdProj_innerFibration_of_cartesianFibration _ hCart Q

/-- Marked variant of `pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts`
for `vfMarkedPStarProdProj` with `overSliceRightRoofMarking`. -/
theorem vfMarkedPStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hCart :
      let p := UnderSliceLeftRoofFibration.overSliceRightRoofLeftEval A
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (UnderSliceLocalization.overSliceRightRoof A
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x).δ 0 u = v ∧
          IsCartesianEdge p u)
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (VerticalFiberClosure.vfMarkedPStarProdProj
        (UnderSliceLocalization.overSliceRightRoofMarking A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        (UnderSliceLeftRoofFibration.overSliceRightRoofLeftEval A
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell) x)
        Q.obj) :=
  VerticalFiberClosure.vfMarkedPStarProdProj_innerFibration _ _ Q.obj
    (pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts ell x hCart Q)

end Infinity
end LeanLCAExactChallenge
