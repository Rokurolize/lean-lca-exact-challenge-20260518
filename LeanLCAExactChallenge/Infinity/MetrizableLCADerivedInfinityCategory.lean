/-
Copyright (c) 2026 LeanLCAExactChallenge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStrictCorners
import LeanLCAExactChallenge.Infinity.QCatLocallyConstantFibrationDescent
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofCoCartesianClosure
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransferFull

/-!
# Unconditional Bounded Derived Infinity-Category of `MetrizableLCA`

This module closes Stage 4 unconditionally by combining the three verified pillars:
1. `MetrizableDGDirectStrictCorners`: strict corner input `directDGStrictCornerInputRelaxed`.
2. `QCatLocallyConstantFibrationDescent`: over-`A` to over-`L` descent equivalences from
   smoothness/properness and coCartesian/Cartesian lifts over `Δ[1]`.
3. `MetrizableDGDirectRoofCoCartesianClosure`: global coCartesian/Cartesian lifts on the
   Level-0 and Level-1 direct-DG roof projections and the final packaging reduction
   `metrizableLCABoundedDerivedInfinityCategory_of_strict_and_overADescent`.

To discharge the remaining over-slice / under-slice smoothness and properness hypotheses
unconditionally, we establish Lurie HTT 4.1.2.15 in the `allEdges`-localization setting:
- Every coCartesian fibration is proper (pulling back any right anodyne map is an
  `allEdges`-localization equivalence).
- Dually, every Cartesian fibration is smooth (pulling back any left anodyne map is an
  `allEdges`-localization equivalence).

## Main Definitions

- `LeanLCAExactChallenge.Infinity.metrizableLCABoundedDerivedInfinityCategory`:
  the unconditional (zero-hypothesis) `MetrizableLCABoundedDerivedInfinityCategory` package
  for `D^b(MetrizableLCA, E)`.
- `LeanLCAExactChallenge.Infinity.metrizableEquivalenceForcingQCat_stableSquareCalculus` and
  `LeanLCAExactChallenge.Infinity.metrizableEquivalenceForcingQCat_stableInfinityStructure`:
  unconditional transfer of the stable square calculus and stable infinity-category structure
  to the ordinary localization carrier `metrizableEquivalenceForcingQCat`.
- `LeanLCAExactChallenge.Infinity.ordinaryCategoryEquivHomotopyVerdierCategory`,
  `LeanLCAExactChallenge.Infinity.hoDerivedQCatEquivHomotopyVerdierCategory`, and
  `LeanLCAExactChallenge.Infinity.ordinaryCategory_isTriangulated`:
  unconditional equivalence `OrdinaryCategory ≌ HomotopyVerdierCategory`,
  `Ho(D^b(MetrizableLCA, E)) ≌ HomotopyVerdierCategory`, and transported triangulated
  category structure on `OrdinaryCategory`.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite Simplicial SSet
open scoped Simplicial MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.RoofFiberGroupoidification
open LeanLCAExactChallenge.Infinity.LeftFibration
open LeanLCAExactChallenge.Infinity.RightFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceCalculusOfFractions
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.IteratedVerticalHypotheses
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge
open LeanLCAExactChallenge.Infinity.DirectBridgeRelaxed
open LeanLCAExactChallenge.Infinity.DirectArrowLocalizationClosure
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.LocallyConstantFibrationDescent
open LeanLCAExactChallenge.Infinity.DirectRoofCoCartesianClosure
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

attribute [local instance] SSet.QCat.bicategory
local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property
local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

namespace LeanLCAExactChallenge
namespace Infinity

/-!
### Section 1: CoCartesian Pushforward Retraction over `Fin.last`-Closed Subcomplexes of `Δ[n + 1]`

Generalizes the coCartesian pushforward homotopy over `Δ[1]` to any subcomplex
`S : SSet.Subcomplex (Δ[n + 1])` that contains `Fin.last (n + 1)` and is closed under
`(x, ε) ↦ (t ↦ if ε t = 0 then x t else Fin.last (n + 1))`.
Applied to `S = ⊤` and `S = Λ[n + 1, n + 1]`, this yields that the fiber inclusion over
`Fin.last (n + 1)` belongs to `rightAnodyneExtensions`.
-/

section Section1

private lemma isCoCartesianEdge_of_pullback_fin {E B B' : SSet.{u}}
    (q : E ⟶ B) (i : B' ⟶ B) [Mono i] {u : (pullback i q) _⦋1⦌}
    (hu : IsCoCartesianEdge q ((pullback.snd i q).app (op ⦋1⦌) u)) :
    IsCoCartesianEdge (pullback.fst i q) u := by
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hsq h01
  have hsq' : (f ≫ pullback.snd i q) ≫ q = (SSet.horn (n + 2) 0).ι ≫ (g ≫ i) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsq, Category.assoc]
  have h01' : specialLeftHornEdge (f ≫ pullback.snd i q) =
      (pullback.snd i q).app (op ⦋1⦌) u := by
    rw [← h01]; rfl
  obtain ⟨l, hl_left, hl_right⟩ :=
    (isCoCartesianEdge_iff_leftHorn q _).1 hu n (f ≫ pullback.snd i q) (g ≫ i) hsq' h01'
  refine ⟨pullback.lift g l hl_right.symm, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]; exact hsq.symm
    · rw [Category.assoc, pullback.lift_snd]; exact hl_left
  · exact pullback.lift_fst _ _ _

private lemma sset_map_comp_apply_fin {X : SSet.{u}} {U V W : SimplexCategoryᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (x : X.obj U) :
    X.map g (X.map f x) = X.map (f ≫ g) x := by
  rw [X.map_comp]; rfl

private lemma isPushout_subcomplex_of_monic_cover_fin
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
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } : (K : SSet.{u}) ⟶
             (A : SSet.{u}))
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
    change (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩ else _) = sc.inl.app U x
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
      have hy' : Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx) = y :=
        htMap_inj (Classical.choose_spec (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))
      rw [hy']
  · intro m hm1 hm2
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
      else sc.inr.app U (Classical.choose (hsurj x hx)))
    by_cases hx : x.1 ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      let y := Classical.choose (hsurj x hx)
      have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
      have hm2y := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U) y
      have hxeq : x = ⟨tMap.app U y, htMap_mem_B y⟩ := Subtype.ext hy.symm
      exact (congrArg (m.app U) hxeq).trans hm2y

private lemma simplex_epi_factor_fin {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ (c : ℕ) (_ : c ≤ b) (e : ⦋a⦌ ⟶ ⦋c⦌) (_ : Epi e) (m : ⦋c⦌ ⟶ ⦋b⦌),
      f = e ≫ m ∧ (¬ Epi f → c < b) := by
  classical
  let S : Finset (Fin (b + 1)) := Finset.univ.image f.toOrderHom
  have hSne : S.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  let c : ℕ := S.card - 1
  have hc : S.card = c + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hSne)).symm
  have hc_le : c ≤ b := by
    have hle : S.card ≤ b + 1 := by simpa using (Finset.card_le_univ S)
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
      intro hmem; rcases Finset.mem_image.1 hmem with ⟨t, _, ht⟩; exact hj t ht
    have hlt : S.card < (Finset.univ : Finset (Fin (b + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq ↦
        hjS (heq ▸ Finset.mem_univ j)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega

private lemma quasicategory_stdSimplex_fin (m : ℕ) : SSet.Quasicategory (Δ[m] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve m).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve m).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma isCoCartesianEdge_degenerate_over_stdSimplex_fin
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (x : E' _⦋0⦌) :
    IsCoCartesianEdge q (E'.σ (0 : Fin 1) x) := by
  have : SSet.Quasicategory (Δ[m] : SSet.{u}) := quasicategory_stdSimplex_fin m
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

private def prismShuffleFst_fin (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin (d + 1) :=
  if _ : x.val ≤ j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private def prismShuffleSnd_fin (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin 2 :=
  if x.val ≤ j.val then 0 else 1

private def prismShuffle_fin (d : ℕ) (j : Fin (d + 1)) :
    (Δ[d + 1] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let α : ⦋d + 1⦌ ⟶ ⦋d⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleFst_fin d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleFst_fin]
          split_ifs with ha hb hb <;> simp only [Fin.le_def] at hab ⊢ <;> omega⟩
  let β : ⦋d + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleSnd_fin d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleSnd_fin]
          split_ifs with ha hb hb
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso; exact ha (le_trans (Fin.le_def.1 hab) hb)
          · exact le_rfl⟩
  { app := fun U ↦ TypeCat.ofHom fun s ↦
      ((SSet.stdSimplex.map α).app U s, (SSet.stdSimplex.map β).app U s)
    naturality := fun U V φ ↦ by
      apply ConcreteCategory.hom_ext; intro s
      exact Prod.ext rfl rfl }

private def prismBaseSub_fin (d : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1 ∈ (SSet.boundary.{u} d).obj U }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hb
    · left; intro t; exact h0 (φ.unop.toOrderHom t)
    · right; exact (SSet.boundary.{u} d).map φ hb

private def prismFilt_fin (d r : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p ∈ (prismBaseSub_fin.{u} d).obj U ∨
      ∃ (j : Fin (d + 1)), d + 1 ≤ j.val + r ∧
        ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle_fin.{u} d j).app U s = p }
  map {_U _V} φ _p hp := by
    rcases hp with hb | ⟨j, hj, s, rfl⟩
    · exact Or.inl ((prismBaseSub_fin.{u} d).map φ hb)
    · refine Or.inr ⟨j, hj, (Δ[d + 1] : SSet.{u}).map φ s, ?_⟩
      exact ConcreteCategory.congr_hom ((prismShuffle_fin.{u} d j).naturality φ) s

private lemma prismLift_of_coCartesian_fin
    {d : ℕ} (hd : 1 ≤ d) {E' B : SSet.{u}} (q : E' ⟶ B) [SSet.InnerFibration q]
    (u : (prismBaseSub_fin.{u} d : SSet.{u}) ⟶ E')
    (v : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hcomm : u ≫ q = (prismBaseSub_fin.{u} d).ι ≫ v)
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
      (prismBaseSub_fin.{u} d).ι ≫ l = u ∧ l ≫ q = v := by
  classical
  have hshuf_inj : ∀ (j : Fin (d + 1)) {U : SimplexCategoryᵒᵖ}
      {s₁ s₂ : (Δ[d + 1] : SSet.{u}).obj U},
      (prismShuffle_fin.{u} d j).app U s₁ = (prismShuffle_fin.{u} d j).app U s₂ → s₁ = s₂ := by
    intro j U s₁ s₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply SSet.stdSimplex.ext; intro t
    have hf1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h1
    have hf2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h2
    change prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf1
    change prismShuffleSnd_fin d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleSnd_fin d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf2
    dsimp only [prismShuffleFst_fin, prismShuffleSnd_fin] at hf1 hf2
    change (SSet.stdSimplex.objEquiv s₁).toOrderHom t = (SSet.stdSimplex.objEquiv s₂).toOrderHom t
    apply Fin.ext
    split_ifs at hf1 hf2 with c1 c2 c2 <;> simp only [Fin.ext_iff] at hf1 hf2
    · exact hf1
    · exact absurd hf2 (by decide)
    · exact absurd hf2 (by decide)
    · omega
  have hfilt_zero : prismFilt_fin.{u} d 0 = prismBaseSub_fin.{u} d := by
    ext U p; constructor
    · rintro (hp | ⟨j, hj, _⟩)
      · exact hp
      · omega
    · exact Or.inl
  have hfilt_top : prismFilt_fin.{u} d (d + 1) = ⊤ := by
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
              exact Nat.add_le_add_right ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
                1⟩)
          refine ⟨s, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
            change (prismShuffleFst_fin d 0 (sFun t)).val =
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [prismShuffleFst_fin, sFun]; simp
          · apply SSet.stdSimplex.ext; intro t
            change (if ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val +
              1 ≤ 0 then (0 : Fin 2) else 1) =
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
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) :=
                by omega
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
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) :=
                by omega
              simp only [ht, ↓reduceIte, hnot]
              have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
              dsimp only [SimplexCategory.len_mk] at hlt
              apply Fin.ext
              have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val ≠ 0 :=
                fun h ↦ ht (Fin.ext h)
              omega
  have hstep : ∀ (r : ℕ), r ≤ d + 1 →
      ∃ L : (prismFilt_fin.{u} d r : SSet.{u}) ⟶ E',
        SSet.Subcomplex.homOfLE (show prismBaseSub_fin.{u} d ≤ prismFilt_fin.{u} d r from
          fun _ _ hp ↦ Or.inl hp) ≫ L = u ∧
        L ≫ q = (prismFilt_fin.{u} d r).ι ≫ v := by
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
      have hle : prismFilt_fin.{u} d r ≤ prismFilt_fin.{u} d (r + 1) := fun _ _ hp ↦ by
        rcases hp with hb | ⟨i, hi, s, hs⟩
        · exact Or.inl hb
        · exact Or.inr ⟨i, by omega, s, hs⟩
      have hmem_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle_fin.{u} d j).app U s ∈ (prismFilt_fin.{u} d (r + 1)).obj U := fun s ↦
        Or.inr ⟨j, by dsimp only [j]; omega, s, rfl⟩
      have hmem_prev_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle_fin.{u} d j).app U s ∈ (prismFilt_fin.{u} d r).obj U ↔
            s ∈ (SSet.horn.{u} (d + 1) j').obj U := by
        intro U s
        rw [SSet.mem_horn_iff_notMem_range]
        constructor
        · intro hp
          rcases hp with (h0 | hb) | ⟨i, hi, s', hs'⟩
          · refine ⟨Fin.last (d + 1), by simp [j', j, Fin.ext_iff]; omega, ?_⟩
            rintro ⟨t, ht⟩
            have h0t := h0 t
            change prismShuffleSnd_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 at h0t
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = Fin.last (d + 1) := ht
            rw [ht'] at h0t
            dsimp only [prismShuffleSnd_fin] at h0t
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
              change prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
              have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                  ⟨a.val, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
              rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_fin]; simp [le_of_lt haj]
            · by_cases haeq : a.val = j.val
              · refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_fin]; simp [haeq]
              · refine ⟨⟨a.val + 1, by omega⟩, by simp [j', Fin.ext_iff]; omega, ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨a.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_fin]
                have hnot : ¬ (a.val + 1 ≤ j.val) := by omega
                simp [hnot]
          · have hij : j.val < i.val := by dsimp only [j] at *; omega
            refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
            rintro ⟨t, ht⟩
            have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom t) hs'
            have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom t) hs'
            change prismShuffleFst_fin d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h1
            change prismShuffleSnd_fin d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleSnd_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h2
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
            rw [ht'] at h1 h2
            dsimp only [prismShuffleFst_fin, prismShuffleSnd_fin] at h1 h2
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
                change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2)
                  else 1) = 0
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
                    exact ⟨t, Fin.ext (by
                      change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val
                      omega)⟩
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
                    exact ⟨t, Fin.ext (by
                      change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val
                      omega)⟩
                  change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ i.val then (0 : Fin
                    2) else 1) =
                    (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2)
                      else 1)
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
              change prismShuffleFst_fin d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) =
                ⟨a.val - 1, by omega⟩ at ht
              dsimp only [prismShuffleFst_fin] at ht
              apply Fin.ext
              split_ifs at ht with c <;> simp only [Fin.ext_iff] at ht <;> omega
      have hsurj : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismFilt_fin.{u} d (r + 1)).obj U),
          p.1 ∉ (prismFilt_fin.{u} d r).obj U →
            ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle_fin.{u} d j).app U s = p.1 := by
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
      have hpo := isPushout_subcomplex_of_monic_cover_fin hle (SSet.horn.{u} (d + 1) j')
        (prismShuffle_fin.{u} d j) (hshuf_inj j) hmem_next hmem_prev_iff hsurj
      let fHorn : (Λ[d + 1, j'] : SSet.{u}) ⟶ E' :=
        ({ app := fun U ↦ TypeCat.ofHom fun s ↦
             ⟨(prismShuffle_fin.{u} d j).app U s.1, (hmem_prev_iff s.1).2 s.2⟩
           naturality := fun U V φ ↦ by
             apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
             exact ConcreteCategory.congr_hom ((prismShuffle_fin.{u} d j).naturality φ) s.1 } :
          (Λ[d + 1, j'] : SSet.{u}) ⟶ (prismFilt_fin.{u} d r : SSet.{u})) ≫ Lr
      let gSimp : (Δ[d + 1] : SSet.{u}) ⟶ B := prismShuffle_fin.{u} d j ≫ v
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
          have hshuf0 : (prismShuffle_fin.{u} (d' + 1) j).app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm inc01) =
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d' + 1⦌ 0),
               SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
            refine Prod.ext ?_ ?_
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleFst_fin (d' + 1) j (inc01.toOrderHom t)).val = 0
              dsimp only [prismShuffleFst_fin, inc01]
              fin_cases t <;> simp [hjval]
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleSnd_fin (d' + 1) j (inc01.toOrderHom t)).val = t.val
              dsimp only [prismShuffleSnd_fin, inc01]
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
                    ⟨(prismShuffle_fin.{u} (d' + 1) j).app (op ⦋1⦌)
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
      let Lnext : (prismFilt_fin.{u} d (r + 1) : SSet.{u}) ⟶ E' :=
        hpo.desc Lr lS hlS_left.symm
      refine ⟨Lnext, ?_, ?_⟩
      · have hcomp : SSet.Subcomplex.homOfLE (show prismBaseSub_fin.{u} d ≤ prismFilt_fin.{u} d (r
        + 1) from
            fun _ _ hp ↦ Or.inl hp) =
            SSet.Subcomplex.homOfLE (show prismBaseSub_fin.{u} d ≤ prismFilt_fin.{u} d r from
              fun _ _ hp ↦ Or.inl hp) ≫ SSet.Subcomplex.homOfLE hle := rfl
        rw [hcomp, Category.assoc, hpo.inl_desc, hLr_u]
      · apply hpo.hom_ext
        · rw [hpo.inl_desc_assoc, hLr_v]; rfl
        · rw [hpo.inr_desc_assoc, hlS_right]; rfl
  obtain ⟨Ltop, hLtop_u, hLtop_v⟩ := hstep (d + 1) (le_refl _)
  let eTop : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (prismFilt_fin.{u} d (d + 1) : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p, by rw [hfilt_top]; trivial⟩
      naturality := fun _ _ _ ↦ rfl }
  refine ⟨eTop ≫ Ltop, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hLtop_u
  · rw [Category.assoc, hLtop_v]
    rfl

/-- Vertex `Fin.last (n + 1) : Δ[0] ⟶ Δ[n + 1]`. -/
private def simplexVertexLast (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))

/-- Straight-line contraction `(x, ε) ↦ (t ↦ if ε t = 0 then x t else Fin.last (n + 1))`
on `Δ[n + 1] ⊗ Δ[1] ⟶ Δ[n + 1]`. -/
private def simplexLastContractionMap (n : ℕ) :
    (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun t ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
            (SSet.stdSimplex.objEquiv p.1).toOrderHom t
          else Fin.last (n + 1),
         fun a b hab ↦ by
           change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then
              (SSet.stdSimplex.objEquiv p.1).toOrderHom a else Fin.last (n + 1)) ≤
            (if (SSet.stdSimplex.objEquiv p.2).toOrderHom b = 0 then
              (SSet.stdSimplex.objEquiv p.1).toOrderHom b else Fin.last (n + 1))
           have hε := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
           split_ifs with ha hb hb
           · exact (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
           · exact Fin.le_last _
           · exfalso
             have h1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 := by
               rcases Fin.eq_zero_or_eq_succ ((SSet.stdSimplex.objEquiv p.2).toOrderHom a) with h0
                 | ⟨j, hj⟩
               · exact absurd h0 ha
               · rw [hj, Fin.eq_zero j]; rfl
             rw [h1, hb] at hε; exact absurd hε (by decide)
           · exact le_rfl⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro t; rfl

/-- Target projection `E ⊗ Δ[1] ⟶ S` for the pushforward homotopy over a `Fin.last`-closed
subcomplex `S ⊆ Δ[n + 1]`. -/
private def pushforwardProjSub {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    (hS_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ S.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ S.obj U)
    {E : SSet.{u}} (q : E ⟶ (S : SSet.{u})) :
    E ⊗ (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    ⟨(simplexLastContractionMap n).app U ((q.app U p.1).1, p.2),
      hS_closed (q.app U p.1).1 p.2 (q.app U p.1).2⟩
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
    have hnat : (q.app V (E.map φ p.1)).1 = (Δ[n + 1] : SSet.{u}).map φ (q.app U p.1).1 :=
      congrArg Subtype.val (NatTrans.naturality_apply q φ p.1)
    apply SSet.stdSimplex.ext; intro t
    change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2)).toOrderHom t = 0 then
        (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1)).1).toOrderHom t else Fin.last (n + 1)) =
      (if (SSet.stdSimplex.objEquiv p.2).toOrderHom (φ.unop.toOrderHom t) = 0 then
        (SSet.stdSimplex.objEquiv (q.app U p.1).1).toOrderHom (φ.unop.toOrderHom t)
      else Fin.last (n + 1))
    rw [hnat]; rfl

private def subSkE {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    {E : SSet.{u}} (q : E ⟶ (S : SSet.{u})) (d : ℕ) :
    SSet.Subcomplex (E ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : (E ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      (∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv (q.app U p.1).1).toOrderHom t = Fin.last (n + 1)) ∨
      ∃ (r : ℕ) (_ : r < d) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌), p.1 = E.map f.op y }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | h1 | ⟨r, hr, f, y, hy⟩
    · exact Or.inl fun t ↦ h0 (φ.unop.toOrderHom t)
    · refine Or.inr (Or.inl fun t ↦ ?_)
      have hnat : (q.app _V (E.map φ _p.1)).1 = (Δ[n + 1] : SSet.{u}).map φ (q.app _U _p.1).1 :=
        congrArg Subtype.val (NatTrans.naturality_apply q φ _p.1)
      change (SSet.stdSimplex.objEquiv (q.app _V (E.map φ _p.1)).1).toOrderHom t = Fin.last (n + 1)
      rw [hnat]; exact h1 (φ.unop.toOrderHom t)
    · refine Or.inr (Or.inr ⟨r, hr, φ.unop ≫ f, y, ?_⟩)
      change E.map φ _p.1 = E.map (φ.unop ≫ f).op y
      rw [hy, sset_map_comp_apply_fin]; rfl

private lemma subSkE_mono {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    {E : SSet.{u}} (q : E ⟶ (S : SSet.{u})) (d : ℕ) :
    subSkE q d ≤ subSkE q (d + 1) := fun _ _ hp ↦
  hp.imp id (fun h ↦ h.imp id (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_succ_of_lt hr, f, y, hy⟩))

private lemma sub_nondeg_lt {E : SSet.{u}} {d : ℕ} {U : SimplexCategoryᵒᵖ} (x : E.obj U)
    (hx : ∃ (r₀ : ℕ) (_ : r₀ < d) (f₀ : U.unop ⟶ ⦋r₀⦌) (y₀ : E _⦋r₀⦌), x = E.map f₀.op y₀)
    {r : ℕ} (f : U.unop ⟶ ⦋r⦌) [Epi f] (y : E.nonDegenerate r) (hy : x = E.map f.op y.1) :
    r < d := by
  obtain ⟨r₀, hr₀, f₀, y₀, hy₀⟩ := hx
  obtain ⟨r₁, g₁, hg₁_epi, z₁, hz₁⟩ := E.exists_nonDegenerate y₀
  have h1 : x = E.map (f₀ ≫ g₁).op z₁.1 := by
    rw [hy₀, hz₁, sset_map_comp_apply_fin]; rfl
  obtain ⟨c, hc_le, e, he_epi, m_f, hfac, _⟩ := simplex_epi_factor_fin (f₀ ≫ g₁)
  obtain ⟨r₂, g₂, hg₂_epi, z₂, hz₂⟩ := E.exists_nonDegenerate (E.map m_f.op z₁.1)
  have hx2 : x = E.map (e ≫ g₂).op z₂.1 := by
    rw [h1, hfac, op_comp, E.map_comp]
    change E.map e.op (E.map m_f.op z₁.1) = E.map (e ≫ g₂).op z₂.1
    rw [hz₂, sset_map_comp_apply_fin]; rfl
  have heq_r : r = r₂ := E.unique_nonDegenerate_dim x f y hy (e ≫ g₂) z₂ hx2
  have hr₂_le_c : r₂ ≤ c := by simpa using SimplexCategory.le_of_epi g₂
  have hr₁_le_r₀ : r₁ ≤ r₀ := by simpa using SimplexCategory.le_of_epi g₁
  omega

private abbrev SubLiftAt {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    (hS_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ S.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ S.obj U)
    {E : SSet.{u}} (q : E ⟶ (S : SSet.{u})) (d : ℕ) :=
  { L : (subSkE q d : SSet.{u}) ⟶ E //
    L ≫ q = (subSkE q d).ι ≫ pushforwardProjSub hS_closed q ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      L.app U ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        Or.inl (fun _ ↦ rfl)⟩ = x) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (ε : (Δ[1] : SSet.{u}).obj U)
      (hx1 : ∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv (q.app U x).1).toOrderHom t = Fin.last (n + 1)),
      L.app U ⟨(x, ε), Or.inr (Or.inl hx1)⟩ = x) }

private lemma exists_coCartesian_pushforward_homotopy_subcomplex
    {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    (hS_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ S.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ S.obj U)
    {E₀ : SSet.{u}} (q₀ : E₀ ⟶ (Δ[n + 1] : SSet.{u})) [SSet.InnerFibration q₀]
    (hcoCart₀ : ∀ (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌) (x : E₀ _⦋0⦌),
      q₀.app (op ⦋0⦌) x = (Δ[n + 1] : SSet.{u}).δ 1 e →
      ∃ u : E₀ _⦋1⦌, q₀.app (op ⦋1⦌) u = e ∧ E₀.δ 1 u = x ∧ IsCoCartesianEdge q₀ u) :
    let E := pullback S.ι q₀
    let q : E ⟶ (S : SSet.{u}) := pullback.fst S.ι q₀
    ∃ H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E,
      H ≫ q = pushforwardProjSub hS_closed q ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
        H.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = x) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
        (∀ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv (q.app U x).1).toOrderHom t = Fin.last (n + 1)) →
        H.app U (x, ε) = x) := by
  classical
  intro E q
  have : SSet.InnerFibration q :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback S.ι q₀)
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  -- For each vertex `v : E _⦋0⦌`, define the target edge `edgeToLast v` in `S _⦋1⦌`
  -- from `q v` to `Fin.last (n + 1)`.
  let edgeToLast (v : E _⦋0⦌) : (S : SSet.{u}) _⦋1⦌ :=
    (pushforwardProjSub hS_closed q).app (op ⦋1⦌) (E.σ (0 : Fin 1) v, id1)
  have hedgeToLast_d1 : ∀ v : E _⦋0⦌,
      (Δ[n + 1] : SSet.{u}).δ 1 (edgeToLast v).1 = (q.app (op ⦋0⦌) v).1 := by
    intro v
    apply SSet.stdSimplex.ext; intro t
    have ht : t = 0 := Fin.eq_zero t; subst ht
    have hnat : (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1 =
        (Δ[n + 1] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) v).1 :=
      congrArg Subtype.val (NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v)
    change (if (SSet.stdSimplex.objEquiv id1).toOrderHom ((SimplexCategory.δ (1 : Fin
      2)).toOrderHom 0) = 0 then
        (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1).toOrderHom
          ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)
      else Fin.last (n + 1)) = (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom 0
    have hδ0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = (0 : Fin 2) := rfl
    rw [hδ0]
    have hid0 : (SSet.stdSimplex.objEquiv id1).toOrderHom 0 = (0 : Fin 2) := rfl
    rw [hid0, ite_eq_left rfl, hnat]
    rfl
  -- Choose a `q`-coCartesian lift `chosenCoCart v` for each `v : E _⦋0⦌`:
  -- if `q v = Fin.last (n + 1)`, pick `E.σ 0 v`; otherwise pull back a `q₀`-coCartesian lift.
  have hchosen : ∀ v : E _⦋0⦌,
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = edgeToLast v ∧ E.δ 1 u = v ∧ IsCoCartesianEdge q u ∧
        ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom 0 = Fin.last (n + 1) →
          u = E.σ (0 : Fin 1) v) := by
    intro v
    by_cases hv : (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom 0 = Fin.last (n + 1)
    · refine ⟨E.σ (0 : Fin 1) v, ?_, ?_, ?_, fun _ ↦ rfl⟩
      · apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
        have hnat : (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1 =
            (Δ[n + 1] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) v).1 :=
          congrArg Subtype.val (NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v)
        have hqv : (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1).toOrderHom t =
            Fin.last (n + 1) := by
          rw [hnat]
          change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom
            ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t) = Fin.last (n + 1)
          have h0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom t = 0 := Fin.eq_zero _
          rw [h0, hv]
        change (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1).toOrderHom t =
          (if (SSet.stdSimplex.objEquiv id1).toOrderHom t = 0 then
            (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1).toOrderHom t
          else Fin.last (n + 1))
        rw [hqv]; split_ifs <;> rfl
      · change E.map (SimplexCategory.δ (1 : Fin 2)).op (E.map (SimplexCategory.σ (0 : Fin 1)).op
        v) = v
        rw [sset_map_comp_apply_fin]
        have hδσ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext t; exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val (Fin.eq_zero
            _)).symm
        change E.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)).op v = v
        rw [hδσ, op_id, E.map_id]; rfl
      · apply isCoCartesianEdge_of_pullback_fin q₀ S.ι
        have hnat : (pullback.snd S.ι q₀).app (op ⦋1⦌) (E.σ (0 : Fin 1) v) =
            E₀.σ (0 : Fin 1) ((pullback.snd S.ι q₀).app (op ⦋0⦌) v) :=
          NatTrans.naturality_apply (pullback.snd S.ι q₀) (SimplexCategory.σ (0 : Fin 1)).op v
        rw [hnat]
        exact isCoCartesianEdge_degenerate_over_stdSimplex_fin q₀ _
    · have hq0v : q₀.app (op ⦋0⦌) ((pullback.snd S.ι q₀).app (op ⦋0⦌) v) =
          (Δ[n + 1] : SSet.{u}).δ 1 (edgeToLast v).1 := by
        rw [hedgeToLast_d1 v]
        have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := S.ι) (g := q₀)) (op ⦋0⦌)) v
        exact hcond.symm
      obtain ⟨u₀, hu₀_q, hu₀_d1, hu₀_co⟩ := hcoCart₀ (edgeToLast v).1
        ((pullback.snd S.ι q₀).app (op ⦋0⦌) v) hq0v
      let uMap : (Δ[1] : SSet.{u}) ⟶ E :=
        pullback.lift (SSet.yonedaEquiv.symm (edgeToLast v)) (SSet.yonedaEquiv.symm u₀) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact hu₀_q.symm)
      let u : E _⦋1⦌ := SSet.yonedaEquiv uMap
      have hu_q : q.app (op ⦋1⦌) u = edgeToLast v := by
        change SSet.yonedaEquiv (uMap ≫ q) = edgeToLast v
        dsimp only [uMap, q]; rw [pullback.lift_fst, Equiv.apply_symm_apply]
      have hu_snd : (pullback.snd S.ι q₀).app (op ⦋1⦌) u = u₀ := by
        change SSet.yonedaEquiv (uMap ≫ pullback.snd S.ι q₀) = u₀
        dsimp only [uMap]; rw [pullback.lift_snd, Equiv.apply_symm_apply]
      have hu_d1 : E.δ 1 u = v := by
        have hmono_pb : ∀ {x₁ x₂ : E _⦋0⦌}, q.app (op ⦋0⦌) x₁ = q.app (op ⦋0⦌) x₂ →
            (pullback.snd S.ι q₀).app (op ⦋0⦌) x₁ = (pullback.snd S.ι q₀).app (op ⦋0⦌) x₂ →
            x₁ = x₂ := by
          intro x₁ x₂ h1 h2
          have h : SSet.yonedaEquiv.symm x₁ = SSet.yonedaEquiv.symm x₂ := by
            apply pullback.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply]
              exact h1
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply]
              exact h2
          exact SSet.yonedaEquiv.symm.injective h
        apply hmono_pb
        · apply Subtype.ext
          change (q.app (op ⦋0⦌) (E.map (SimplexCategory.δ (1 : Fin 2)).op u)).1 = _
          rw [NatTrans.naturality_apply q (SimplexCategory.δ (1 : Fin 2)).op u, hu_q]
          exact hedgeToLast_d1 v
        · change (pullback.snd S.ι q₀).app (op ⦋0⦌) (E.map (SimplexCategory.δ (1 : Fin 2)).op u) = _
          rw [NatTrans.naturality_apply (pullback.snd S.ι q₀) (SimplexCategory.δ (1 : Fin 2)).op u,
            hu_snd]
          exact hu₀_d1
      refine ⟨u, hu_q, hu_d1, isCoCartesianEdge_of_pullback_fin q₀ S.ι (hu_snd.symm ▸ hu₀_co),
        fun h ↦ absurd h hv⟩
  let chosenCoCart : E _⦋0⦌ → E _⦋1⦌ := fun v ↦ Classical.choose (hchosen v)
  have hchosen_q : ∀ v, q.app (op ⦋1⦌) (chosenCoCart v) = edgeToLast v :=
    fun v ↦ (Classical.choose_spec (hchosen v)).1
  have hchosen_d1 : ∀ v, E.δ 1 (chosenCoCart v) = v :=
    fun v ↦ (Classical.choose_spec (hchosen v)).2.1
  have hchosen_coCart : ∀ v, IsCoCartesianEdge q (chosenCoCart v) :=
    fun v ↦ (Classical.choose_spec (hchosen v)).2.2.1
  have hchosen_last : ∀ v,
      (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom 0 = Fin.last (n + 1) →
      chosenCoCart v = E.σ (0 : Fin 1) v :=
    fun v hv ↦ (Classical.choose_spec (hchosen v)).2.2.2 hv
  -- Step `d = 0 → d = 1`: extend to 0-simplices via `chosenCoCart`.
  let lift01 : SubLiftAt hS_closed q 1 := by
    let mapAt : ∀ (U : SimplexCategoryᵒᵖ) (p : (subSkE q 1).obj U), E.obj U := fun U p ↦
      if h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t =
        0 then p.1.1
      else if h1 : ∀ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t = Fin.last (n + 1) then p.1.1
      else
        let v : E _⦋0⦌ := E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1
        E.map (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart v)
    have hconst_of_sk1 : ∀ {U : SimplexCategoryᵒᵖ} (p : (subSkE q 1).obj U),
        (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌), p.1.1 = E.map f.op y) →
        p.1.1 = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1) := by
      intro U p ⟨r, hr, f, y, hy⟩
      have hr0 : r = 0 := by omega
      subst hr0
      have hf : f = SimplexCategory.const U.unop ⦋0⦌ 0 :=
        by ext t; exact congrArg Fin.val (Fin.eq_zero _)
      subst hf
      rw [hy, sset_map_comp_apply_fin, sset_map_comp_apply_fin]
      have hcc : SimplexCategory.const U.unop ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ U.unop 0 ≫ SimplexCategory.const U.unop ⦋0⦌ 0 =
          SimplexCategory.const U.unop ⦋0⦌ 0 := by ext t; exact congrArg Fin.val (Fin.eq_zero _)
      change E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y =
        E.map (SimplexCategory.const U.unop ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ U.unop 0 ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op y
      rw [hcc]
    have hmapAt_eq_of_sk1 : ∀ {U : SimplexCategoryᵒᵖ} (p : (subSkE q 1).obj U),
        (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌), p.1.1 = E.map f.op y) →
        mapAt U p = E.map (SSet.stdSimplex.objEquiv p.1.2).op
          (chosenCoCart (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)) := by
      intro U p hsk
      dsimp only [mapAt]
      split_ifs with h0 h1
      · have hε0 : SSet.stdSimplex.objEquiv p.1.2 =
            SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
          ext t; exact congrArg Fin.val (h0 t)
        rw [hε0, op_comp, E.map_comp]
        change p.1.1 = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (E.δ 1 _)
        rw [hchosen_d1]
        exact hconst_of_sk1 p hsk
      · have hv_last : (SSet.stdSimplex.objEquiv
            (q.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)).1).toOrderHom 0 =
            Fin.last (n + 1) := by
          have hnat := congrArg Subtype.val
            (NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)
          change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) _).1).toOrderHom 0 = Fin.last (n + 1)
          rw [hnat]; exact h1 0
        rw [hchosen_last _ hv_last]
        change p.1.1 =
          E.map (SSet.stdSimplex.objEquiv p.1.2).op (E.map (SimplexCategory.σ (0 : Fin 1)).op _)
        rw [sset_map_comp_apply_fin]
        have hc : SSet.stdSimplex.objEquiv p.1.2 ≫ SimplexCategory.σ (0 : Fin 1) =
            SimplexCategory.const U.unop ⦋0⦌ 0 := by ext t; exact congrArg Fin.val (Fin.eq_zero _)
        change p.1.1 = E.map (SSet.stdSimplex.objEquiv p.1.2 ≫ SimplexCategory.σ (0 : Fin 1)).op _
        rw [hc]; exact hconst_of_sk1 p hsk
      · rfl
    refine ⟨{ app := fun U ↦ TypeCat.ofHom (mapAt U)
              naturality := fun U V φ ↦ by
                apply ConcreteCategory.hom_ext; intro p
                rcases p.2 with h0 | h1 | hsk
                · have h0' : ∀ t,
                  (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 :=
                    fun t ↦ h0 (φ.unop.toOrderHom t)
                  change mapAt V ⟨(E.map φ p.1.1, (Δ[1] : SSet.{u}).map φ p.1.2), _⟩ =
                    E.map φ (mapAt U p)
                  dsimp only [mapAt]
                  rw [dite_eq_left_of_eq_true (eq_true h0'), dite_eq_left_of_eq_true (eq_true h0)]
                · have h1' : ∀ t,
                  (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1)).1).toOrderHom t =
                      Fin.last (n + 1) := by
                    intro t
                    have hnat := congrArg Subtype.val (NatTrans.naturality_apply q φ p.1.1)
                    change (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1)).1).toOrderHom t = _
                    rw [hnat]; exact h1 (φ.unop.toOrderHom t)
                  change mapAt V ⟨(E.map φ p.1.1, (Δ[1] : SSet.{u}).map φ p.1.2), _⟩ =
                    E.map φ (mapAt U p)
                  dsimp only [mapAt]
                  by_cases h0' : ∀ t,
                    (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0
                  · rw [dite_eq_left_of_eq_true (eq_true h0')]
                    by_cases h0u : ∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0
                    · rw [dite_eq_left_of_eq_true (eq_true h0u)]
                    · rw [dite_eq_right_of_eq_false (eq_false h0u),
                      dite_eq_left_of_eq_true (eq_true h1)]
                  · rw [dite_eq_right_of_eq_false (eq_false h0'),
                    dite_eq_left_of_eq_true (eq_true h1')]
                    by_cases h0u : ∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0
                    · rw [dite_eq_left_of_eq_true (eq_true h0u)]
                    · rw [dite_eq_right_of_eq_false (eq_false h0u),
                      dite_eq_left_of_eq_true (eq_true h1)]
                · have hsk' : ∃ (r : ℕ) (_ : r < 1) (f : V.unop ⟶ ⦋r⦌) (y : E _⦋r⦌),
                      E.map φ p.1.1 = E.map f.op y := by
                    obtain ⟨r, hr, f, y, hy⟩ := hsk
                    exact ⟨r, hr, φ.unop ≫ f, y, by rw [hy, sset_map_comp_apply_fin]; rfl⟩
                  change mapAt V ⟨(E.map φ p.1.1, (Δ[1] : SSet.{u}).map φ p.1.2), _⟩ =
                    E.map φ (mapAt U p)
                  rw [hmapAt_eq_of_sk1 _ hsk', hmapAt_eq_of_sk1 p hsk, sset_map_comp_apply_fin]
                  have hv_eq : E.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (E.map φ p.1.1) =
                      E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1 := by
                    obtain ⟨r, hr, f, y, hy⟩ := hsk
                    have hr0 : r = 0 := by omega
                    subst hr0
                    rw [hy, sset_map_comp_apply_fin, sset_map_comp_apply_fin,
                      sset_map_comp_apply_fin]
                    have hc1 : SimplexCategory.const ⦋0⦌ V.unop 0 ≫ φ.unop ≫ f = 𝟙 ⦋0⦌ := by
                      ext t; exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val
                        (Fin.eq_zero _)).symm
                    have hc2 : SimplexCategory.const ⦋0⦌ U.unop 0 ≫ f = 𝟙 ⦋0⦌ := by
                      ext t; exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val
                        (Fin.eq_zero _)).symm
                    change E.map (SimplexCategory.const ⦋0⦌ V.unop 0 ≫ φ.unop ≫ f).op y =
                      E.map (SimplexCategory.const ⦋0⦌ U.unop 0 ≫ f).op y
                    rw [hc1, hc2]
                  have h1_eq : E.map (φ ≫ (SimplexCategory.const ⦋0⦌ V.unop 0).op) p.1.1 =
                      E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1 := by
                    rw [E.map_comp]; exact hv_eq
                  rw [h1_eq, sset_map_comp_apply_fin]; rfl },
            ?_, ?_, ?_⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      rcases p.2 with h0 | h1 | hsk
      · change q.app U (mapAt U p) = (pushforwardProjSub hS_closed q).app U p.1
        dsimp only [mapAt]; rw [dite_eq_left_of_eq_true (eq_true h0)]
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
        change (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t =
          (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
            (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t else Fin.last (n + 1))
        rw [h0 t]; simp only [↓reduceIte]
      · change q.app U (mapAt U p) = (pushforwardProjSub hS_closed q).app U p.1
        dsimp only [mapAt]
        split_ifs with h0
        · apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
          change (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t =
            (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
              (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t else Fin.last (n + 1))
          rw [h0 t]; simp only [↓reduceIte]
        · apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
          change (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t =
            (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
              (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t else Fin.last (n + 1))
          rw [h1 t]; split_ifs <;> rfl
      · change q.app U (mapAt U p) = (pushforwardProjSub hS_closed q).app U p.1
        rw [hmapAt_eq_of_sk1 p hsk]
        rw [NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv p.1.2).op _, hchosen_q]
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
        have hpx := hconst_of_sk1 p hsk
        have hqpx : (q.app U p.1.1).1 = (Δ[n +
          1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (q.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)).1 := by
          conv_lhs => rw [hpx]
          exact congrArg Subtype.val
            (NatTrans.naturality_apply q (SimplexCategory.const U.unop ⦋0⦌ 0).op _)
        have hqσ : (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op
          p.1.1))).1 =
            (Δ[n + 1] : SSet.{u}).σ (0 : Fin 1)
              (q.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)).1 :=
          congrArg Subtype.val (NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op _)
        change (if (SSet.stdSimplex.objEquiv id1).toOrderHom ((SSet.stdSimplex.objEquiv
          p.1.2).toOrderHom t) = 0 then
            (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) _)).1).toOrderHom
              ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)
          else Fin.last (n + 1)) =
          (if (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
            (SSet.stdSimplex.objEquiv (q.app U p.1.1).1).toOrderHom t else Fin.last (n + 1))
        rw [hqσ, hqpx]
        have hid_t : (SSet.stdSimplex.objEquiv id1).toOrderHom ((SSet.stdSimplex.objEquiv
          p.1.2).toOrderHom t) =
            (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t := rfl
        rw [hid_t]
        split_ifs with hε
        · change (SSet.stdSimplex.objEquiv
              (q.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)).1).toOrderHom
              ((SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv
                p.1.2).toOrderHom t)) =
            (SSet.stdSimplex.objEquiv
              (q.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1)).1).toOrderHom 0
          rw [Fin.eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom _)]
        · rfl
    · intro U x
      change mapAt U ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        Or.inl (fun _ ↦ rfl)⟩ = x
      dsimp only [mapAt]
      have h0 : ∀ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop
            ⦋1⦌ 0))).toOrderHom t = 0 :=
        fun _ ↦ rfl
      rw [dite_eq_left_of_eq_true (eq_true h0)]
    · intro U x ε hx1; change mapAt U _ = x; dsimp only [mapAt]
      split_ifs with h0
      · rfl
      · rfl
  -- Step `d → d + 1` for `d ≥ 1` via `prismLift_of_coCartesian_fin`.
  have hlift01_co : ∀ v : E _⦋0⦌,
      lift01.1.app (op ⦋1⦌)
        ⟨(E.σ (0 : Fin 1) v, id1),
          Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
        chosenCoCart v := by
    intro v
    dsimp only [lift01]
    change (if h0 : ∀ t : Fin 2, (SSet.stdSimplex.objEquiv id1).toOrderHom t = 0 then
        E.σ (0 : Fin 1) v
      else if h1 : ∀ t : Fin 2,
        (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v)).1).toOrderHom t =
          Fin.last (n + 1) then
        E.σ (0 : Fin 1) v
      else
        E.map (SSet.stdSimplex.objEquiv id1).op
          (chosenCoCart (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.σ (0 : Fin 1) v)))) =
      chosenCoCart v
    have hnot0 : ¬ (∀ t : Fin 2, (SSet.stdSimplex.objEquiv id1).toOrderHom t = 0) := by
      intro h; exact absurd (h 1) (by decide)
    rw [dite_eq_right hnot0]
    have hv_eq : E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.σ (0 : Fin 1) v) = v := by
      change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.map (SimplexCategory.σ (0 : Fin 1)).op
        v) = v
      rw [sset_map_comp_apply_fin]
      have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext t; exact (congrArg Fin.val (Fin.eq_zero _)).trans (congrArg Fin.val (Fin.eq_zero
          _)).symm
      change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1)).op v = v
      rw [hc, op_id, E.map_id]; rfl
    split_ifs with h1
    · have hv_last : (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v).1).toOrderHom 0 = Fin.last (n +
      1) := by
        have hnat := congrArg Subtype.val
          (NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v)
        have h0 := h1 0
        change (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op
          v)).1).toOrderHom 0 = _ at h0
        rw [hnat] at h0; exact h0
      exact (hchosen_last v hv_last).symm
    · rw [hv_eq]
      have hid : SSet.stdSimplex.objEquiv id1 = 𝟙 ⦋1⦌ := Equiv.apply_symm_apply _ _
      rw [hid, op_id, E.map_id]; rfl
  have hstep : ∀ (d : ℕ) (_ : 1 ≤ d) (ih : SubLiftAt hS_closed q d),
      (∀ v : E _⦋0⦌,
        ih.1.app (op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, id1),
           Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
          chosenCoCart v) →
      ∃ ih' : SubLiftAt hS_closed q (d + 1),
        ∀ {U : SimplexCategoryᵒᵖ} (p : (subSkE q d).obj U),
          ih'.1.app U ⟨p.1, subSkE_mono q d U p.2⟩ = ih.1.app U p := by
    intro d hd ih hih_co
    obtain ⟨Ld, hLd_q, hLd_0, hLd_1⟩ := ih
    let σy : E.nonDegenerate d → ((Δ[d] : SSet.{u}) ⟶ E) := fun y ↦ SSet.yonedaEquiv.symm y.1
    have hbase_mem : ∀ (y : E.nonDegenerate d) {U : SimplexCategoryᵒᵖ}
        (s : (prismBaseSub_fin.{u} d).obj U),
        ((σy y).app U s.1.1, s.1.2) ∈ (subSkE q d).obj U := by
      intro y U s
      rcases s.2 with h0 | hb
      · exact Or.inl h0
      · refine Or.inr (Or.inr ?_)
        obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1.1).1 hb
        obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ :=
          simplex_epi_factor_fin (SSet.stdSimplex.objEquiv s.1.1)
        have hne_epi : ¬ Epi (SSet.stdSimplex.objEquiv s.1.1) := by
          rw [SimplexCategory.epi_iff_surjective]
          intro hsurj; obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
        have hc_lt : c < d := hlt hne_epi
        refine ⟨c, hc_lt, e, E.map m_f.op y.1, ?_⟩
        change E.map (SSet.stdSimplex.objEquiv s.1.1).op y.1 = E.map e.op (E.map m_f.op y.1)
        rw [hfac, sset_map_comp_apply_fin]; rfl
    let baseMap (y : E.nonDegenerate d) :
        (prismBaseSub_fin.{u} d : SSet.{u}) ⟶ (subSkE q d : SSet.{u}) :=
      (subSkE q d).lift ((prismBaseSub_fin.{u} d).ι ≫ (σy y ▷ (Δ[1] : SSet.{u}))) (by
        rintro U _ ⟨s, rfl⟩; exact hbase_mem y s)
    let liftY : ∀ y : E.nonDegenerate d,
        { l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E //
          (prismBaseSub_fin.{u} d).ι ≫ l = baseMap y ≫ Ld ∧
          l ≫ q = (σy y ▷ (Δ[1] : SSet.{u})) ≫ pushforwardProjSub hS_closed q ∧
          ((∀ t : Fin (d + 1),
              (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y.1).1).toOrderHom t = Fin.last (n + 1)) →
            l = CartesianMonoidalCategory.fst (Δ[d] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ σy y) } :=
              fun y ↦ by
      by_cases hyLast : ∀ t : Fin (d + 1),
          (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y.1).1).toOrderHom t = Fin.last (n + 1)
      · refine ⟨CartesianMonoidalCategory.fst (Δ[d] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ σy y, ?_, ?_,
        fun _ ↦ rfl⟩
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
          have h1 : ∀ t : Fin (U.unop.len + 1),
              (SSet.stdSimplex.objEquiv (q.app U ((σy y).app U s.1.1)).1).toOrderHom t =
                Fin.last (n + 1) := by
            intro t
            have hnat := congrArg Subtype.val
              (NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv s.1.1).op y.1)
            change (SSet.stdSimplex.objEquiv (q.app U (E.map (SSet.stdSimplex.objEquiv s.1.1).op
              y.1)).1).toOrderHom t = _
            rw [hnat]; exact hyLast _
          exact (hLd_1 ((σy y).app U s.1.1) s.1.2 h1).symm
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
          have hnat := congrArg Subtype.val
            (NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv p.1).op y.1)
          change (SSet.stdSimplex.objEquiv (q.app U (E.map (SSet.stdSimplex.objEquiv p.1).op
            y.1)).1).toOrderHom t =
            (if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
              (SSet.stdSimplex.objEquiv (q.app U (E.map (SSet.stdSimplex.objEquiv p.1).op
                y.1)).1).toOrderHom t
            else Fin.last (n + 1))
          rw [hnat]
          have hyl : (SSet.stdSimplex.objEquiv ((S.toSSet.map (SSet.stdSimplex.objEquiv p.1).op
              (q.app (op ⦋d⦌) y.1)).1)).toOrderHom t = Fin.last (n + 1) := hyLast _
          rw [hyl]; split_ifs <;> rfl
      let uY : (prismBaseSub_fin.{u} d : SSet.{u}) ⟶ E := baseMap y ≫ Ld
      let vY : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}) :=
        (σy y ▷ (Δ[1] : SSet.{u})) ≫ pushforwardProjSub hS_closed q
      have hcommY : uY ≫ q = (prismBaseSub_fin.{u} d).ι ≫ vY := by
        dsimp only [uY, vY]; rw [Category.assoc, hLd_q, ← Category.assoc]; rfl
      have hcoY : IsCoCartesianEdge q
          (uY.app (op ⦋1⦌)
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0), id1),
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
          change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            E.map (SimplexCategory.σ (0 : Fin 1)).op (E.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op
              y.1)
          rw [sset_map_comp_apply_fin]
          have hc : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 =
              SimplexCategory.const ⦋1⦌ ⦋d⦌ 0 := by ext t; fin_cases t <;> rfl
          change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            E.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
          rw [hc]
        have hu_eq : uY.app (op ⦋1⦌)
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0), id1),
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
      have hex := prismLift_of_coCartesian_fin hd q uY vY hcommY hcoY
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2,
        fun h ↦ absurd h hyLast⟩
    have hmem_d_of_not_sk : ∀ {U : SimplexCategoryᵒᵖ} (p : (subSkE q (d + 1)).obj U),
        p.1 ∉ (subSkE q d).obj U →
        ∃ (f : U.unop ⟶ ⦋d⦌) (_ : Epi f) (y : E.nonDegenerate d), p.1.1 = E.map f.op y.1 := by
      intro U p hnot
      rcases p.2 with h0 | h1 | ⟨r, hr, f, y, hy⟩
      · exact absurd (Or.inl h0) hnot
      · exact absurd (Or.inr (Or.inl h1)) hnot
      · obtain ⟨r', g, hg_epi, z, hz⟩ := E.exists_nonDegenerate y
        have h1' : p.1.1 = E.map (f ≫ g).op z.1 := by
          rw [hy, hz, sset_map_comp_apply_fin]; rfl
        obtain ⟨c, hc_le, e, he_epi, m_f, hfac, _⟩ := simplex_epi_factor_fin (f ≫ g)
        obtain ⟨r₂, g₂, hg₂_epi, z₂, hz₂⟩ := E.exists_nonDegenerate (E.map m_f.op z.1)
        have hx2 : p.1.1 = E.map (e ≫ g₂).op z₂.1 := by
          rw [h1', hfac, op_comp, E.map_comp]
          change E.map e.op (E.map m_f.op z.1) = E.map (e ≫ g₂).op z₂.1
          rw [hz₂, sset_map_comp_apply_fin]; rfl
        have hr₂_lt : r₂ < d + 1 := by
          have hle1 : r₂ ≤ c := by simpa using SimplexCategory.le_of_epi g₂
          have hle2 : r' ≤ r := by simpa using SimplexCategory.le_of_epi g
          omega
        have hr₂_ge : d ≤ r₂ := by
          by_contra hlt; push Not at hlt
          exact hnot (Or.inr (Or.inr ⟨r₂, hlt, e ≫ g₂, z₂.1, hx2⟩))
        have hr₂_eq : r₂ = d := by omega
        subst hr₂_eq
        exact ⟨e ≫ g₂, inferInstance, z₂, hx2⟩
    let LnextApp : ∀ (U : SimplexCategoryᵒᵖ) (p : (subSkE q (d + 1)).obj U), E.obj U := fun U p ↦
      if hp : p.1 ∈ (subSkE q d).obj U then Ld.app U ⟨p.1, hp⟩
      else
        let ex := hmem_d_of_not_sk p hp
        let f := Classical.choose ex
        let y := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
        (liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2)
    have hLnext_eq_of_fac : ∀ {U : SimplexCategoryᵒᵖ} (p : (subSkE q (d + 1)).obj U)
        (f : U.unop ⟶ ⦋d⦌) (y : E.nonDegenerate d) (hf : p.1.1 = E.map f.op y.1),
        LnextApp U p = (liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2) := by
      intro U p f y hf
      dsimp only [LnextApp]
      split_ifs with hp
      · by_cases hbase : (SSet.stdSimplex.objEquiv.symm f, p.1.2) ∈ (prismBaseSub_fin.{u} d).obj U
        · have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y).2.1 U)
            ⟨(SSet.stdSimplex.objEquiv.symm f, p.1.2), hbase⟩
          change Ld.app U ⟨p.1, hp⟩ = (liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2)
          rw [show (liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2) =
              ((prismBaseSub_fin.{u} d).ι ≫ (liftY y).1).app U
                ⟨(SSet.stdSimplex.objEquiv.symm f, p.1.2), hbase⟩ from rfl, hfac]
          change Ld.app U ⟨p.1, hp⟩ = Ld.app U _
          congr 1; apply Subtype.ext; exact Prod.ext hf rfl
        · have hnot0 : ¬ (∀ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0) :=
            fun h0 ↦ hbase (Or.inl h0)
          have hnotb : SSet.stdSimplex.objEquiv.symm f ∉ (SSet.boundary.{u} d).obj U :=
            fun hb ↦ hbase (Or.inr hb)
          have hf_epi : Epi f := by
            rw [SimplexCategory.epi_iff_surjective]
            intro j; by_contra hj
            exact hnotb ((SSet.mem_boundary_iff_notMem_range (SSet.stdSimplex.objEquiv.symm f)).2
              ⟨j, hj⟩)
          rcases hp with h0 | h1 | hsk
          · exact absurd h0 hnot0
          · -- `q (E.map f.op y.1) = Fin.last (n + 1)` implies `q y.1 = Fin.last (n + 1)`
            -- since `f` is epi.
            have hqy_last : ∀ t : Fin (d + 1),
                (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y.1).1).toOrderHom t = Fin.last (n +
                  1) := by
              intro t
              obtain ⟨s, hs⟩ := (SimplexCategory.epi_iff_surjective (f := f)).1 hf_epi t
              have hnat := congrArg Subtype.val (NatTrans.naturality_apply q f.op y.1)
              have h1s := h1 s
              rw [hf, hnat] at h1s
              change (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y.1).1).toOrderHom (f.toOrderHom s) =
                Fin.last (n + 1) at h1s
              rwa [hs] at h1s
            have hld1 : Ld.app U ⟨p.1, Or.inr (Or.inl h1)⟩ = p.1.1 := hLd_1 p.1.1 p.1.2 h1
            rw [hld1, (liftY y).2.2.2 hqy_last]
            change p.1.1 =
              E.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm f)).op y.1
            rw [Equiv.apply_symm_apply]
            exact hf
          · exact absurd (sub_nondeg_lt p.1.1 hsk f y hf) (lt_irrefl d)
      · have ex := hmem_d_of_not_sk p hp
        let f' := Classical.choose ex
        have hf'_epi : Epi f' := Classical.choose (Classical.choose_spec ex)
        let y' := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
        have hf' : p.1.1 = E.map f'.op y'.1 :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))
        have hnotb : SSet.stdSimplex.objEquiv.symm f ∉ (SSet.boundary.{u} d).obj U := by
          intro hb
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hb
          obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ := simplex_epi_factor_fin f
          have hne_epi : ¬ Epi f := by
            rw [SimplexCategory.epi_iff_surjective]; intro hsurj
            obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
          exact hp (Or.inr (Or.inr ⟨c, hlt hne_epi, e, E.map m_f.op y.1, by
            rw [hf, hfac, sset_map_comp_apply_fin]; rfl⟩))
        have hf_epi : Epi f := by
          rw [SimplexCategory.epi_iff_surjective]
          intro j; by_contra hj
          exact hnotb ((SSet.mem_boundary_iff_notMem_range (SSet.stdSimplex.objEquiv.symm f)).2 ⟨j,
            hj⟩)
        have hyeq : y' = y := E.unique_nonDegenerate_simplex p.1.1 f' y' hf' f y hf
        have hfeq : f' = f := E.unique_nonDegenerate_map p.1.1 f' y' hf' f y hf
        subst hyeq; subst hfeq; rfl
    let Lnext : (subSkE q (d + 1) : SSet.{u}) ⟶ E :=
      { app := fun U ↦ TypeCat.ofHom (LnextApp U)
        naturality := fun U V φ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          by_cases hp : p.1 ∈ (subSkE q d).obj U
          · have hp' : ((subSkE q (d + 1)).toSSet.map φ p).1 ∈ (subSkE q d).obj V :=
            (subSkE q d).map φ hp
            change LnextApp V ((subSkE q (d + 1)).toSSet.map φ p) = E.map φ (LnextApp U p)
            dsimp only [LnextApp]
            rw [dite_eq_left hp', dite_eq_left hp]
            exact ConcreteCategory.congr_hom (Ld.naturality φ) ⟨p.1, hp⟩
          · obtain ⟨f, hf_epi, y, hf⟩ := hmem_d_of_not_sk p hp
            have hf' : E.map φ p.1.1 = E.map (φ.unop ≫ f).op y.1 := by
              rw [hf, sset_map_comp_apply_fin]; rfl
            change LnextApp V _ = E.map φ (LnextApp U p)
            rw [hLnext_eq_of_fac p f y hf, hLnext_eq_of_fac _ (φ.unop ≫ f) y hf']
            exact ConcreteCategory.congr_hom ((liftY y).1.naturality φ)
              ((SSet.stdSimplex.objEquiv.symm f,
                p.1.2) : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U) }
    refine ⟨⟨Lnext, ?_, ?_, ?_⟩, ?_⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      by_cases hp : p.1 ∈ (subSkE q d).obj U
      · change q.app U (LnextApp U p) = (pushforwardProjSub hS_closed q).app U p.1
        dsimp only [LnextApp]; simp only [hp, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hLd_q U) ⟨p.1, hp⟩
      · obtain ⟨f, hf_epi, y, hf⟩ := hmem_d_of_not_sk p hp
        change q.app U (LnextApp U p) = (pushforwardProjSub hS_closed q).app U p.1
        rw [hLnext_eq_of_fac p f y hf]
        have hq_y := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y).2.2.1 U)
          ((SSet.stdSimplex.objEquiv.symm f, p.1.2) : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
        change q.app U ((liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2)) = _
        rw [show q.app U ((liftY y).1.app U (SSet.stdSimplex.objEquiv.symm f, p.1.2)) =
            ((liftY y).1 ≫ q).app U (SSet.stdSimplex.objEquiv.symm f, p.1.2) from rfl, hq_y]
        change (pushforwardProjSub hS_closed q).app U (E.map f.op y.1, p.1.2) = _
        exact congrArg ((pushforwardProjSub hS_closed q).app U) (Prod.ext hf.symm rfl)
    · intro U x
      change LnextApp U _ = x
      have hmem : (x,
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) ∈ (subSkE q d).obj U :=
        Or.inl (fun _ ↦ rfl)
      dsimp only [LnextApp]; simp only [hmem, ↓reduceDIte]; exact hLd_0 x
    · intro U x ε hx1
      change LnextApp U _ = x
      have hmem : (x, ε) ∈ (subSkE q d).obj U := Or.inr (Or.inl hx1)
      dsimp only [LnextApp]; simp only [hmem, ↓reduceDIte]; exact hLd_1 x ε hx1
    · intro U p
      change LnextApp U _ = Ld.app U p
      have hmem : p.1 ∈ (subSkE q d).obj U := p.2
      dsimp only [LnextApp]; simp only [hmem, ↓reduceDIte]
  -- Build the tower of lifts `tower d` for all `d : ℕ`.
  let tower : ∀ d : ℕ, { ih : SubLiftAt hS_closed q (d + 1) //
      ∀ v : E _⦋0⦌,
        ih.1.app (op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, id1),
           Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
          chosenCoCart v } := Nat.rec ⟨lift01, hlift01_co⟩ fun d ih ↦
    let hex := hstep (d + 1) (by omega) ih.1 ih.2
    ⟨Classical.choose hex, fun v ↦
      (Classical.choose_spec hex ⟨(E.σ (0 : Fin 1) v, id1),
        Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩).trans (ih.2 v)⟩
  have htower_step : ∀ (d : ℕ) {U : SimplexCategoryᵒᵖ} (p : (subSkE q (d + 1)).obj U),
      (tower (d + 1)).1.1.app U ⟨p.1, subSkE_mono q (d + 1) U p.2⟩ =
        (tower d).1.1.app U p := fun d U p ↦ by
    exact Classical.choose_spec (hstep (d + 1) (by omega) (tower d).1 (tower d).2) p
  have htower_le : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {U : SimplexCategoryᵒᵖ}
      (p : (subSkE q (d₁ + 1)).obj U)
      (hp₂ : p.1 ∈ (subSkE q (d₂ + 1)).obj U),
      (tower d₂).1.1.app U ⟨p.1, hp₂⟩ = (tower d₁).1.1.app U p := by
    intro d₁ d₂ h
    induction h with
    | refl => intro _ _ _; rfl
    | @step k hk ih_k =>
        intro U p hp₂
        have hpk : p.1 ∈ (subSkE q (k + 1)).obj U := by
          rcases p.2 with h0 | h1 | ⟨r, hr, f, y, hy⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have hk' : d₁ ≤ k := hk
            exact Or.inr (Or.inr ⟨r, by omega, f, y, hy⟩)
        exact (htower_step k ⟨p.1, hpk⟩).trans (ih_k p hpk)
  -- Assemble `H : E ⊗ Δ[1] ⟶ E` from `tower U.unop.len`.
  let H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        (tower U.unop.len).1.1.app U
          ⟨p, Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let d := max U.unop.len V.unop.len
        have hpU_d : p ∈ (subSkE q (d + 1)).obj U :=
          Or.inr (Or.inr ⟨U.unop.len, by omega, 𝟙 U.unop, p.1, by simp⟩)
        have hpV_d : (E.map φ p.1, (Δ[1] : SSet.{u}).map φ p.2) ∈ (subSkE q (d + 1)).obj V :=
          Or.inr (Or.inr ⟨V.unop.len, by omega, 𝟙 V.unop, E.map φ p.1, by simp⟩)
        have hU := htower_le (le_max_left U.unop.len V.unop.len)
          ⟨p, Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)⟩ hpU_d
        have hV := htower_le (le_max_right U.unop.len V.unop.len)
          ⟨(E.map φ p.1, (Δ[1] : SSet.{u}).map φ p.2),
            Or.inr (Or.inr ⟨V.unop.len, Nat.lt_succ_self _, 𝟙 V.unop, E.map φ p.1, by simp⟩)⟩ hpV_d
        change (tower V.unop.len).1.1.app V
            ⟨(E.map φ p.1, (Δ[1] : SSet.{u}).map φ p.2), _⟩ =
          E.map φ ((tower U.unop.len).1.1.app U ⟨p, _⟩)
        rw [← hU, ← hV]
        exact ConcreteCategory.congr_hom ((tower d).1.1.naturality φ) ⟨p, hpU_d⟩ }
  refine ⟨H, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower U.unop.len).1.2.1 U)
      ⟨p, Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)⟩
  · intro U x
    change (tower U.unop.len).1.1.app U
      ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)), _⟩ = x
    exact (tower U.unop.len).1.2.2.1 x
  · intro U x ε hx1
    change (tower U.unop.len).1.1.app U ⟨(x, ε), _⟩ = x
    exact (tower U.unop.len).1.2.2.2 x ε hx1

/-- For any `Fin.last`-closed subcomplex `S ⊆ Δ[n + 1]` containing `Fin.last (n + 1)` and any
coCartesian fibration `q₀ : E₀ ⟶ Δ[n + 1]`, the fiber inclusion over `Fin.last (n + 1)` into
`pullback S.ι q₀` belongs to `rightAnodyneExtensions`. -/
private theorem coCartesianFibration_fiberLast_rightAnodyne_of_subcomplex
    {n : ℕ} {S : SSet.Subcomplex (Δ[n + 1] : SSet.{u})}
    (hS_last : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n +
      1))) ∈
      S.obj (op ⦋0⦌))
    (hS_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ S.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ S.obj U)
    {E₀ : SSet.{u}} (q₀ : E₀ ⟶ (Δ[n + 1] : SSet.{u})) [SSet.InnerFibration q₀]
    (hcoCart₀ : ∀ (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌) (x : E₀ _⦋0⦌),
      q₀.app (op ⦋0⦌) x = (Δ[n + 1] : SSet.{u}).δ 1 e →
      ∃ u : E₀ _⦋1⦌, q₀.app (op ⦋1⦌) u = e ∧ E₀.δ 1 u = x ∧ IsCoCartesianEdge q₀ u) :
    let vLastS : (Δ[0] : SSet.{u}) ⟶ (S : SSet.{u}) :=
      S.lift (simplexVertexLast n) (by
        rintro U _ ⟨s, rfl⟩
        have hs : s = (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          apply SSet.stdSimplex.ext; intro t; exact Fin.eq_zero _
        have hnat := NatTrans.naturality_apply (simplexVertexLast n)
          (SimplexCategory.const U.unop ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [hs]
        change (simplexVertexLast n).app (op U.unop)
          ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ∈ S.obj (op U.unop)
        rw [hnat]
        exact S.map (SimplexCategory.const U.unop ⦋0⦌ 0).op hS_last)
    UnderSliceFibrantReplacement.rightAnodyneExtensions
      (pullback.snd vLastS (pullback.fst S.ι q₀)) := by
  intro vLastS
  let E := pullback S.ι q₀
  let q : E ⟶ (S : SSet.{u}) := pullback.fst S.ι q₀
  obtain ⟨H_swap, hH_q, hH_0, hH_1⟩ :=
    exists_coCartesian_pushforward_homotopy_subcomplex hS_closed q₀ hcoCart₀
  let H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := (β_ (Δ[1] : SSet.{u}) E).hom ≫ H_swap
  let E_last := pullback vLastS q
  let ι : E_last ⟶ E := pullback.snd vLastS q
  have : Mono vLastS := by
    have : Mono (vLastS ≫ S.ι) := by
      change Mono (simplexVertexLast n)
      rw [NatTrans.mono_iff_mono_app]
      intro U
      rw [mono_iff_injective]
      intro a b _; apply SSet.stdSimplex.ext; intro t
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    exact mono_of_mono vLastS S.ι
  have : Mono ι := pullback.snd_of_mono
  let rE : E ⟶ E := CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H
  have hrE_q : rE ≫ q = SSet.stdSimplex.isTerminalObj₀.from E ≫ vLastS := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have hq := ConcreteCategory.congr_hom (NatTrans.congr_app hH_q U)
      ((x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) :
        (E ⊗ (Δ[1] : SSet.{u})).obj U)
    change (H_swap ≫ q).app U
      (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) = _
    rw [hq]; apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
    change (if (1 : Fin 2) =
      0 then (SSet.stdSimplex.objEquiv (q.app U x).1).toOrderHom t else Fin.last (n + 1)) =
      Fin.last (n + 1)
    rfl
  let r : E ⟶ E_last := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E) rE hrE_q.symm
  have hι_qLast : ∀ {U : SimplexCategoryᵒᵖ} (y : E_last.obj U) (t : Fin (U.unop.len + 1)),
      (SSet.stdSimplex.objEquiv (q.app U (ι.app U y)).1).toOrderHom t = Fin.last (n + 1) := by
    intro U y t
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := vLastS) (g := q)) U) y
    change (SSet.stdSimplex.objEquiv ((ι ≫ q).app U y).1).toOrderHom t = Fin.last (n + 1)
    rw [← hcond]; rfl
  have hr : ι ≫ r = 𝟙 E_last := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
      exact hH_1 (ι.app U y) _ (hι_qLast y)
  have h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H = 𝟙 E := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact hH_0 x
  have h1 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ H =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    dsimp only [H, r, ι, rE]
    rw [pullback.lift_snd]
    change H_swap.app U (p.2, (SSet.stdSimplex.δ (0 : Fin 2)).app U p.1) =
      H_swap.app U (p.2, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))
    congr 1
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
    ext t
    have h0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0 := Fin.eq_zero _
    change ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv p.1).toOrderHom
      t)).val = 1
    rw [h0]; rfl
  have hfix : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E_last ≫ ι := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact hH_1 (ι.app U p.2) p.1 (hι_qLast p.2)
  exact rightAnodyneExtensions_of_strongRetraction ι r hr H h0 h1 hfix

end Section1

/-!
### Section 2: Properness of CoCartesian Fibrations and Smoothness of Cartesian Fibrations

Establishes Lurie HTT 4.1.2.15 in the `allEdges`-localization setting:
- Every coCartesian fibration `p : E ⟶ B` is proper (pulling back any right anodyne map is
  an `allEdges`-`IsWLocalizationEquivalence`).
- Dually, every Cartesian fibration `p : E ⟶ B` is smooth (pulling back any left anodyne map
  is an `allEdges`-`IsWLocalizationEquivalence`).
-/

section Section2

private lemma isWLocalizationEquivalence_allEdges_of_rightAnodyne_fin
    {X Y : SSet.{u}} {i : X ⟶ Y} (hi : UnderSliceFibrantReplacement.rightAnodyneExtensions i) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) i (fun _ _ ↦ trivial) :=
  isWLocalizationEquivalence_allEdges_of_rightAnodyne i hi

private lemma coCartesianFibration_rightOuterHorn_pullback_allEdges_mem_monomorphisms_rlp
    (n : ℕ) {E : SSet.{u}} (q : E ⟶ (Δ[n + 1] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 1] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp
        (pullback.snd (SSet.horn (n + 1) (Fin.last (n + 1))).ι q) Q.obj) := by
  let STop : SSet.Subcomplex (Δ[n + 1] : SSet.{u}) := ⊤
  let SHorn : SSet.Subcomplex (Δ[n + 1] : SSet.{u}) := SSet.horn (n + 1) (Fin.last (n + 1))
  have hTop_last : SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ∈ STop.obj (op ⦋0⦌) := trivial
  have hTop_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ STop.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ STop.obj U := fun _ _ _ ↦ trivial
  have hHorn_last : SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ∈ SHorn.obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨0, Fin.ne_of_lt (Fin.pos_of_ne_zero (by simp [Fin.last])), ?_⟩
    rintro ⟨t, ht⟩
    change Fin.last (n + 1) = (0 : Fin (n + 2)) at ht
    have hval := congrArg Fin.val ht
    simp [Fin.last] at hval
  have hHorn_closed : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj U)
      (ε : (Δ[1] : SSet.{u}).obj U), x ∈ SHorn.obj U →
      (simplexLastContractionMap n).app U (x, ε) ∈ SHorn.obj U := by
    intro U x ε hx
    rw [SSet.mem_horn_iff_notMem_range] at hx ⊢
    obtain ⟨m, hm_ne, hm_not⟩ := hx
    refine ⟨m, hm_ne, ?_⟩
    rintro ⟨t, ht⟩
    change (if (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then
        (SSet.stdSimplex.objEquiv x).toOrderHom t else Fin.last (n + 1)) = m at ht
    split_ifs at ht with hε
    · exact hm_not ⟨t, ht⟩
    · exact hm_ne ht.symm
  -- 1. Fiber over `Fin.last (n + 1)` into `pullback STop.ι q` is right anodyne.
  have hTopRA := coCartesianFibration_fiberLast_rightAnodyne_of_subcomplex
    hTop_last hTop_closed q hcoCart
  -- 2. Fiber over `Fin.last (n + 1)` into `pullback SHorn.ι q` is right anodyne.
  have hHornRA := coCartesianFibration_fiberLast_rightAnodyne_of_subcomplex
    hHorn_last hHorn_closed q hcoCart
  -- Convert both to `IsWLocalizationEquivalence` and compare with `pullback (simplexVertexLast n) q
  -- ⟶ E`.
  let vLastTop : (Δ[0] : SSet.{u}) ⟶ (STop : SSet.{u}) :=
    STop.lift (simplexVertexLast n) (fun _ _ _ ↦ trivial)
  let vLastHorn : (Δ[0] : SSet.{u}) ⟶ (SHorn : SSet.{u}) :=
    SHorn.lift (simplexVertexLast n) (by
      rintro U _ ⟨s, rfl⟩
      have hs : s = (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro t; exact Fin.eq_zero _
      have hnat := NatTrans.naturality_apply (simplexVertexLast n)
        (SimplexCategory.const U.unop ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rw [hs]
      change (simplexVertexLast n).app (op U.unop)
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ∈ SHorn.obj (op U.unop)
      rw [hnat]
      exact SHorn.map (SimplexCategory.const U.unop ⦋0⦌ 0).op hHorn_last)
  have hEqTop : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback vLastTop (pullback.fst STop.ι q)))
        (WY := allEdges (pullback STop.ι q))
        (pullback.snd vLastTop (pullback.fst STop.ι q)) (fun _ _ ↦ trivial) Q) :=
    isWLocalizationEquivalence_allEdges_of_rightAnodyne_fin hTopRA Q
  have hEqHorn : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback vLastHorn (pullback.fst SHorn.ι q)))
        (WY := allEdges (pullback SHorn.ι q))
        (pullback.snd vLastHorn (pullback.fst SHorn.ι q)) (fun _ _ ↦ trivial) Q) :=
    isWLocalizationEquivalence_allEdges_of_rightAnodyne_fin hHornRA Q
  -- Isomorphism `pullback STop.ι q ≅ E` via `pullback.snd STop.ι q`.
  have : IsIso STop.ι := by
    refine ⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x, trivial⟩
              naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
  let eTop : pullback STop.ι q ≅ E :=
    { hom := pullback.snd STop.ι q
      inv := pullback.lift (q ≫ inv STop.ι) (𝟙 E) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
            ← pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        · simp
      inv_hom_id := by simp }
  -- Isomorphism `pullback vLastTop (pullback.fst STop.ι q) ≅ pullback vLastHorn (pullback.fst
  -- SHorn.ι q)`.
  let eFib : pullback vLastHorn (pullback.fst SHorn.ι q) ≅
      pullback vLastTop (pullback.fst STop.ι q) :=
    { hom := pullback.lift
        (pullback.fst vLastHorn (pullback.fst SHorn.ι q))
        (pullback.snd vLastHorn (pullback.fst SHorn.ι q) ≫ pullback.lift
          (pullback.fst SHorn.ι q ≫ SSet.Subcomplex.homOfLE (le_top : SHorn ≤ STop))
          (pullback.snd SHorn.ι q)
          (by rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]; exact pullback.condition))
        (by
          apply (cancel_mono STop.ι).1
          rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
            Category.assoc]
          change pullback.fst vLastHorn (pullback.fst SHorn.ι q) ≫ vLastTop ≫ STop.ι =
            pullback.snd vLastHorn (pullback.fst SHorn.ι q) ≫ pullback.fst SHorn.ι q ≫ SHorn.ι
          rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
          simp [vLastHorn, vLastTop])
      inv := pullback.lift
        (pullback.fst vLastTop (pullback.fst STop.ι q))
        (pullback.lift
          (pullback.fst vLastTop (pullback.fst STop.ι q) ≫ vLastHorn)
          (pullback.snd vLastTop (pullback.fst STop.ι q) ≫ pullback.snd STop.ι q)
          (by
            rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, ← pullback.condition,
              ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc,
              SSet.Subcomplex.lift_ι]))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · apply (cancel_mono STop.ι).1
            simp only [Category.assoc, Category.id_comp,
              pullback.lift_snd_assoc, pullback.lift_fst_assoc,
              SSet.Subcomplex.homOfLE_ι]
            rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc,
              SSet.Subcomplex.lift_ι]
            simp [vLastTop]
          · simp }
  have hfac :
      eFib.hom ≫ pullback.snd vLastTop (pullback.fst STop.ι q) ≫ eTop.hom =
      pullback.snd vLastHorn (pullback.fst SHorn.ι q) ≫ pullback.snd SHorn.ι q := by
    simp [eFib, eTop]
  have hIsoEq : ∀ {U V : SSet.{u}} (e : U ≅ V),
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges U) (WY := allEdges V) e.hom (fun _ _ ↦ trivial) Q) := by
    intro U V e
    refine isBicategoricalEquivalence_of_monomorphisms_rlp _ fun A B f _ ↦ ⟨fun {u v} sq ↦ ?_⟩
    let invM := relativeInternalHomPrecompQCatOfMarking
      (WX := allEdges V) (WY := allEdges U) e.inv (fun _ _ ↦ trivial) Q
    have hhi : (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges U) (WY := allEdges V) e.hom (fun _ _ ↦ trivial) Q).hom ≫ invM.hom =
          𝟙 _ := by
      have hcomp := relativeInternalHomPrecompQCatOfMarking_comp
        (WX := allEdges V) (WY := allEdges U) (WZ := allEdges V)
        e.inv (fun _ _ ↦ trivial) e.hom (fun _ _ ↦ trivial) Q
      have hid : (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges V) (WY := allEdges V) (𝟙 V) (fun _ _ ↦ trivial) Q).hom = 𝟙 _ := by
        apply (cancel_mono (relativeInternalHom (allEdges V) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
        rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.id_comp]
        unfold internalHomPrecomp; simp
      rw [← hid, ← e.inv_hom_id]
      exact congrArg (fun m ↦ m.hom) hcomp.symm
    have hih : invM.hom ≫ (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges U) (WY := allEdges V) e.hom (fun _ _ ↦ trivial) Q).hom = 𝟙 _ := by
      have hcomp := relativeInternalHomPrecompQCatOfMarking_comp
        (WX := allEdges U) (WY := allEdges V) (WZ := allEdges U)
        e.hom (fun _ _ ↦ trivial) e.inv (fun _ _ ↦ trivial) Q
      have hid : (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges U) (WY := allEdges U) (𝟙 U) (fun _ _ ↦ trivial) Q).hom = 𝟙 _ := by
        apply (cancel_mono (relativeInternalHom (allEdges U) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
        rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.id_comp]
        unfold internalHomPrecomp; simp
      rw [← hid, ← e.hom_inv_id]
      exact congrArg (fun m ↦ m.hom) hcomp.symm
    refine ⟨⟨{
      l := v ≫ invM.hom
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, hhi, Category.comp_id]
      fac_right := by rw [Category.assoc, hih, Category.comp_id]
    }⟩⟩
  have hEqFull : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback vLastHorn (pullback.fst SHorn.ι q))) (WY := allEdges E)
        (pullback.snd vLastHorn (pullback.fst SHorn.ι q) ≫ pullback.snd SHorn.ι q)
        (fun _ _ ↦ trivial) Q) := by
    rw [← hfac]
    have hcomp1 := relativeInternalHomPrecompQCatOfMarking_comp
      (WX := allEdges (pullback vLastHorn (pullback.fst SHorn.ι q)))
      (WY := allEdges (pullback vLastTop (pullback.fst STop.ι q)))
      (WZ := allEdges E)
      eFib.hom (fun _ _ ↦ trivial)
      (pullback.snd vLastTop (pullback.fst STop.ι q) ≫ eTop.hom) (fun _ _ ↦ trivial) Q
    have hcomp2 := relativeInternalHomPrecompQCatOfMarking_comp
      (WX := allEdges (pullback vLastTop (pullback.fst STop.ι q)))
      (WY := allEdges (pullback STop.ι q))
      (WZ := allEdges E)
      (pullback.snd vLastTop (pullback.fst STop.ι q)) (fun _ _ ↦ trivial)
      eTop.hom (fun _ _ ↦ trivial) Q
    rw [← hcomp1, ← hcomp2]
    exact ((hIsoEq eTop).comp hEqTop).comp (hIsoEq eFib)
  have hcompMain := relativeInternalHomPrecompQCatOfMarking_comp
    (WX := allEdges (pullback vLastHorn (pullback.fst SHorn.ι q)))
    (WY := allEdges (pullback SHorn.ι q))
    (WZ := allEdges E)
    (pullback.snd vLastHorn (pullback.fst SHorn.ι q)) (fun _ _ ↦ trivial)
    (pullback.snd SHorn.ι q) (fun _ _ ↦ trivial) Q
  have hEqMain : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback SHorn.ι q)) (WY := allEdges E)
        (pullback.snd SHorn.ι q) (fun _ _ ↦ trivial) Q) :=
    IsBicategoricalEquivalence.of_comp_right hEqHorn (hcompMain.symm ▸ hEqFull)
  have : Mono (pullback.snd SHorn.ι q) := pullback.snd_of_mono
  exact allEdgesRelativePrecomp_mem_monomorphisms_rlp_of_isBicategoricalEquivalence _ Q hEqMain

private lemma edgeIsEquivalence_of_edge_eq_fin {Q : SSet.{u}} {a b c d : Q _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₂) :
    EdgeIsEquivalence e₁ := by
  have hsrc : a = c := by rw [← e₁.src_eq, h, e₂.src_eq]
  have htgt : b = d := by rw [← e₁.tgt_eq, h, e₂.tgt_eq]
  subst hsrc; subst htgt
  have heq : e₁ = e₂ := by cases e₁; cases e₂; cases h; rfl
  rwa [heq]

private lemma coCartesianFibration_innerHorn_invertsAllEdges_of_restriction
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (Q : SSet.QCat.{u}) (F : E ⟶ Q.obj)
    (hF : ∀ (e : (pullback (SSet.horn (n + 2) k).ι q) _⦋1⦌),
      EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd (SSet.horn (n + 2) k).ι q ≫
        F).app (op ⦋1⦌) e))) :
    ∀ (e : E _⦋1⦌), EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) e)) := by
  have hmem_case : ∀ (e : E _⦋1⦌),
      q.app (op ⦋1⦌) e ∈ (SSet.horn (n + 2) k : SSet.Subcomplex (Δ[n +
        2] : SSet.{u})).obj (op ⦋1⦌) →
      EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) e)) := by
    intro e he
    let ePbMap : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.horn (n + 2) k).ι q :=
      pullback.lift
        (SSet.yonedaEquiv.symm (⟨q.app (op ⦋1⦌) e, he⟩ : (SSet.horn (n + 2) k : SSet.{u}) _⦋1⦌))
        (SSet.yonedaEquiv.symm e) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]; rfl)
    let ePb : (pullback (SSet.horn (n + 2) k).ι q) _⦋1⦌ := SSet.yonedaEquiv ePbMap
    have hsnd : (pullback.snd (SSet.horn (n + 2) k).ι q).app (op ⦋1⦌) ePb = e := by
      change SSet.yonedaEquiv (ePbMap ≫ pullback.snd (SSet.horn (n + 2) k).ι q) = e
      dsimp only [ePbMap]; rw [pullback.lift_snd, Equiv.apply_symm_apply]
    have hEq := hF ePb
    refine edgeIsEquivalence_of_edge_eq_fin ?_ hEq
    change F.app (op ⦋1⦌) e = F.app (op ⦋1⦌) ((pullback.snd (SSet.horn (n +
      2) k).ι q).app (op ⦋1⦌) ePb)
    rw [hsnd]
  intro e
  by_cases he : q.app (op ⦋1⦌) e ∈
      (SSet.horn (n + 2) k : SSet.Subcomplex (Δ[n + 2] : SSet.{u})).obj (op ⦋1⦌)
  · exact hmem_case e he
  · -- `q e ∉ Λ[n + 2, k]` forces `n = 0`, `k = 1`, `q e 0 = 0`, `q e 1 = 2`.
    let qe := q.app (op ⦋1⦌) e
    have hnot : ∀ m : Fin (n + 3), m ≠ k →
        ∃ i : Fin 2, (SSet.stdSimplex.objEquiv qe).toOrderHom i = m := by
      intro m hmk; by_contra hno
      exact he ((SSet.mem_horn_iff_notMem_range qe k).2 ⟨m, hmk, hno⟩)
    obtain ⟨i0, hi0⟩ := hnot 0 (Fin.ne_of_lt hk0)
    obtain ⟨ilast, hilast⟩ := hnot (Fin.last (n + 2)) (Fin.ne_of_gt hkn)
    have hmono := (SSet.stdSimplex.objEquiv qe).toOrderHom.monotone
    have hqe0 : (SSet.stdSimplex.objEquiv qe).toOrderHom 0 = 0 := by
      have hle : (SSet.stdSimplex.objEquiv qe).toOrderHom 0 ≤
          (SSet.stdSimplex.objEquiv qe).toOrderHom i0 := hmono (Fin.zero_le i0)
      rw [hi0] at hle; exact le_antisymm hle (Fin.zero_le _)
    have hqe1 : (SSet.stdSimplex.objEquiv qe).toOrderHom 1 = Fin.last (n + 2) := by
      have hle : (SSet.stdSimplex.objEquiv qe).toOrderHom ilast ≤
          (SSet.stdSimplex.objEquiv qe).toOrderHom 1 := hmono (Fin.le_last ilast)
      rw [hilast] at hle; exact le_antisymm (Fin.le_last _) hle
    have hn0 : n = 0 := by
      by_contra hnpos
      have hgt : 1 ≤ n := Nat.pos_of_ne_zero hnpos
      let m : Fin (n + 3) := if k.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hmk : m ≠ k := by
        dsimp only [m]
        split_ifs with h1 <;> (intro h; have hval := congrArg Fin.val h; simp at hval; omega)
      have hm0 : m ≠ 0 := by
        dsimp only [m]
        split_ifs with h1 <;> (intro h; have hval := congrArg Fin.val h; simp at hval)
      have hmlast : m ≠ Fin.last (n + 2) := by
        dsimp only [m]; split_ifs with h1
        · intro h; have hval := congrArg Fin.val h; simp [Fin.last] at hval; omega
        · intro h; have hval := congrArg Fin.val h; simp [Fin.last] at hval
      obtain ⟨i, hi⟩ := hnot m hmk
      fin_cases i
      · exact hm0 (hi.symm.trans hqe0)
      · exact hmlast (hi.symm.trans hqe1)
    subst hn0
    have hk1 : k = 1 := by
      fin_cases k
      · exact absurd hk0 (by decide)
      · rfl
      · exact absurd hkn (by decide)
    subst hk1
    -- Lift `uBase : 0 → 1` (`δ 2 : Δ[1] ⟶ Δ[2]`) starting at `E.δ 1 e` as a `q`-coCartesian edge.
    let uBase : (Δ[2] : SSet.{u}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3))
    have hqe_src : q.app (op ⦋0⦌) (E.δ (1 : Fin 2) e) = (Δ[2] : SSet.{u}).δ (1 : Fin 2) uBase := by
      change q.app (op ⦋0⦌) (E.map (SimplexCategory.δ (1 : Fin 2)).op e) = _
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (1 : Fin 2)).op e]
      apply SSet.stdSimplex.ext; intro i
      have hi0' : i = 0 := Fin.eq_zero i; subst hi0'
      exact hqe0
    obtain ⟨u, hu_q, hu_src, hu_co⟩ := hcoCart uBase (E.δ (1 : Fin 2) e) hqe_src
    -- Fill the special left outer horn `Λ[2, 0] ⟶ E` with `d_2 ↦ u` and `d_1 ↦ e` over `𝟙 Δ[2]`.
    have hcompat : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
      apply SSet.yonedaEquiv.injective
      change E.δ (1 : Fin 2) u = E.δ (1 : Fin 2) e
      exact hu_src
    let fHorn : (Λ[2, 0] : SSet.{u}) ⟶ E :=
      SSet.horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm e) hcompat
    have hsq_horn : CommSq fHorn (SSet.horn 2 0).ι q (𝟙 (Δ[2] : SSet.{u})) := by
      refine ⟨?_⟩
      rw [Category.comp_id]
      apply SSet.horn₂₀.isPushout.hom_ext
      · rw [← Category.assoc, SSet.horn₂₀.isPushout.inl_desc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hu_q
      · rw [← Category.assoc, SSet.horn₂₀.isPushout.inr_desc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply SSet.stdSimplex.ext; intro j; fin_cases j
        · exact hqe0
        · exact hqe1
    have h01 : specialLeftHornEdge fHorn = u := by
      have h1 : specialLeftHornLeadingEdge 0 ≫ fHorn = SSet.yonedaEquiv.symm u := by
        rw [specialLeftHornLeadingEdge_zero]
        exact SSet.horn₂₀.isPushout.inl_desc _ _ _
      exact (congrArg SSet.yonedaEquiv h1).trans (Equiv.apply_symm_apply _ _)
    obtain ⟨l, hl_left, hl_right⟩ :=
      (isCoCartesianEdge_iff_leftHorn q u).1 hu_co 0 fHorn (𝟙 (Δ[2] : SSet.{u})) hsq_horn.w h01
    let σ : E _⦋2⦌ := SSet.yonedaEquiv l
    have hσ_q : q.app (op ⦋2⦌) σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
      rw [← SSet.yonedaEquiv_comp, hl_right]; rfl
    have hσ_d2 : E.δ (2 : Fin 3) σ = u := by
      have h2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ l = SSet.yonedaEquiv.symm u := by
        calc SSet.stdSimplex.δ (2 : Fin 3) ≫ l
            = SSet.horn₂₀.ι₀₁ ≫ (SSet.horn 2 (0 : Fin 3)).ι ≫ l := rfl
          _ = SSet.horn₂₀.ι₀₁ ≫ fHorn := by rw [hl_left]
          _ = SSet.yonedaEquiv.symm u := SSet.horn₂₀.isPushout.inl_desc _ _ _
      have h2' := congrArg SSet.yonedaEquiv h2
      rw [Equiv.apply_symm_apply] at h2'
      rw [← h2']
      exact (NatTrans.naturality_apply l (SimplexCategory.δ (2 : Fin 3)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
    have hσ_d1 : E.δ (1 : Fin 3) σ = e := by
      have h1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ l = SSet.yonedaEquiv.symm e := by
        calc SSet.stdSimplex.δ (1 : Fin 3) ≫ l
            = SSet.horn₂₀.ι₀₂ ≫ (SSet.horn 2 (0 : Fin 3)).ι ≫ l := rfl
          _ = SSet.horn₂₀.ι₀₂ ≫ fHorn := by rw [hl_left]
          _ = SSet.yonedaEquiv.symm e := SSet.horn₂₀.isPushout.inr_desc _ _ _
      have h1' := congrArg SSet.yonedaEquiv h1
      rw [Equiv.apply_symm_apply] at h1'
      rw [← h1']
      exact (NatTrans.naturality_apply l (SimplexCategory.δ (1 : Fin 3)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
    have hd2_mem : q.app (op ⦋1⦌) (E.δ (2 : Fin 3) σ) ∈
        (SSet.horn 2 1 : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) := by
      change q.app (op ⦋1⦌) (E.map (SimplexCategory.δ (2 : Fin 3)).op σ) ∈ _
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (2 : Fin 3)).op σ, hσ_q]
      exact (SSet.mem_horn_iff_notMem_range _ 1).2 ⟨2, by decide, by
        rintro ⟨t, ht⟩; fin_cases t <;> exact absurd ht (by decide)⟩
    have hd0_mem : q.app (op ⦋1⦌) (E.δ (0 : Fin 3) σ) ∈
        (SSet.horn 2 1 : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) := by
      change q.app (op ⦋1⦌) (E.map (SimplexCategory.δ (0 : Fin 3)).op σ) ∈ _
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (0 : Fin 3)).op σ, hσ_q]
      exact (SSet.mem_horn_iff_notMem_range _ 1).2 ⟨0, by decide, by
        rintro ⟨t, ht⟩; fin_cases t <;> exact absurd ht (by decide)⟩
    have hEq2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ))) := by
      refine edgeIsEquivalence_of_edge_eq_fin ?_ (hmem_case (E.δ (2 : Fin 3) σ) hd2_mem)
      exact (NatTrans.naturality_apply F (SimplexCategory.δ (2 : Fin 3)).op σ).symm
    have hEq0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) σ))) := by
      refine edgeIsEquivalence_of_edge_eq_fin ?_ (hmem_case (E.δ (0 : Fin 3) σ) hd0_mem)
      exact (NatTrans.naturality_apply F (SimplexCategory.δ (0 : Fin 3)).op σ).symm
    have hEq1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ))) := by
      let f0 : SSet.Edge (Q.obj.δ 1 (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ)))
          (Q.obj.δ 0 (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ))) :=
        SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ))
      let g0 : SSet.Edge (Q.obj.δ 0 (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ)))
          (Q.obj.δ 0 (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) σ))) :=
        ⟨Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) σ), by
          change Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 :
            Fin 3)).op _) =
            Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin
              3)).op _)
          rw [sset_map_comp_apply_fin, sset_map_comp_apply_fin]
          have hδ : (SimplexCategory.δ (0 : Fin 3)).op ≫ (SimplexCategory.δ (1 : Fin 2)).op =
              (SimplexCategory.δ (2 : Fin 3)).op ≫ (SimplexCategory.δ (0 : Fin 2)).op :=
            congrArg Quiver.Hom.op (by ext t; have := Fin.eq_zero t; subst this; rfl)
          rw [hδ], rfl⟩
      let h0 : SSet.Edge (Q.obj.δ 1 (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) σ)))
          (Q.obj.δ 0 (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) σ))) :=
        ⟨Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ), by
          change Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 :
            Fin 3)).op _) =
            Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin
              3)).op _)
          rw [sset_map_comp_apply_fin, sset_map_comp_apply_fin]
          have hδ : (SimplexCategory.δ (1 : Fin 3)).op ≫ (SimplexCategory.δ (1 : Fin 2)).op =
              (SimplexCategory.δ (2 : Fin 3)).op ≫ (SimplexCategory.δ (1 : Fin 2)).op :=
            congrArg Quiver.Hom.op (by ext t; have := Fin.eq_zero t; subst this; rfl)
          rw [hδ], by
          change Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 :
            Fin 3)).op _) =
            Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 : Fin
              3)).op _)
          rw [sset_map_comp_apply_fin, sset_map_comp_apply_fin]
          have hδ : (SimplexCategory.δ (1 : Fin 3)).op ≫ (SimplexCategory.δ (0 : Fin 2)).op =
              (SimplexCategory.δ (0 : Fin 3)).op ≫ (SimplexCategory.δ (0 : Fin 2)).op :=
            congrArg Quiver.Hom.op (by ext t; have := Fin.eq_zero t; subst this; rfl)
          rw [hδ]⟩
      have hcomp_s : SSet.Edge.CompStruct f0 g0 h0 :=
        ⟨F.app (op ⦋2⦌) σ, rfl, rfl, rfl⟩
      have hg0_eq : EdgeIsEquivalence g0 :=
        edgeIsEquivalence_of_edge_eq_fin (e₁ := g0) (e₂ := SSet.Edge.mk' _) rfl hEq0
      exact edgeIsEquivalence_of_edge_eq_fin (e₁ := SSet.Edge.mk' _) (e₂ := h0) rfl
        (EdgeIsEquivalence.comp hcomp_s hEq2 hg0_eq)
    refine edgeIsEquivalence_of_edge_eq_fin ?_ hEq1
    rw [← hσ_d1]
    exact NatTrans.naturality_apply F (SimplexCategory.δ (1 : Fin 3)).op σ

private lemma coCartesianFibration_innerHorn_pullback_allEdges_mem_monomorphisms_rlp
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) := by
  have : Mono (pullback.snd (SSet.horn (n + 2) k).ι q) := pullback.snd_of_mono
  have hAmbIso : QCatIsofibration (internalHomPrecomp (pullback.snd (SSet.horn (n +
    2) k).ι q) Q.obj) :=
    qcatIsofibration_functorQCatRestriction _ Q
  have hAmbEq :=
    simplex_horn_pullback_coCartesianFibration_isBicategoricalEquivalence n k hk0 hkn q hcoCart Q
  have hAmbRLP : (monomorphisms SSet.{u}).rlp
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence _ hAmbIso hAmbEq
  intro A B i hi
  constructor
  intro u v sq
  have hsq_amb : CommSq
      (u ≫ (relativeInternalHom (allEdges E) Q.obj).ι) i
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj)
      (v ≫ (relativeInternalHom (allEdges (pullback (SSet.horn (n + 2) k).ι q)) Q.obj).ι) := by
    refine ⟨?_⟩
    rw [Category.assoc, ← allEdgesRelativePrecomp_comp_ι, ← Category.assoc, sq.w, Category.assoc]
  have : HasLiftingProperty i (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    hAmbRLP i hi
  let l_amb : B ⟶ (ihom E).obj Q.obj := hsq_amb.lift
  have hl_range : SSet.Subcomplex.range l_amb ≤ relativeInternalHom (allEdges E) Q.obj := by
    rintro U _ ⟨s, rfl⟩
    refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun idx ↦ ?_
    intro e _
    refine edgeIsEquivalence_of_edge_eq_fin (e₁ := (SSet.Edge.mk' e).map _) (e₂ :=
      SSet.Edge.mk' _) rfl
      (coCartesianFibration_innerHorn_invertsAllEdges_of_restriction n k hk0 hkn q hcoCart Q
        (internalHomVertexMap E Q.obj (((ihom E).obj Q.obj).map
          (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s))) ?_
        e)
    intro ePb
    have hnat := NatTrans.naturality_apply
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj)
      (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s)
    have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hsq_amb.fac_right U) s
    have hv_mem := (v.app U s).2
    have hres := (mem_fullSubcomplexOnVertices_iff _ _ _).1 hv_mem idx ePb trivial
    have hv_eq : internalHomVertexMap (pullback (SSet.horn (n + 2) k).ι q) Q.obj
        (((ihom (pullback (SSet.horn (n + 2) k).ι q)).obj Q.obj).map
          (SimplexCategory.const ⦋0⦌ U.unop idx).op (v.app U s).1) =
        pullback.snd (SSet.horn (n + 2) k).ι q ≫
          internalHomVertexMap E Q.obj (((ihom E).obj Q.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s)) := by
      rw [← internalHomVertexMap_precomp]
      congr 1
      rw [hnat]
      exact congrArg (((ihom _).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop idx).op) hfac.symm
    rw [← hv_eq]
    exact edgeIsEquivalence_of_edge_eq_fin (e₁ := SSet.Edge.mk' _) (e₂ :=
      (SSet.Edge.mk' ePb).map _) rfl hres
  let l : B ⟶ (relativeInternalHom (allEdges E) Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift l_amb hl_range
  refine ⟨⟨{
    l := l
    fac_left := by
      apply (cancel_mono (relativeInternalHom (allEdges E) Q.obj).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hsq_amb.fac_left
    fac_right := by
      apply (cancel_mono (relativeInternalHom (allEdges (pullback (SSet.horn (n +
        2) k).ι q)) Q.obj).ι).1
      rw [Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact hsq_amb.fac_right
  }⟩⟩

private lemma pullback_coCartesian_lifts {E B B' : SSet.{u}}
    (p : E ⟶ B) (g : B' ⟶ B)
    (hcoCart : ∀ (e : B _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u) :
    ∀ (e : B' _⦋1⦌) (x : (pullback g p) _⦋0⦌),
      (pullback.fst g p).app (op ⦋0⦌) x = B'.δ 1 e →
      ∃ u : (pullback g p) _⦋1⦌,
        (pullback.fst g p).app (op ⦋1⦌) u = e ∧
        (pullback g p).δ 1 u = x ∧
        IsCoCartesianEdge (pullback.fst g p) u := by
  intro e x hx
  have hpx : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) x) = B.δ 1 (g.app (op ⦋1⦌) e) := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) x
    change (pullback.snd g p ≫ p).app (op ⦋0⦌) x = B.δ 1 (g.app (op ⦋1⦌) e)
    rw [← hcond]
    change g.app (op ⦋0⦌) ((pullback.fst g p).app (op ⦋0⦌) x) = _
    rw [hx]
    exact NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op e
  obtain ⟨uE, huE_p, huE_d1, huE_co⟩ :=
    hcoCart (g.app (op ⦋1⦌) e) ((pullback.snd g p).app (op ⦋0⦌) x) hpx
  let uMap : (Δ[1] : SSet.{u}) ⟶ pullback g p :=
    pullback.lift (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm uE) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact huE_p.symm)
  let u : (pullback g p) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_fst : (pullback.fst g p).app (op ⦋1⦌) u = e := by
    change SSet.yonedaEquiv (uMap ≫ pullback.fst g p) = e
    dsimp only [uMap]; rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have hu_snd : (pullback.snd g p).app (op ⦋1⦌) u = uE := by
    change SSet.yonedaEquiv (uMap ≫ pullback.snd g p) = uE
    dsimp only [uMap]; rw [pullback.lift_snd, Equiv.apply_symm_apply]
  have hu_d1 : (pullback g p).δ 1 u = x := by
    have h : SSet.yonedaEquiv.symm ((pullback g p).δ 1 u) = SSet.yonedaEquiv.symm x := by
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (pullback.fst g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (1 : Fin
          2)).op u) = _
        rw [NatTrans.naturality_apply (pullback.fst g p) (SimplexCategory.δ (1 : Fin 2)).op u,
          hu_fst]
        exact hx.symm
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (1 : Fin
          2)).op u) = _
        rw [NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (1 : Fin 2)).op u,
          hu_snd]
        exact huE_d1
    exact SSet.yonedaEquiv.symm.injective h
  refine ⟨u, hu_fst, hu_d1, ?_⟩
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f h hsq h01
  have hsq' : (f ≫ pullback.snd g p) ≫ p = (SSet.horn (n + 2) 0).ι ≫ (h ≫ g) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsq, Category.assoc]
  have h01' : specialLeftHornEdge (f ≫ pullback.snd g p) = uE := by
    change (pullback.snd g p).app (op ⦋1⦌) (specialLeftHornEdge f) = uE
    rw [h01]; exact hu_snd
  obtain ⟨l, hl_left, hl_right⟩ :=
    (isCoCartesianEdge_iff_leftHorn p uE).1 huE_co n (f ≫ pullback.snd g p) (h ≫ g) hsq' h01'
  refine ⟨pullback.lift h l hl_right.symm, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]; exact hsq.symm
  · rw [Category.assoc, pullback.lift_snd]; exact hl_left

private lemma pStarProdMap_qcatPointwiseCore_rightFibration_of_coCartesian
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (hcoCart : ∀ (e : B _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u)
    (Q : SSet.QCat.{u}) (m : ℕ) :
    RightFibration
      (pStarProdMap p (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι)) := by
  refine ⟨fun A B' i hi ↦ ?_⟩
  cases hi with
  | intro k hk0 =>
      rename_i n
      refine hasLiftingProperty_pStarProdMap_of_pullback p _ (SSet.horn (n + 1) k).ι fun g ↦ ?_
      have : SSet.InnerFibration (pullback.fst g p) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback g p)
      have hcoPb := pullback_coCartesian_lifts p g hcoCart
      rw [hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp]
      by_cases hklast : k = Fin.last (n + 1)
      · subst hklast
        exact coCartesianFibration_rightOuterHorn_pullback_allEdges_mem_monomorphisms_rlp n
          (pullback.fst g p) hcoPb Q (SSet.boundary.{u} m).ι (monomorphisms.infer_property _)
      · cases n with
        | zero =>
            exfalso
            fin_cases k
            · exact absurd hk0 (by decide)
            · exact hklast rfl
        | succ n' =>
            have hkn : k < Fin.last (n' + 2) := lt_of_le_of_ne (Fin.le_last k) hklast
            exact coCartesianFibration_innerHorn_pullback_allEdges_mem_monomorphisms_rlp n' k hk0
              hkn
              (pullback.fst g p) hcoPb Q (SSet.boundary.{u} m).ι (monomorphisms.infer_property _)

/-- **Properness of Every CoCartesian Fibration (Lurie HTT 4.1.2.15)**:
pulling back any `rightAnodyneExtensions` morphism `j : X ⟶ Y` (over `g : Y ⟶ B`) along any
coCartesian fibration `p : E ⟶ B` is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem coCartesianFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    {E B X Y : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (hcoCart : ∀ (e : B _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u)
    {j : X ⟶ Y} (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j) (g : Y ⟶ B) :
    IsWLocalizationEquivalence
      (allEdges (pullback (j ≫ g) p)) (allEdges (pullback g p))
      (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  intro Q
  have hrlp : (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) Q.obj) := by
    apply markedRestricted_mem_monomorphisms_rlp
    intro m
    rw [← hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp]
    have : RightFibration
        (pStarProdMap p (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι)) :=
      pStarProdMap_qcatPointwiseCore_rightFibration_of_coCartesian p hcoCart Q m
    have : HasLiftingProperty j
        (pStarProdMap p (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι)) :=
      UnderSliceFibrantReplacement.rightAnodyneExtensions_hasLiftingProperty hj
    exact hasLiftingProperty_pullback_of_pStarProdMap p _ j g
  have hEq := isBicategoricalEquivalence_of_monomorphisms_rlp
    (ObjectProperty.homMk
      (allEdgesRelativePrecomp
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) Q.obj) :
      relativeInternalHomQCat (allEdges (pullback g p)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ⟶
      relativeInternalHomQCat (allEdges (pullback (j ≫ g) p)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _))
    hrlp
  convert hEq using 1
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact (allEdgesRelativePrecomp_eq_ofMarking _ Q).symm

/-- **Smoothness of Every Cartesian Fibration (exact dual via `SSet.opFunctor`)**:
pulling back any `leftAnodyneExtensions` morphism `j : X ⟶ Y` (over `g : Y ⟶ B`) along any
Cartesian fibration `p : E ⟶ B` is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem cartesianFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    {E B X Y : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (hCart : ∀ (e : B _⦋1⦌) (y : E _⦋0⦌),
      p.app (op ⦋0⦌) y = B.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge p u)
    {j : X ⟶ Y} (hj : leftAnodyneExtensions j) (g : Y ⟶ B) :
    IsWLocalizationEquivalence
      (allEdges (pullback (j ≫ g) p)) (allEdges (pullback g p))
      (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  have : SSet.InnerFibration (SSet.opFunctor.map p) :=
    innerFibration_opFunctor p
  have hcoCartOp : ∀ (e : B.op _⦋1⦌) (x : E.op _⦋0⦌),
      (SSet.opFunctor.map p).app (op ⦋0⦌) x = B.op.δ 1 e →
      ∃ u : E.op _⦋1⦌,
        (SSet.opFunctor.map p).app (op ⦋1⦌) u = e ∧ E.op.δ 1 u = x ∧
        IsCoCartesianEdge (SSet.opFunctor.map p) u := by
    intro e x hx
    let e' : B _⦋1⦌ := SSet.opObjEquiv e
    let y : E _⦋0⦌ := SSet.opObjEquiv x
    have hy : p.app (op ⦋0⦌) y = B.δ 0 e' := by
      have h1 := congrArg SSet.opObjEquiv hx
      have hδ : SSet.opObjEquiv (B.op.δ 1 e) = B.δ 0 e' := by
        change B.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op e' =
          B.map (SimplexCategory.δ (0 : Fin 2)).op e'
        have hd : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by
          ext t; have ht := Fin.eq_zero t; subst ht; rfl
        rw [hd]; rfl
      exact h1.trans hδ
    obtain ⟨uE, huE_p, huE_d0, huE_cart⟩ := hCart e' y hy
    let u : E.op _⦋1⦌ := SSet.opObjEquiv.symm uE
    refine ⟨u, ?_, ?_, ?_⟩
    · apply SSet.opObjEquiv.injective
      change p.app (op ⦋1⦌) uE = e'; exact huE_p
    · apply SSet.opObjEquiv.injective
      change E.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op uE = y
      have hd : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by
        ext t; have ht := Fin.eq_zero t; subst ht; rfl
      rw [hd]; exact huE_d0
    · -- `IsCartesianEdge p uE` dualizes to `IsCoCartesianEdge (SSet.opFunctor.map p) u`.
      -- `IsCoCartesianEdge (opFunctor.map p) u` is definitionally
      -- `IsCartesianEdge (opFunctor.map (opFunctor.map p)) (opObjEquiv.symm u)`.
      intro m f k hsq hlast
      let eOpE := SSet.opFunctorCompOpFunctorIso.app E
      let eOpB := SSet.opFunctorCompOpFunctorIso.app B
      have hnatOp : SSet.opFunctor.map (SSet.opFunctor.map p) ≫ eOpB.hom = eOpE.hom ≫ p :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality p
      have hsq' : (f ≫ eOpE.hom) ≫ p = (SSet.horn (m + 2) (Fin.last (m + 2))).ι ≫ (k ≫
        eOpB.hom) := by
        rw [Category.assoc, ← hnatOp, ← Category.assoc, hsq, Category.assoc]
      have hlast' : specialRightHornEdge (f ≫ eOpE.hom) = uE := by
        change eOpE.hom.app (op ⦋1⦌) (specialRightHornEdge f) = uE
        rw [hlast]; rfl
      obtain ⟨l', hl'_left, hl'_right⟩ := huE_cart m (f ≫ eOpE.hom) (k ≫ eOpB.hom) hsq' hlast'
      refine ⟨l' ≫ eOpE.inv, ?_, ?_⟩
      · rw [← Category.assoc, hl'_left, Category.assoc, eOpE.hom_inv_id]
        exact Category.comp_id f
      · apply (cancel_mono eOpB.hom).1
        rw [Category.assoc, hnatOp,
          ← Category.assoc, Category.assoc l', eOpE.inv_hom_id]
        change (l' ≫ 𝟙 E) ≫ p = k ≫ eOpB.hom
        rw [Category.comp_id]
        exact hl'_right
  have hjOp : UnderSliceFibrantReplacement.rightAnodyneExtensions (SSet.opFunctor.map j) := by
    change UnderSliceBasepointAnodyne.rightAnodyneExtensions (SSet.opFunctor.map j)
    rw [UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op]
    -- `SSet.opFunctor.map (SSet.opFunctor.map j)` is isomorphic to `j` in `Arrow SSet`.
    have hiso : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map j)) ≅ Arrow.mk j :=
      Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app X) (SSet.opFunctorCompOpFunctorIso.app Y)
        (SSet.opFunctorCompOpFunctorIso.hom.naturality j).symm
    exact (leftAnodyneExtensions.arrow_mk_iso_iff hiso).2 hj
  have hProp := coCartesianFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    (SSet.opFunctor.map p) hcoCartOp hjOp (SSet.opFunctor.map g)
  apply isWLocalizationEquivalence_allEdges_of_op
  have hpbX : IsPullback
      (SSet.opFunctor.map (pullback.fst (j ≫ g) p))
      (SSet.opFunctor.map (pullback.snd (j ≫ g) p))
      (SSet.opFunctor.map j ≫ SSet.opFunctor.map g)
      (SSet.opFunctor.map p) := by
    rw [← Functor.map_comp]
    exact (IsPullback.of_hasPullback (j ≫ g) p).map SSet.opFunctor.{u}
  have hpbY : IsPullback
      (SSet.opFunctor.map (pullback.fst g p))
      (SSet.opFunctor.map (pullback.snd g p))
      (SSet.opFunctor.map g)
      (SSet.opFunctor.map p) :=
    (IsPullback.of_hasPullback g p).map SSet.opFunctor.{u}
  let eX : (pullback (j ≫ g) p).op ≅
      pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) :=
    hpbX.isoPullback
  let eY : (pullback g p).op ≅
      pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p) :=
    hpbY.isoPullback
  have hcomm :
      SSet.opFunctor.map
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) =
      eX.hom ≫
        pullback.lift
          (pullback.fst (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) ≫
            SSet.opFunctor.map j)
          (pullback.snd (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p))
          (by rw [Category.assoc]; exact pullback.condition) ≫
        eY.inv := by
    apply (cancel_mono eY.hom).1
    simp only [Category.assoc, eY.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, eX, eY, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_fst_assoc]
      rw [← Functor.map_comp, pullback.lift_fst, Functor.map_comp]
    · simp only [Category.assoc, pullback.lift_snd, eX, eY, IsPullback.isoPullback_hom_snd,
        ]
      rw [← Functor.map_comp, pullback.lift_snd]
  rw [hcomm]
  intro Q
  have hcomp1 := relativeInternalHomPrecompQCatOfMarking_comp
    (WX := allEdges (pullback (j ≫ g) p).op)
    (WY := allEdges (pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p)))
    (WZ := allEdges (pullback g p).op)
    eX.hom (fun _ _ ↦ trivial)
    (pullback.lift
      (pullback.fst (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) ≫
        SSet.opFunctor.map j)
      (pullback.snd (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p))
      (by rw [Category.assoc]; exact pullback.condition) ≫ eY.inv)
    (fun _ _ ↦ trivial) Q
  have hcomp2 := relativeInternalHomPrecompQCatOfMarking_comp
    (WX := allEdges (pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p)))
    (WY := allEdges (pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p)))
    (WZ := allEdges (pullback g p).op)
    (pullback.lift
      (pullback.fst (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) ≫
        SSet.opFunctor.map j)
      (pullback.snd (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p))
      (by rw [Category.assoc]; exact pullback.condition))
    (fun _ _ ↦ trivial) eY.inv (fun _ _ ↦ trivial) Q
  rw [← hcomp1, ← hcomp2]
  exact (isWLocalizationEquivalence_allEdges_of_iso eY.symm Q).comp
    ((hProp Q).comp (isWLocalizationEquivalence_allEdges_of_iso eX Q))

end Section2

/-!
### Section 3: Unconditional Grand Finale Packaging

Discharges the remaining smoothness, properness, and over-`A` descent hypotheses for
Level-0 under-slice, Level-0 over-slice, and Level-1 arrow under-slice, and constructs the
unconditional `metrizableLCABoundedDerivedInfinityCategory`.
-/

section Section3

private lemma coCartesianFibration_overSliceBasepoint_allEdges_isWLocalizationEquivalence
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [SSet.InnerFibration p]
    (hcoCart : ∀ (e : A.obj _⦋1⦌) (x : E _⦋0⦌),
      p.app (op ⦋0⦌) x = A.obj.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u)
    (b : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (endpointVertex A.obj b) p))
      (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p))
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
        (pullback.snd (endpointVertex A.obj b) p)
        (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have hj : UnderSliceFibrantReplacement.rightAnodyneExtensions (overSliceBasepointHom A.obj b) :=
    overSliceBasepointHom_mem_rightAnodyneExtensions A.obj b
  have hProp := coCartesianFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    p hcoCart hj (overSliceEdgeSourceProjection A.obj b)
  have heq : overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b =
      endpointVertex A.obj b := overSliceBasepointHom_comp_proj A.obj b
  let eDom : pullback (endpointVertex A.obj b) p ≅
      pullback (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [heq]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← heq]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hcomm :
      pullback.lift
          (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b) p)
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]) =
      eDom.hom ≫
        pullback.lift
          (pullback.fst (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p ≫
            overSliceBasepointHom A.obj b)
          (pullback.snd (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p)
          (by rw [Category.assoc]; exact pullback.condition) := by
    apply pullback.hom_ext <;> simp [eDom]
  rw [hcomm]
  intro Q
  have hcomp := relativeInternalHomPrecompQCatOfMarking_comp
    (WX := allEdges (pullback (endpointVertex A.obj b) p))
    (WY := allEdges (pullback (overSliceBasepointHom A.obj b ≫
      overSliceEdgeSourceProjection A.obj b) p))
    (WZ := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p))
    eDom.hom (fun _ _ ↦ trivial)
    (pullback.lift
      (pullback.fst (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p ≫
        overSliceBasepointHom A.obj b)
      (pullback.snd (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p)
      (by rw [Category.assoc]; exact pullback.condition))
    (fun _ _ ↦ trivial) Q
  rw [← hcomp]
  exact (hProp Q).comp (isWLocalizationEquivalence_allEdges_of_iso eDom Q)

private lemma cartesianFibration_underSliceBasepoint_allEdges_isWLocalizationEquivalence
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [SSet.InnerFibration p]
    (hCart : ∀ (e : A.obj _⦋1⦌) (y : E _⦋0⦌),
      p.app (op ⦋0⦌) y = A.obj.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge p u)
    (b : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (endpointVertex A.obj b) p))
      (allEdges (pullback (edgeSourceFiberTarget A.obj b) p))
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
        (pullback.snd (endpointVertex A.obj b) p)
        (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have hj : leftAnodyneExtensions (edgeSourceFiberBasepointHom A.obj b) :=
    edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions A.obj b
  have hSmooth := cartesianFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    p hCart hj (edgeSourceFiberTarget A.obj b)
  have heq : edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b =
      endpointVertex A.obj b := edgeSourceFiberBasepointHom_comp_target A.obj b
  let eDom : pullback (endpointVertex A.obj b) p ≅
      pullback (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [heq]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← heq]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hcomm :
      pullback.lift
          (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b) p)
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]) =
      eDom.hom ≫
        pullback.lift
          (pullback.fst (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p ≫
            edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p)
          (by rw [Category.assoc]; exact pullback.condition) := by
    apply pullback.hom_ext <;> simp [eDom]
  rw [hcomm]
  intro Q
  have hcomp := relativeInternalHomPrecompQCatOfMarking_comp
    (WX := allEdges (pullback (endpointVertex A.obj b) p))
    (WY := allEdges (pullback (edgeSourceFiberBasepointHom A.obj b ≫
      edgeSourceFiberTarget A.obj b) p))
    (WZ := allEdges (pullback (edgeSourceFiberTarget A.obj b) p))
    eDom.hom (fun _ _ ↦ trivial)
    (pullback.lift
      (pullback.fst (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p ≫
        edgeSourceFiberBasepointHom A.obj b)
      (pullback.snd (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p)
      (by rw [Category.assoc]; exact pullback.condition))
    (fun _ _ ↦ trivial) Q
  rw [← hcomp]
  exact (hSmooth Q).comp (isWLocalizationEquivalence_allEdges_of_iso eDom Q)

private lemma pullback_cartesian_lifts {E B B' : SSet.{u}}
    (p : E ⟶ B) (g : B' ⟶ B)
    (hCart : ∀ (e : B _⦋1⦌) (y : E _⦋0⦌),
      p.app (op ⦋0⦌) y = B.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge p u) :
    ∀ (e : B' _⦋1⦌) (y : (pullback g p) _⦋0⦌),
      (pullback.fst g p).app (op ⦋0⦌) y = B'.δ 0 e →
      ∃ u : (pullback g p) _⦋1⦌,
        (pullback.fst g p).app (op ⦋1⦌) u = e ∧
        (pullback g p).δ 0 u = y ∧
        IsCartesianEdge (pullback.fst g p) u := by
  intro e y hy
  have hpy : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) y) = B.δ 0 (g.app (op ⦋1⦌) e) := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) y
    change (pullback.snd g p ≫ p).app (op ⦋0⦌) y = B.δ 0 (g.app (op ⦋1⦌) e)
    rw [← hcond]
    change g.app (op ⦋0⦌) ((pullback.fst g p).app (op ⦋0⦌) y) = _
    rw [hy]
    exact NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op e
  obtain ⟨uE, huE_p, huE_d0, huE_cart⟩ :=
    hCart (g.app (op ⦋1⦌) e) ((pullback.snd g p).app (op ⦋0⦌) y) hpy
  let uMap : (Δ[1] : SSet.{u}) ⟶ pullback g p :=
    pullback.lift (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm uE) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact huE_p.symm)
  let u : (pullback g p) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_fst : (pullback.fst g p).app (op ⦋1⦌) u = e := by
    change SSet.yonedaEquiv (uMap ≫ pullback.fst g p) = e
    dsimp only [uMap]; rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have hu_snd : (pullback.snd g p).app (op ⦋1⦌) u = uE := by
    change SSet.yonedaEquiv (uMap ≫ pullback.snd g p) = uE
    dsimp only [uMap]; rw [pullback.lift_snd, Equiv.apply_symm_apply]
  have hu_d0 : (pullback g p).δ 0 u = y := by
    have h : SSet.yonedaEquiv.symm ((pullback g p).δ 0 u) = SSet.yonedaEquiv.symm y := by
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (pullback.fst g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (0 : Fin
          2)).op u) = _
        rw [NatTrans.naturality_apply (pullback.fst g p) (SimplexCategory.δ (0 : Fin 2)).op u,
          hu_fst]
        exact hy.symm
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (0 : Fin
          2)).op u) = _
        rw [NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (0 : Fin 2)).op u,
          hu_snd]
        exact huE_d0
    exact SSet.yonedaEquiv.symm.injective h
  refine ⟨u, hu_fst, hu_d0, ?_⟩
  intro n f h hsq hlast
  have hsq' : (f ≫ pullback.snd g p) ≫ p =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ (h ≫ g) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsq, Category.assoc]
  have hlast' : specialRightHornEdge (f ≫ pullback.snd g p) = uE := by
    change (pullback.snd g p).app (op ⦋1⦌) (specialRightHornEdge f) = uE
    rw [hlast]; exact hu_snd
  obtain ⟨l, hl_left, hl_right⟩ := huE_cart n (f ≫ pullback.snd g p) (h ≫ g) hsq' hlast'
  refine ⟨pullback.lift h l hl_right.symm, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]; exact hsq.symm
  · rw [Category.assoc, pullback.lift_snd]; exact hl_left

private lemma saturatedEdgeMarking_eq_lrrpe_fin {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell =
      LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell := by
  cases h1 : UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell with
  | mk m1 i1 =>
  cases h2 : LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell with
  | mk m2 i2 =>
  congr
  funext e
  have hm1 : m1 e ↔ EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e)) := by
    change (EdgeMarking.mk m1 i1).marked e ↔ _
    rw [← h1]
    rfl
  have hm2 : m2 e ↔ EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom) := by
    change (EdgeMarking.mk m2 i2).marked e ↔ _
    rw [← h2]
    rfl
  exact propext (by
    rw [hm1, hm2]
    exact ⟨fun h ↦ edgeIsEquivalence_of_edge_eq_fin (e₁ := (SSet.Edge.mk' e).map ell.hom)
        (e₂ := SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e)) rfl h,
      fun h ↦ edgeIsEquivalence_of_edge_eq_fin (e₁ := SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e))
        (e₂ := (SSet.Edge.mk' e).map ell.hom) rfl h⟩)

private lemma transport_underSlice_hcoCart_fin {A : SSet.QCat.{u}} {W₁ W₂ : EdgeMarking A.obj}
    (hW : W₁ = W₂)
    (h : ∀ (x : A.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval A W₁ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (underSliceLeftRoof A W₁ x).δ 1 u = v ∧
          IsCoCartesianEdge p u) :
    ∀ (x : A.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval A W₂ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (underSliceLeftRoof A W₂ x).δ 1 u = v ∧
          IsCoCartesianEdge p u := by
  subst hW; exact h

private lemma transport_overSlice_hCart_fin {A : SSet.QCat.{u}} {W₁ W₂ : EdgeMarking A.obj}
    (hW : W₁ = W₂)
    (h : ∀ (x : A.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval A W₁ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (overSliceRightRoof A W₁ x).δ 0 u = v ∧
          IsCartesianEdge p u) :
    ∀ (x : A.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval A W₂ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (overSliceRightRoof A W₂ x).δ 0 u = v ∧
          IsCartesianEdge p u := by
  subst hW; exact h

private theorem directDG_hcoCart_under0_lrrpe
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    let p := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
    ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 1 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x).δ 1 u = v ∧
        IsCoCartesianEdge p u :=
  transport_underSlice_hcoCart_fin
    (saturatedEdgeMarking_eq_lrrpe_fin directDGCoherentNerveToLocalizedQCatMap)
    (directDG_hcoCart_under0_of_strict directDGStrictCornerInputRelaxed) x

private theorem directDG_hCart_over0_lrrpe
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    let p := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
    ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 0 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (overSliceRightRoof directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x).δ 0 u = v ∧
        IsCartesianEdge p u :=
  transport_overSlice_hCart_fin
    (saturatedEdgeMarking_eq_lrrpe_fin directDGCoherentNerveToLocalizedQCatMap)
    (directDG_hCart_over0_of_strict directDGStrictCornerInputRelaxed) x

private theorem directDG_hcoCart_under1_lrrpe
    (x : directDGArrowQCat.obj _⦋0⦌) :
    let p := underSliceLeftRoofRightEval directDGArrowQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x
    ∀ (e : directDGArrowQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGArrowQCat.obj.δ 1 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof directDGArrowQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x).δ 1 u = v ∧
        IsCoCartesianEdge p u :=
  transport_underSlice_hcoCart_fin
    (saturatedEdgeMarking_eq_lrrpe_fin directDGArrowPostcomp)
    (directDG_hcoCart_under1_of_strict directDGStrictCornerInputRelaxed) x

private lemma directDG_hSmooth_under0
    (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
        (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)))
      (allEdges (pullback (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj b)
        (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)))
      (pullback.lift
        (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap) x) ≫
          overSliceBasepointHom directDGHomotopyCoherentNerveQCat.obj b)
        (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap) x))
        (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have : SSet.InnerFibration
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x) :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated
      directDGCoherentNerveToLocalizedQCatMap x).innerFibration
  exact coCartesianFibration_overSliceBasepoint_allEdges_isWLocalizationEquivalence
    (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
    (directDG_hcoCart_under0_lrrpe x) b

private lemma directDG_hdA_under0
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory
        (underSliceLeftRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x) :=
      quasicategory_of_leftFibration
        (underSliceLeftRoofOverAReplacementProj directDGCoherentNerveToLocalizedQCatMap x)
    have : LeftFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback directDGCoherentNerveToLocalizedQCatMap.hom
          (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
      quasicategory_of_leftFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (underSliceLeftRoofOverAToOverLPullback directDGCoherentNerveToLocalizedQCatMap x) :
        (⟨underSliceLeftRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x,
            inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
              (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x),
            inferInstance⟩) := by
  refine underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth
    directDGEquivalenceForcingMappingLocalizationProperty_direct x
    (directDG_hSmooth_under0 x) (fun w _ ↦ ?_)
  have : SSet.InnerFibration
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x) :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated
      directDGCoherentNerveToLocalizedQCatMap x).innerFibration
  have : SSet.InnerFibration
      (pullback.fst (SSet.yonedaEquiv.symm w)
        (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence
    (pullback.fst (SSet.yonedaEquiv.symm w)
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x))
    (pullback_coCartesian_lifts _ _ (directDG_hcoCart_under0_lrrpe x))

private lemma directDG_hProper_over0
    (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
        (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)))
      (allEdges (pullback (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj b)
        (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)))
      (pullback.lift
        (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap) x) ≫
          edgeSourceFiberBasepointHom directDGHomotopyCoherentNerveQCat.obj b)
        (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap) x))
        (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have : SSet.InnerFibration
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x) :=
    (overSliceRightRoofLeftEval_qcatIsofibration_saturated
      directDGCoherentNerveToLocalizedQCatMap x).innerFibration
  exact cartesianFibration_underSliceBasepoint_allEdges_isWLocalizationEquivalence
    (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
    (directDG_hCart_over0_lrrpe x) b

private lemma directDG_hdA_over0
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory
        (overSliceRightRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x) :=
      quasicategory_of_rightFibration
        (overSliceRightRoofOverAReplacementProj directDGCoherentNerveToLocalizedQCatMap x)
    have : RightFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback directDGCoherentNerveToLocalizedQCatMap.hom
          (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
      quasicategory_of_rightFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (overSliceRightRoofOverAToOverLPullback directDGCoherentNerveToLocalizedQCatMap x) :
        (⟨overSliceRightRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x,
            inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
              (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x),
            inferInstance⟩) := by
  refine overSliceRightRoofOverAToOverLPullback_isBicategoricalEquivalence_of_proper
    directDGEquivalenceForcingMappingLocalizationProperty_direct x
    (directDG_hProper_over0 x) (fun w _ ↦ ?_)
  have : SSet.InnerFibration
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x) :=
    (overSliceRightRoofLeftEval_qcatIsofibration_saturated
      directDGCoherentNerveToLocalizedQCatMap x).innerFibration
  have : SSet.InnerFibration
      (pullback.fst (SSet.yonedaEquiv.symm w)
        (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
            x)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact cartesianFibration_over_deltaOne_fiberZero_isWLocalizationEquivalence
    (pullback.fst (SSet.yonedaEquiv.symm w)
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          x))
    (pullback_cartesian_lifts _ _ (directDG_hCart_over0_lrrpe x))

private lemma directDG_hArrowLoc :
    MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp := by
  have hVertSource :=
    DirectArrowLocalizationClosure.directDG_verticalSourceLocalization_of_roof_leaves
      directDG_hcoCart_under0_lrrpe
      (fun x b ↦ underSliceLeftRoof_hfib_of_smooth_and_overADescent
        directDGCoherentNerveToLocalizedQCatMap x b
        (directDG_hSmooth_under0 x b) (directDG_hdA_under0 x))
  exact DirectStabilityBridge.directDG_mappingLocalization_arrow_of_sourceVerticalLocalization
    hVertSource

private lemma directDG_hSmooth_under1
    (x b : directDGArrowQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (endpointVertex directDGArrowQCat.obj b)
        (underSliceLeftRoofRightEval directDGArrowQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)))
      (allEdges (pullback (overSliceEdgeSourceProjection directDGArrowQCat.obj b)
        (underSliceLeftRoofRightEval directDGArrowQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)))
      (pullback.lift
        (pullback.fst (endpointVertex directDGArrowQCat.obj b)
          (underSliceLeftRoofRightEval directDGArrowQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x) ≫
          overSliceBasepointHom directDGArrowQCat.obj b)
        (pullback.snd (endpointVertex directDGArrowQCat.obj b)
          (underSliceLeftRoofRightEval directDGArrowQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x))
        (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have : SSet.InnerFibration
      (underSliceLeftRoofRightEval directDGArrowQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x) :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated
      directDGArrowPostcomp x).innerFibration
  exact coCartesianFibration_overSliceBasepoint_allEdges_isWLocalizationEquivalence
    (underSliceLeftRoofRightEval directDGArrowQCat
      (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)
    (directDG_hcoCart_under1_lrrpe x) b

private lemma directDG_hdA_under1
    (x : directDGArrowQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory
        (underSliceLeftRoofOverAReplacement directDGArrowPostcomp x) :=
      quasicategory_of_leftFibration
        (underSliceLeftRoofOverAReplacementProj directDGArrowPostcomp x)
    have : LeftFibration
        (pullback.fst directDGArrowPostcomp.hom
          (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback directDGArrowPostcomp.hom
          (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x)) :=
      quasicategory_of_leftFibration
        (pullback.fst directDGArrowPostcomp.hom
          (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (underSliceLeftRoofOverAToOverLPullback directDGArrowPostcomp x) :
        (⟨underSliceLeftRoofOverAReplacement directDGArrowPostcomp x,
            inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨pullback directDGArrowPostcomp.hom
              (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x),
            inferInstance⟩) := by
  refine underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth
    directDG_hArrowLoc x (directDG_hSmooth_under1 x) (fun w _ ↦ ?_)
  have : SSet.InnerFibration
      (underSliceLeftRoofRightEval directDGArrowQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x) :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated
      directDGArrowPostcomp x).innerFibration
  have : SSet.InnerFibration
      (pullback.fst (SSet.yonedaEquiv.symm w)
        (underSliceLeftRoofRightEval directDGArrowQCat
          (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence
    (pullback.fst (SSet.yonedaEquiv.symm w)
      (underSliceLeftRoofRightEval directDGArrowQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x))
    (pullback_coCartesian_lifts _ _ (directDG_hcoCart_under1_lrrpe x))

/-- **Unconditional Bounded Derived Infinity-Category of `MetrizableLCA`**:
bundles the Quillen exact structure on `MetrizableLCA`, its idempotent completeness,
Yoneda `Ext^n` groups (`yonedaExtGroup`, `yonedaExtZeroIso`, `yonedaExtBaerSumEqAdd`),
the bounded derived quasicategory `D^b(MetrizableLCA, E)` realized as the Dwyer-Kan /
quasicategory localization of the homotopy-coherent nerve of bounded complexes at
quasi-isomorphisms, its stable infinity-category structure (pointedness, finite
infinity-limits/colimits, and equivalence of pullback and pushout squares), the equivalence
`OrdinaryCategory ≌ Ho(D^b(MetrizableLCA, E))`, and the triangulated bounded derived
category package on `HomotopyVerdierCategory` — with zero unproved hypotheses. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_strict_and_overADescent
    directDGStrictCornerInputRelaxed
    directDG_hSmooth_under0
    directDG_hdA_under0
    directDG_hProper_over0
    directDG_hdA_over0
    directDG_hSmooth_under1
    directDG_hdA_under1

/-- Unconditional `StableSquareCalculus` on the fixed ordinary localization carrier
`metrizableEquivalenceForcingQCat`, transferred from `directDGEquivalenceForcingQCat` along
the inverse of the proved base-change bicategorical equivalence. -/
noncomputable def metrizableEquivalenceForcingQCat_stableSquareCalculus :
    StableSquareCalculus metrizableEquivalenceForcingQCat :=
  metrizableLCABoundedDerivedInfinityCategory.stableSquareCalculus.ofBicategoricalEquivalence
    (reverseBicategoricalEquivalence
      metrizableLCABoundedDerivedInfinityCategory.baseChangeIsEquivalence.choose)

/-- Unconditional `StableInfinityStructure` on the fixed ordinary localization carrier
`metrizableEquivalenceForcingQCat`, derived from
`metrizableEquivalenceForcingQCat_stableSquareCalculus`. -/
noncomputable def metrizableEquivalenceForcingQCat_stableInfinityStructure :
    StableInfinityStructure metrizableEquivalenceForcingQCat :=
  metrizableEquivalenceForcingQCat_stableSquareCalculus.toStableInfinityStructure

/-- Unconditional composite bounded-Verdier localization input for `MetrizableLCA.{0}`,
combining homotopy-equivalence invariance (`exactAcyclicWithCycles_of_homotopyEquiv`) with
localization composition (`of_comp`). -/
noncomputable def metrizableBoundedVerdierLocalizationInput :
    BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput MetrizableLCA.{0} :=
  BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput.ofHomotopy
    MetrizableLCA.{0}
    ⟨fun e hK ↦ exactAcyclicWithCycles_of_homotopyEquiv e hK⟩
    (BoundedHomotopyExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput.of_comp
      MetrizableLCA.{0})

/-- Unconditional equivalence between `OrdinaryCategory`
(`DboundedWithCycles MetrizableLCA.{0}`) and the triangulated bounded homotopy Verdier
quotient `HomotopyVerdierCategory`. -/
noncomputable def ordinaryCategoryEquivHomotopyVerdierCategory :
    BoundedDerivedWithCycles.Metrizable.OrdinaryCategory ≌
      BoundedDerivedWithCycles.Metrizable.HomotopyVerdierCategory := by
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
    MetrizableLCA.{0}
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence
      MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput
  exact (DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput
    MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput).asEquivalence

/-- Unconditional equivalence between the homotopy category `Ho(D^b(MetrizableLCA, E))` of the
bounded derived quasicategory and the triangulated bounded homotopy Verdier quotient
`HomotopyVerdierCategory`. -/
noncomputable def hoDerivedQCatEquivHomotopyVerdierCategory :
    SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj ≌
      BoundedDerivedWithCycles.Metrizable.HomotopyVerdierCategory :=
  metrizableLCABoundedDerivedInfinityCategory.homotopyDerivedEquivalence.symm.trans
    ordinaryCategoryEquivHomotopyVerdierCategory

/-- Unconditional `IsTriangulated` structure on `OrdinaryCategory`, transported along
`ordinaryCategoryEquivHomotopyVerdierCategory` from `HomotopyVerdierCategory`. -/
theorem ordinaryCategory_isTriangulated :
    letI : Preadditive BoundedDerivedWithCycles.Metrizable.OrdinaryCategory :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput
        MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput
    letI : HasZeroObject BoundedDerivedWithCycles.Metrizable.OrdinaryCategory :=
      DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput
        MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput
    letI : ∀ n : ℤ,
        (shiftFunctor BoundedDerivedWithCycles.Metrizable.OrdinaryCategory n).Additive :=
      DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput
        MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput
    letI : Pretriangulated BoundedDerivedWithCycles.Metrizable.OrdinaryCategory :=
      DboundedWithCycles.pretriangulatedOfBoundedVerdierLocalizationInput
        MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput
    IsTriangulated BoundedDerivedWithCycles.Metrizable.OrdinaryCategory :=
  DboundedWithCycles.isTriangulatedOfBoundedVerdierLocalizationInput
    MetrizableLCA.{0} metrizableBoundedVerdierLocalizationInput

end Section3

end Infinity
end LeanLCAExactChallenge
