/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointFiberLeftMappingComparison
import LeanLCAExactChallenge.Infinity.EndpointMappingSpaceKanAssembly
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! # Higher-dimensional relative homotopy lifting and endpoint fiber recognition

This file proves `RelativeHomotopyLiftAt F (n + 2)` (and hence `RelativeHomotopyLiftAt F (n + 3)`)
for every `n : ℕ` under `EndpointFiberLocalEquivalenceInput F hX hY`, closing
`EndpointFiberMappingCylinderPosBoundaryLiftContract` and `EndpointFiberRecognitionContract`
unconditionally.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Left-anodyne extensions and pushout-products -/

/-- Left-anodyne extensions: morphisms having the left lifting property against all left
fibrations. -/
abbrev leftAnodyneExtensions : MorphismProperty SSet.{u} :=
  leftFibrations.{u}.llp

lemma leftHornInclusions_le_leftAnodyneExtensions :
    leftHornInclusions.{u} ≤ leftAnodyneExtensions.{u} :=
  le_llp_rlp leftHornInclusions.{u}

lemma horn_ι_mem_leftAnodyneExtensions {n : ℕ} {i : Fin (n + 1)} (hn : i < Fin.last n) :
    leftAnodyneExtensions (SSet.horn.{u} n i).ι :=
  leftHornInclusions_le_leftAnodyneExtensions _ (horn_ι_mem_leftHornInclusions hn)

lemma leftAnodyneExtensions_hasLiftingProperty
    {A B E S : SSet.{u}} {i : A ⟶ B} {p : E ⟶ S}
    (hi : leftAnodyneExtensions i) [LeftFibration p] :
    HasLiftingProperty i p :=
  hi p LeftFibration.mem

lemma leftAnodyneExtensions_unionProd_ι {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    leftAnodyneExtensions
      (SSet.Subcomplex.unionProd.{u} Λ[m + 1, k.castSucc] ∂Δ[n]).ι := by
  let h := SSet.prodStdSimplex.pairingCore.{u} k n
  let P := h.pairing
  refine transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ ?_⟩
  refine (?_ : (_ : MorphismProperty _) ≤ _) _
    (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
  simp only [pushouts_le_iff, coproducts_le_iff]
  rintro _ _ _ ⟨c⟩
  have hne : c.index ≠ Fin.last (c.dim + 1) := by
    rcases c with ⟨x, hrank⟩
    obtain ⟨s, rfl⟩ := h.equivII.surjective x
    change (P.isUniquelyCodimOneFace (h.equivII s)).index rfl ≠ Fin.last _
    have hval : ((P.isUniquelyCodimOneFace (h.equivII s)).index rfl).val = (h.index s).val := by
      convert h.isUniquelyCodimOneFace_index_coe s (d := (h.equivII s).val.dim) rfl
      · rfl
      · exact congrArg Subtype.val (h.pairing_p_equivII s)
    intro heq
    have hlast : (h.index s).val = h.dim s + 1 := by
      rw [← hval, heq]
      rfl
    have hlt : (h.index s).val < h.dim s + 1 := s.index.isLt
    omega
  exact horn_ι_mem_leftAnodyneExtensions (Fin.lt_last_iff_ne_last.mpr hne)

lemma leftFibration_pullbackObjObjπ
    {X₁ X₂ E B : SSet.{u}} {i : X₁ ⟶ X₂} {p : E ⟶ B}
    [Mono i] [LeftFibration p]
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    LeftFibration sq₁₃.π := by
  refine ⟨fun _ _ _ h ↦ ?_⟩
  cases h with
  | intro k hn =>
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hn)
      let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
        Λ[_, k.castSucc].ι
      rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
      suffices leftAnodyneExtensions sq₁₂.ι from this _ LeftFibration.mem
      intro E' B' p' hp'
      rw [HasLiftingProperty.iff_of_arrow_iso_left
        (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
          Arrow.isoMk (Iso.refl _) (β_ _ _))]
      let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
        Λ[_, k.castSucc].ι p'
      rw [MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
      suffices (monomorphisms SSet.{u}).rlp sq₁₃'.π from this _ (monomorphisms.infer_property _)
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
        (SSet.Subcomplex.unionProd.pushoutObjObj.{u} _ _),
        SSet.Subcomplex.unionProd.pushoutObjObj_ι]
      exact leftAnodyneExtensions_unionProd_ι k n _ hp'

lemma leftAnodyneExtensions_pushoutObjObjι
    {X₁ X₂ Y₁ Y₂ : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂}
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i j)
    [Mono i] (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions sq₁₂.ι := by
  intro E B p hp
  have : LeftFibration p := ⟨hp⟩
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (leftFibration_pullbackObjObjπ sq₁₃).mem

lemma leftAnodyneExtensions_pushoutObjObjι'
    {X₁ X₂ Y₁ Y₂ : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂}
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i j)
    [Mono j] (hi : leftAnodyneExtensions i) :
    leftAnodyneExtensions sq₁₂.ι := by
  refine (leftAnodyneExtensions.arrow_mk_iso_iff ?_).1
    (leftAnodyneExtensions_pushoutObjObjι sq₁₂.flipTensor hi)
  exact Arrow.isoMk (Iso.refl _) (β_ _ _)

lemma deltaOne_mem_leftAnodyneExtensions :
    leftAnodyneExtensions (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have h1 : leftAnodyneExtensions (SSet.horn.{u} 1 (0 : Fin 2)).ι :=
    horn_ι_mem_leftAnodyneExtensions (by decide)
  have hiso : Arrow.mk (SSet.horn.{u} 1 (0 : Fin 2)).ι ≅
      Arrow.mk (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    refine Arrow.isoMk ?_ (Iso.refl _) ?_
    · refine
        { hom :=
            { app := fun U ↦ TypeCat.ofHom fun _ ↦
                SSet.stdSimplex.const 0 0 U
              naturality := fun _ _ _ ↦ by
                apply ConcreteCategory.hom_ext; intro _
                apply SSet.stdSimplex.ext; intro i
                exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm }
          inv := SSet.horn.ι (0 : Fin 2) (1 : Fin 2) (by decide)
          hom_inv_id := by
            apply (cancel_mono (SSet.horn.{u} 1 (0 : Fin 2)).ι).1
            rw [Category.assoc, SSet.horn.ι_ι, Category.id_comp]
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
            apply SSet.stdSimplex.ext; intro i
            have hne : SSet.stdSimplex.asOrderHom z.val i ≠ 1 := by
              intro h1
              have hz := z.property
              apply hz
              ext a
              simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ,
                iff_true]
              fin_cases a
              · exact Or.inr rfl
              · exact Or.inl ⟨i, h1⟩
            have h0 : SSet.stdSimplex.asOrderHom z.val i = 0 := by
              generalize SSet.stdSimplex.asOrderHom z.val i = a at hne ⊢
              fin_cases a
              · rfl
              · exact absurd rfl hne
            exact h0.symm
          inv_hom_id := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
            apply SSet.stdSimplex.ext; intro i
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm }
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.ext; intro i
      have hne : SSet.stdSimplex.asOrderHom z.val i ≠ 1 := by
        intro h1
        have hz := z.property
        apply hz
        ext a
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        fin_cases a
        · exact Or.inr rfl
        · exact Or.inl ⟨i, h1⟩
      have h0 : SSet.stdSimplex.asOrderHom z.val i = 0 := by
        generalize SSet.stdSimplex.asOrderHom z.val i = a at hne ⊢
        fin_cases a
        · rfl
        · exact absurd rfl hne
      change (0 : Fin 2) = SSet.stdSimplex.asOrderHom z.val i
      exact h0.symm
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hiso).1 h1

/-! ## Section 2: Target evaluation on the edge source fiber is a left fibration -/

/-- The fiber `{x} ×_Q Q^{Δ[1]}` of source evaluation `ev₀ : Q^{Δ[1]} ⟶ Q` over `x`. -/
abbrev edgeSourceFiber (Q : SSet.{u}) (x : Q _⦋0⦌) : SSet.{u} :=
  pullback (endpointVertex Q x) (internalHomEdgeEval₀ Q)

/-- The inclusion `edgeSourceFiber Q x ⟶ Q^{Δ[1]}`. -/
def edgeSourceFiberToHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeSourceFiber Q x ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q)

/-- The target evaluation `ev₁ : edgeSourceFiber Q x ⟶ Q`. -/
def edgeSourceFiberTarget (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeSourceFiber Q x ⟶ Q :=
  edgeSourceFiberToHom Q x ≫ internalHomEdgeEval₁ Q

/-- The unique morphism `X ⟶ Δ[0]`. -/
def toDeltaZero (X : SSet.{u}) : X ⟶ (Δ[0] : SSet.{u}) :=
  SSet.const (SSet.stdSimplex.const 0 0 (op ⦋0⦌))

/-- `Δ[0] ⟹ Q ≅ Q` via evaluation at the unique vertex of `Δ[0]`. -/
def ihomDeltaZeroIso (Q : SSet.{u}) :
    ((ihom (Δ[0] : SSet.{u})).obj Q) ≅ Q where
  hom :=
    CartesianMonoidalCategory.lift
      (toDeltaZero ((ihom (Δ[0] : SSet.{u})).obj Q))
      (𝟙 ((ihom (Δ[0] : SSet.{u})).obj Q)) ≫
      (ihom.ev (Δ[0] : SSet.{u})).app Q
  inv := MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Q)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (SSet.stdSimplex.const 0 0 U, z.2) =
      ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (z.1, z.2)
    have hpt : SSet.stdSimplex.const 0 0 U = z.1 := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hpt]
  inv_hom_id := by
    have h1 : (CartesianMonoidalCategory.lift (toDeltaZero Q) (𝟙 Q)) ≫
        MonoidalClosed.uncurry
          (MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Q)) = 𝟙 Q := by
      rw [MonoidalClosed.uncurry_curry]
      exact CartesianMonoidalCategory.lift_snd (toDeltaZero Q) (𝟙 Q)
    have h2 : MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Q) ≫
        CartesianMonoidalCategory.lift (toDeltaZero ((ihom (Δ[0] : SSet.{u})).obj Q))
          (𝟙 ((ihom (Δ[0] : SSet.{u})).obj Q)) =
        CartesianMonoidalCategory.lift (toDeltaZero Q) (𝟙 Q) ≫
          ((Δ[0] : SSet.{u}) ◁
            MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Q)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.comp_id, Category.id_comp]
    rw [← Category.assoc, h2, Category.assoc]
    exact h1

lemma boundaryOne_const_asOrderHom {U : SimplexCategoryᵒᵖ}
    (z : (∂Δ[1] : SSet.{u}).obj U) (l : Fin (U.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom z.val l = SSet.stdSimplex.asOrderHom z.val 0 := by
  have hex : ∃ j : Fin 2, j ∉ Set.range (SSet.stdSimplex.asOrderHom z.val) := by
    by_contra hall
    push Not at hall
    exact z.property fun j ↦ hall j
  rcases hex with ⟨j, hj⟩
  have hall : ∀ k, SSet.stdSimplex.asOrderHom z.val k ≠ j := fun k hk ↦ hj ⟨k, hk⟩
  have h0 := hall 0
  have hl := hall l
  generalize SSet.stdSimplex.asOrderHom z.val l = a at hl ⊢
  generalize SSet.stdSimplex.asOrderHom z.val 0 = b at h0 ⊢
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

/-- `endpointEvaluation Q : Q^{Δ[1]} ⟶ Q^{Δ[0]} × Q^{Δ[0]}` is an inner fibration for every
quasicategory `Q`. -/
instance endpointEvaluation_innerFibration (Q : SSet.{u}) [SSet.Quasicategory Q] :
    SSet.InnerFibration (endpointEvaluation Q) := by
  let isoB : ((ihom (∂Δ[1] : SSet.{u})).obj Q) ≅
      ((ihom (Δ[0] : SSet.{u})).obj Q ⊗ (ihom (Δ[0] : SSet.{u})).obj Q) :=
    { hom := CartesianMonoidalCategory.lift
        ((MonoidalClosed.pre (SSet.boundary.ι (1 : Fin 2))).app Q)
        ((MonoidalClosed.pre (SSet.boundary.ι (0 : Fin 2))).app Q)
      inv := MonoidalClosed.curry
        { app := fun U ↦ TypeCat.ofHom fun z ↦
            if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then
              ((ihomDeltaZeroIso Q).hom).app U z.2.1
            else
              ((ihomDeltaZeroIso Q).hom).app U z.2.2
          naturality := fun U V f ↦ by
            apply ConcreteCategory.hom_ext; intro z
            have hconst : SSet.stdSimplex.asOrderHom
                (((∂Δ[1] : SSet.{u}).map f z.1).val) 0 =
                SSet.stdSimplex.asOrderHom z.1.val 0 := by
              exact boundaryOne_const_asOrderHom z.1 (f.unop.toOrderHom 0)
            change (if SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map f z.1).val) 0 = 0 then
                ((ihomDeltaZeroIso Q).hom).app V (((ihom (Δ[0] : SSet.{u})).obj Q).map f z.2.1)
              else
                ((ihomDeltaZeroIso Q).hom).app V (((ihom (Δ[0] : SSet.{u})).obj Q).map f z.2.2)) =
              Q.map f (if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then
                ((ihomDeltaZeroIso Q).hom).app U z.2.1
              else
                ((ihomDeltaZeroIso Q).hom).app U z.2.2)
            rw [hconst]
            split_ifs
            · exact (NatTrans.naturality_apply (ihomDeltaZeroIso Q).hom f z.2.1)
            · exact (NatTrans.naturality_apply (ihomDeltaZeroIso Q).hom f z.2.2) }
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_id_eq_ev]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have hleft : ∀ (i : Fin 2),
            ((ihomDeltaZeroIso Q).hom).app U
              (((MonoidalClosed.pre (SSet.boundary.ι i)).app Q).app U z.2) =
            ((ihom.ev (∂Δ[1] : SSet.{u})).app Q).app U
              ((SSet.boundary.ι i).app U (SSet.stdSimplex.const 0 0 U), z.2) := by
          intro i
          have hnat : MonoidalClosed.uncurry
              (𝟙 ((ihom (∂Δ[1] : SSet.{u})).obj Q) ≫ (MonoidalClosed.pre (SSet.boundary.ι i)).app Q) =
              (SSet.boundary.ι i ▷ ((ihom (∂Δ[1] : SSet.{u})).obj Q)) ≫
              (ihom.ev (∂Δ[1] : SSet.{u})).app Q := by
            rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
          rw [Category.id_comp] at hnat
          exact congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, z.2)) hnat
        have hconst := boundaryOne_const_asOrderHom z.1
        change (if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then
            ((ihomDeltaZeroIso Q).hom).app U
              (((MonoidalClosed.pre (SSet.boundary.ι (1 : Fin 2))).app Q).app U z.2)
          else
            ((ihomDeltaZeroIso Q).hom).app U
              (((MonoidalClosed.pre (SSet.boundary.ι (0 : Fin 2))).app Q).app U z.2)) =
          ((ihom.ev (∂Δ[1] : SSet.{u})).app Q).app U (z.1, z.2)
        split_ifs with h0
        · rw [hleft 1]; congr 1; apply Prod.ext
          · apply Subtype.ext; apply SSet.stdSimplex.ext; intro l
            change (0 : Fin 2) = SSet.stdSimplex.asOrderHom z.1.val l
            rw [hconst l, h0]
          · rfl
        · rw [hleft 0]; congr 1; apply Prod.ext
          · apply Subtype.ext; apply SSet.stdSimplex.ext; intro l
            change (1 : Fin 2) = SSet.stdSimplex.asOrderHom z.1.val l
            rw [hconst l]
            have h1 : SSet.stdSimplex.asOrderHom z.1.val 0 = 1 := by
              generalize SSet.stdSimplex.asOrderHom z.1.val 0 = b at h0 ⊢
              fin_cases b <;> simp_all
            exact h1.symm
          · rfl
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h0 : SSet.stdSimplex.asOrderHom
              ((SSet.boundary.ι (1 : Fin 2)).app U z.1).val 0 = 0 := by
            change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom 0) = 0
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = j; fin_cases j; rfl
          have hpt : SSet.stdSimplex.const 0 0 U = z.1 := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          change (if SSet.stdSimplex.asOrderHom ((SSet.boundary.ι (1 : Fin 2)).app U z.1).val 0 = 0
              then ((ihomDeltaZeroIso Q).hom).app U z.2.1
              else ((ihomDeltaZeroIso Q).hom).app U z.2.2) =
            ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (z.1, z.2.1)
          simp only [h0, ↓reduceIte]
          change ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (SSet.stdSimplex.const 0 0 U, z.2.1) = _
          rw [hpt]
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h0 : SSet.stdSimplex.asOrderHom
              ((SSet.boundary.ι (0 : Fin 2)).app U z.1).val 0 ≠ 0 := by
            change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom 0) ≠ 0
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = j; fin_cases j; decide
          have hpt : SSet.stdSimplex.const 0 0 U = z.1 := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          change (if SSet.stdSimplex.asOrderHom ((SSet.boundary.ι (0 : Fin 2)).app U z.1).val 0 = 0
              then ((ihomDeltaZeroIso Q).hom).app U z.2.1
              else ((ihomDeltaZeroIso Q).hom).app U z.2.2) =
            ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (z.1, z.2.2)
          simp only [h0, ↓reduceIte]
          change ((ihom.ev (Δ[0] : SSet.{u})).app Q).app U (SSet.stdSimplex.const 0 0 U, z.2.2) = _
          rw [hpt] }
  have hfac : (MonoidalClosed.pre (SSet.boundary.{u} 1).ι).app Q ≫ isoB.hom =
      endpointEvaluation Q := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [isoB, endpointEvaluation, Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre (SSet.boundary.{u} 1).ι).app Q),
        MonoidalClosed.uncurry_pre_app,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, SSet.boundary.ι_ι,
        ← MonoidalClosed.uncurry_pre_app, Category.id_comp]
    · simp only [isoB, endpointEvaluation, Category.assoc, CartesianMonoidalCategory.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre (SSet.boundary.{u} 1).ι).app Q),
        MonoidalClosed.uncurry_pre_app,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, SSet.boundary.ι_ι,
        ← MonoidalClosed.uncurry_pre_app, Category.id_comp]
  rw [← hfac]
  have : SSet.InnerFibration ((MonoidalClosed.pre (SSet.boundary.{u} 1).ι).app Q) := inferInstance
  have : IsIso isoB.hom := Iso.isIso_hom isoB
  have : SSet.InnerFibration isoB.hom :=
    ⟨SSet.innerFibrations.of_isIso isoB.hom⟩
  exact ⟨SSet.innerFibrations.comp_mem _ _ SSet.InnerFibration.mem SSet.InnerFibration.mem⟩

/-- `edgeSourceFiberTarget Q x : edgeSourceFiber Q x ⟶ Q` is an inner fibration. -/
instance edgeSourceFiberTarget_innerFibration (Q : SSet.{u}) [SSet.Quasicategory Q]
    (x : Q _⦋0⦌) :
    SSet.InnerFibration (edgeSourceFiberTarget Q x) := by
  let iso0 : ((ihom (Δ[0] : SSet.{u})).obj Q) ≅ Q := ihomDeltaZeroIso Q
  let evalPair : ((ihom (Δ[1] : SSet.{u})).obj Q) ⟶ Q ⊗ Q :=
    CartesianMonoidalCategory.lift (internalHomEdgeEval₀ Q) (internalHomEdgeEval₁ Q)
  have hevalPair_fac : endpointEvaluation Q ≫ (iso0.hom ⊗ₘ iso0.hom) = evalPair := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [evalPair, endpointEvaluation, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      have hnat0 : MonoidalClosed.uncurry
          (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Q) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q) =
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Q := by
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
      rw [Category.id_comp] at hnat0
      have hnat := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, s)) hnat0
      have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      refine hnat.trans ?_
      change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), s) = _
      rw [h1]; rfl
    · simp only [evalPair, endpointEvaluation, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.lift_snd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      have hnat0 : MonoidalClosed.uncurry
          (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Q) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
          (SSet.stdSimplex.δ (0 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Q := by
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
      rw [Category.id_comp] at hnat0
      have hnat := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, s)) hnat0
      have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      refine hnat.trans ?_
      change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), s) = _
      rw [h1]; rfl
  have hevalPair_inner : SSet.InnerFibration evalPair := by
    rw [← hevalPair_fac]
    have : SSet.InnerFibration (iso0.hom ⊗ₘ iso0.hom) :=
      ⟨SSet.innerFibrations.of_isIso _⟩
    exact ⟨SSet.innerFibrations.comp_mem _ _ SSet.InnerFibration.mem SSet.InnerFibration.mem⟩
  let j : Q ⟶ Q ⊗ Q :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Q)
  have hsq_pb : edgeSourceFiberTarget Q x ≫ j = edgeSourceFiberToHom Q x ≫ evalPair := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [j, evalPair, Category.assoc, CartesianMonoidalCategory.lift_fst]
        dsimp only [edgeSourceFiberToHom]
        rw [← pullback.condition]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        rfl
      · simp only [j, evalPair, edgeSourceFiberTarget, Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.comp_id]
  let pb : IsPullback (edgeSourceFiberTarget Q x) (edgeSourceFiberToHom Q x) j evalPair :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq_pb
      (fun s ↦ pullback.lift (toDeltaZero s.pt) s.snd (by
        have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst Q Q) s.condition
        simp only [j, evalPair, Category.assoc, CartesianMonoidalCategory.lift_fst] at h1
        rw [← h1]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        rfl))
      (fun s ↦ by
        have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd Q Q) s.condition
        simp only [j, evalPair, Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.comp_id] at h2
        dsimp only [edgeSourceFiberTarget, edgeSourceFiberToHom]
        rw [← Category.assoc, pullback.lift_snd, ← h2])
      (fun s ↦ pullback.lift_snd _ _ _)
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          apply SSet.stdSimplex.ext; intro i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        · simpa only [edgeSourceFiberToHom, pullback.lift_snd] using hm2))
  exact ⟨SSet.innerFibrations.of_isPullback pb.flip SSet.InnerFibration.mem⟩

/-- Any map `c : unionProd Λ[m + 1, 0] ∂Δ[1] ⟶ Q` whose `{0}`-row is constant at `x`
extends to `Δ[m + 1] ⊗ Δ[1] ⟶ Q`. -/
private lemma specialLeftHorn_fill_of_dim_index
    {Q : SSet.{u}} [SSet.Quasicategory Q] {n : ℕ} {k : Fin (n + 2)}
    (d' : ℕ) (hn : n = d' + 1) (hk : k.val = 0)
    (g : (Λ[n + 1, k] : SSet.{u}) ⟶ Q)
    (x : Q _⦋0⦌)
    (hconst : ∀ (e : (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) = (Λ[n + 1, k] : SSet.{u})),
      specialLeftHornLeadingEdge d' ≫ eqToHom e ≫ g = SSet.const x) :
    ∃ l : (Δ[n + 1] : SSet.{u}) ⟶ Q, (SSet.horn (n + 1) k).ι ≫ l = g := by
  have hk0 : k = 0 := Fin.ext hk
  subst hn
  subst hk0
  have hmor : specialLeftHornLeadingEdge d' ≫ g = SSet.const x := by
    simpa using hconst rfl
  have hedge_eq : specialLeftHornEdge (n := d') g = (SSet.Edge.id x).edge := by
    unfold specialLeftHornEdge
    rw [hmor]
    change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = Q.map (SimplexCategory.σ (0 : Fin 1)).op x
    have hhom : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [hhom]
  have he : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge (n := d') g)) := by
    have h1 : (SSet.Edge.mk' (specialLeftHornEdge (n := d') g)).edge = (SSet.Edge.id x).edge :=
      (SSet.Edge.mk'_edge _).trans hedge_eq
    exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id x) h1 (edgeIsEquivalence_id x)
  exact hasAllSpecialLeftHornFillers_direct Q d' g he

private lemma horn_eqToHom_ι {n d' : ℕ} {k : Fin (n + 2)}
    (hn : n = d' + 1) (hk : k.val = 0)
    (e : (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) = (Λ[n + 1, k] : SSet.{u})) :
    eqToHom e ≫ (SSet.horn (n + 1) k).ι =
      (SSet.horn (d' + 2) (0 : Fin (d' + 3))).ι ≫ eqToHom (by rw [hn]) := by
  have hk0 : k = 0 := Fin.ext hk
  subst hn; subst hk0; simp

private lemma extend_leftOuterHorn_unionProd_constRow0
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) (m : ℕ)
    (c : (SSet.Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 2))] ∂Δ[1] : SSet.{u}) ⟶ Q)
    (hrow0 : ((Δ[m + 1] : SSet.{u}) ◁ SSet.boundary.ι (1 : Fin 2)) ≫
        SSet.Subcomplex.unionProd.ι₁ (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1) ≫ c =
      SSet.const x) :
    ∃ Φ : (Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q,
      (SSet.Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 2))] ∂Δ[1]).ι ≫ Φ = c := by
  let h := SSet.prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) 1
  let P := h.pairing
  let f := P.rankFunction
  let A : ((Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    SSet.Subcomplex.unionProd.{u} Λ[m + 1, Fin.castSucc (0 : Fin (m + 1))] ∂Δ[1]
  have hstep : ∀ (j : ℕ) (φ : (f.filtration j : SSet.{u}) ⟶ Q),
      SSet.Subcomplex.homOfLE (f.le_filtration j) ≫ φ = c →
      ∃ ψ : (f.filtration (j + 1) : SSet.{u}) ⟶ Q,
        SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ ψ = φ := by
    intro j φ hφ
    have hcell : ∀ (cell : f.Cell j),
        ∃ l : (Δ[cell.dim + 1] : SSet.{u}) ⟶ Q,
          cell.horn.ι ≫ l = Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫
            f.t j ≫ φ := by
      intro cell
      let g : (cell.horn : SSet.{u}) ⟶ Q :=
        Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫ f.t j ≫ φ
      rcases cell with ⟨u, hrank⟩
      obtain ⟨s, rfl⟩ := h.equivII.surjective u
      let cell : f.Cell j := ⟨h.equivII s, hrank⟩
      have hval : cell.index.val = (h.index s).val := by
        change ((P.isUniquelyCodimOneFace (h.equivII s)).index rfl).val = (h.index s).val
        convert h.isUniquelyCodimOneFace_index_coe s (d := (h.equivII s).val.dim) rfl
        · rfl
        · exact congrArg Subtype.val (h.pairing_p_equivII s)
      have hlt_last : cell.index < Fin.last (cell.dim + 1) := by
        rw [Fin.lt_def, Fin.val_last, hval]
        exact s.index.isLt
      by_cases hpos : 0 < cell.index
      · obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling hpos hlt_last g
        exact ⟨l, hl.symm⟩
      · have hidx0 : cell.index = 0 := by
          have := Nat.eq_zero_of_not_pos (fun hlt ↦ hpos (Fin.lt_def.mpr hlt))
          exact Fin.ext this
        have hs0 : s.index = 0 := by
          apply Fin.ext
          have : (h.index s).val = 0 := by rw [← hval, hidx0]; rfl
          exact this
        have his := s.isIndex
        rw [hs0] at his
        have hsnd_eq : (s.x.cast s.hd).simplex.2 (1 : Fin (s.d + 2)) =
            (s.x.cast s.hd).simplex.2 (0 : Fin (s.d + 2)) := his.2.2
        have hsnd0 : (s.x.cast s.hd).simplex.2 (0 : Fin (s.d + 2)) = 0 := by
          obtain ⟨i, hi⟩ := SSet.prodStdSimplex.pairingCore.mem_range_right s.x s.hd (0 : Fin 2)
          have hle : (s.x.cast s.hd).simplex.2 0 ≤ (s.x.cast s.hd).simplex.2 i :=
            SSet.stdSimplex.monotone_apply (s.x.cast s.hd).simplex.2 i.zero_le
          rw [hi] at hle
          exact le_antisymm hle (Fin.zero_le _)
        have hsnd1 : (s.x.cast s.hd).simplex.2 (1 : Fin (s.d + 2)) = 0 :=
          hsnd_eq.trans hsnd0
        have hdim_pos : 1 ≤ cell.dim := by
          obtain ⟨i, hi⟩ := SSet.prodStdSimplex.pairingCore.mem_range_right s.x s.hd (1 : Fin 2)
          have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0, hsnd0] at hi; exact Fin.zero_ne_one hi
          have hi1 : i ≠ 1 := fun h1 ↦ by rw [h1, hsnd1] at hi; exact Fin.zero_ne_one hi
          have hi0v : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
          have hi1v : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
          have hi2 : 2 ≤ i.val := by omega
          have : 2 < s.d + 2 := lt_of_le_of_lt hi2 i.isLt
          exact Nat.succ_le_of_lt (by change 0 < s.d; omega)
        obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hdim_pos
        have hdim_eq : cell.dim = d' + 1 := hd'
        refine specialLeftHorn_fill_of_dim_index d' hdim_eq (by rw [hidx0]; rfl) g x
          (fun e ↦ ?_)
        · have hfac : specialLeftHornLeadingEdge d' ≫ eqToHom e ≫
              Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫ f.t j =
              (CartesianMonoidalCategory.lift
                (SSet.stdSimplex.map (SimplexCategory.Hom.mk
                  ⟨fun i ↦ (s.x.cast s.hd).simplex.1 (if i = 0 then 0 else 1), by
                    intro a b hab
                    fin_cases a <;> fin_cases b
                    · exact le_rfl
                    · exact SSet.stdSimplex.monotone_apply _ (by simp)
                    · exact absurd hab (by decide)
                    · exact le_rfl⟩))
                (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                ((Δ[m + 1] : SSet.{u}) ◁ SSet.boundary.ι (1 : Fin 2)) ≫
                SSet.Subcomplex.unionProd.ι₁
                  (SSet.horn (m + 1) (Fin.castSucc (0 : Fin (m + 1)))) (SSet.boundary 1)) ≫
                SSet.Subcomplex.homOfLE (f.le_filtration j) := by
            apply (cancel_mono (f.filtration j).ι).1
            rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
            have ht_ι : Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫
                f.t j ≫ (f.filtration j).ι = cell.horn.ι ≫ cell.map := by
              have hw := congrArg (fun ψ ↦ Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫
                ψ ≫ (f.filtration (j + 1)).ι) (f.w j)
              simp only [Category.assoc] at hw
              have hle : SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫
                  (f.filtration (j + 1)).ι = (f.filtration j).ι := rfl
              rw [hle] at hw
              rw [hw, ← Category.assoc, cell.ι_m, Category.assoc]
              have hb : Sigma.ι (fun c : f.Cell j ↦ (Δ[c.dim + 1] : SSet.{u})) cell ≫
                  f.b j ≫ (f.filtration (j + 1)).ι = cell.map := by
                rw [← Category.assoc, cell.ι_b]
                rfl
              rw [hb]
            rw [ht_ι]
            have hA_ι : SSet.Subcomplex.homOfLE (f.le_filtration j) ≫ (f.filtration j).ι = A.ι := rfl
            rw [hA_ι]
            have hsq : eqToHom e ≫ cell.horn.ι =
                (SSet.horn (d' + 2) (0 : Fin (d' + 3))).ι ≫ eqToHom (by rw [hdim_eq]) :=
              horn_eqToHom_ι hdim_eq (by rw [hidx0]; rfl) e
            rw [← Category.assoc (eqToHom _), hsq, Category.assoc,
              ← Category.assoc (specialLeftHornLeadingEdge d')]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp]
            have hlead : SSet.yonedaEquiv (specialLeftHornLeadingEdge d' ≫
                (SSet.horn (d' + 2) (0 : Fin (d' + 3))).ι) =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
                  ⟨fun i ↦ if i = 0 then (0 : Fin (d' + 3)) else (1 : Fin (d' + 3)),
                    by
                      intro a b hab
                      fin_cases a <;> fin_cases b
                      · exact le_rfl
                      · simp
                      · exact absurd hab (by decide)
                      · exact le_rfl⟩) := by
              apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
            rw [hlead]
            have hsd : s.d = d' + 1 := hdim_eq
            have hmp : cell.map = SSet.yonedaEquiv.symm (s.x.cast s.hd).simplex := by
              dsimp only [SSet.Subcomplex.Pairing.RankFunction.Cell.map, cell]
              have hp : (P.p (h.equivII s)).val.toS = s.x.toS := by
                have h1 := congrArg (fun t ↦ t.val.toS) (h.pairing_p_equivII s)
                simp only [SSet.Subcomplex.PairingCore.equivI, Equiv.ofInjective_apply] at h1
                exact h1.trans (s.x.toS.cast_eq_self s.hd)
              have hcast_eq : ∀ {a b : ((Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).S}
                  (hab : a = b) {k : ℕ} (ha : a.dim = k) (hb : b.dim = k),
                  (a.cast ha).simplex = (b.cast hb).simplex := by
                intro a b hab k ha hb; subst hab; rfl
              exact congrArg SSet.yonedaEquiv.symm (hcast_eq hp _ s.hd)
            let edge01 (k : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ :=
              SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then (0 : Fin (k + 2)) else (1 : Fin (k + 2)),
                by
                  intro a b hab
                  fin_cases a <;> fin_cases b
                  · exact le_rfl
                  · simp
                  · exact absurd hab (by decide)
                  · exact le_rfl⟩
            have heval : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
                (y : ((Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋n₁ + 1⦌),
                (eqToHom (by rw [hn]) ≫ SSet.yonedaEquiv.symm y).app (op ⦋1⦌)
                  (SSet.stdSimplex.objEquiv.symm (edge01 n₂)) =
                ((Δ[m + 1] : SSet.{u}).map (edge01 n₁).op y.1,
                 (Δ[1] : SSet.{u}).map (edge01 n₁).op y.2) := by
              intro n₁ n₂ hn y
              subst hn
              rw [eqToHom_refl, Category.id_comp, SSet.yonedaEquiv_symm_app_objEquiv_symm]
              rfl
            rw [hmp, heval hsd (s.x.cast s.hd).simplex]
            apply Prod.ext
            · apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
            · apply SSet.stdSimplex.ext; intro i
              fin_cases i
              · exact hsnd0
              · exact hsnd1
          dsimp only [g]
          have h1 : (specialLeftHornLeadingEdge d' ≫ eqToHom e ≫
              Sigma.ι (fun c : f.Cell j ↦ (c.horn : SSet.{u})) cell ≫ f.t j) ≫ φ =
              SSet.const x := by
            rw [hfac, Category.assoc, hφ, Category.assoc, Category.assoc]
            have hrow0' : ((Δ[m + 1] : SSet.{u}) ◁ SSet.boundary.ι (1 : Fin 2)) ≫
                SSet.Subcomplex.unionProd.ι₁
                  (SSet.horn (m + 1) (Fin.castSucc (0 : Fin (m + 1)))) (SSet.boundary 1) ≫ c =
                SSet.const x := hrow0
            rw [hrow0', SSet.comp_const]
          simpa only [Category.assoc] using h1
    choose l hl using hcell
    let descL : (∐ fun c : f.Cell j ↦ (Δ[c.dim + 1] : SSet.{u})) ⟶ Q := Sigma.desc l
    have hcomm : f.m j ≫ descL = f.t j ≫ φ := by
      apply Limits.Sigma.hom_ext
      intro c
      rw [← Category.assoc, c.ι_m, Category.assoc, Limits.Sigma.ι_comp_desc]
      exact hl c
    obtain ⟨ψ, hψ1, _⟩ := (f.isPushout j).exists_desc φ descL hcomm.symm
    exact ⟨ψ, hψ1⟩
  -- Iterate `hstep` along `ℕ` and take the colimit desc
  let seq : ∀ j : ℕ, { φ : (f.filtration j : SSet.{u}) ⟶ Q //
      SSet.Subcomplex.homOfLE (f.le_filtration j) ≫ φ = c } :=
    Nat.rec
      ⟨eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot) ≫ c, by
        have : SSet.Subcomplex.homOfLE (f.le_filtration 0) ≫
            eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot) = 𝟙 (A : SSet.{u}) := by
          apply (cancel_mono A.ι).1
          rw [Category.id_comp, Category.assoc]
          have hbot : f.filtration 0 = A := f.filtration_bot
          have h1 : eqToHom (congrArg SSet.Subcomplex.toSSet hbot) ≫ A.ι = (f.filtration 0).ι := by
            generalize f.filtration 0 = B at hbot; subst hbot; simp
          rw [h1]; rfl
        rw [← Category.assoc, this, Category.id_comp]⟩
      (fun j ih ↦
        let hnext := hstep j ih.1 ih.2
        ⟨hnext.choose, by
          have hle : SSet.Subcomplex.homOfLE (f.le_filtration (j + 1)) =
              SSet.Subcomplex.homOfLE (f.le_filtration j) ≫
                SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ j)) := by
            ext U z; rfl
          rw [hle, Category.assoc, hnext.choose_spec, ih.2]⟩)
  have hseq_succ : ∀ j : ℕ,
      SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ (seq (j + 1)).1 =
        (seq j).1 :=
    fun j ↦ (hstep j (seq j).1 (seq j).2).choose_spec
  have hseq_le : ∀ {i j : ℕ} (hij : i ≤ j),
      SSet.Subcomplex.homOfLE (f.filtration_monotone hij) ≫ (seq j).1 = (seq i).1 := by
    intro i j hij
    induction hij with
    | refl => ext U z; rfl
    | @step k hik ih =>
        have hcomp : SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ_of_le hik)) =
            SSet.Subcomplex.homOfLE (f.filtration_monotone hik) ≫
              SSet.Subcomplex.homOfLE (f.filtration_monotone (Nat.le_succ k)) := by
          ext U z; rfl
        rw [hcomp, Category.assoc, hseq_succ, ih]
  let cocone : Cocone (f.filtration_monotone.functor ⋙ SSet.Subcomplex.toSSetFunctor) :=
    { pt := Q
      ι :=
        { app := fun j ↦ (seq j).1
          naturality := fun i j hij ↦ by
            change SSet.Subcomplex.homOfLE (f.filtration_monotone (leOfHom hij)) ≫ (seq j).1 =
              (seq i).1 ≫ 𝟙 Q
            rw [Category.comp_id]
            exact hseq_le (leOfHom hij) } }
  let Φ : (Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
    f.relativeCellComplex.isColimit.desc cocone
  refine ⟨Φ, ?_⟩
  have h0 := f.relativeCellComplex.isColimit.fac cocone 0
  have hι : A.ι = eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot.symm) ≫
      (f.relativeCellComplex.incl.app 0) := by
    have hbot : f.filtration 0 = A := f.filtration_bot
    change A.ι = eqToHom (congrArg SSet.Subcomplex.toSSet hbot.symm) ≫ (f.filtration 0).ι
    generalize f.filtration 0 = B at hbot
    subst hbot
    simp
  change A.ι ≫ Φ = c
  rw [hι, Category.assoc]
  change eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot.symm) ≫
      (f.relativeCellComplex.incl.app 0 ≫ Φ) = c
  rw [h0]
  change eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot.symm) ≫
      eqToHom (congrArg SSet.Subcomplex.toSSet f.filtration_bot) ≫ c = c
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Target evaluation `ev₁ : edgeSourceFiber Q x ⟶ Q` is a left fibration for every
quasicategory `Q` and vertex `x : Q _⦋0⦌`. -/
instance edgeSourceFiberTarget_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    LeftFibration (edgeSourceFiberTarget Q x) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  cases hi with
  | intro k hk =>
      rename_i m
      by_cases h0 : 0 < k
      · have hm : m ≠ 0 := by
          intro hm0
          subst hm0
          have hklt : k.val < 1 := hk
          have hkpos : 0 < k.val := h0
          omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact (SSet.innerFibration_iff (edgeSourceFiberTarget Q x)).mp inferInstance
          _ ⟨k, h0, hk⟩
      · have hk0 : k = 0 := by
          exact Fin.ext (Nat.eq_zero_of_not_pos (fun hlt ↦ h0 (Fin.lt_def.mpr hlt)))
        subst hk0
        refine ⟨fun {f g} sq ↦ ?_⟩
        -- Build the boundary-rows + horn-cylinder map into Q
        let r : (Δ[m + 1] : SSet.{u}) ⊗ (∂Δ[1] : SSet.{u}) ⟶ Q :=
          { app := fun U ↦ TypeCat.ofHom fun z ↦
              if SSet.stdSimplex.asOrderHom z.2.val 0 = 0 then
                Q.map (U.unop.const ⦋0⦌ 0).op x
              else
                g.app U z.1
            naturality := fun U V φ ↦ by
              apply ConcreteCategory.hom_ext; intro z
              have hconst : SSet.stdSimplex.asOrderHom
                  (((∂Δ[1] : SSet.{u}).map φ z.2).val) 0 =
                  SSet.stdSimplex.asOrderHom z.2.val 0 :=
                boundaryOne_const_asOrderHom z.2 (φ.unop.toOrderHom 0)
              change (if SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map φ z.2).val) 0 = 0 then
                  Q.map (V.unop.const ⦋0⦌ 0).op x
                else g.app V ((Δ[m + 1] : SSet.{u}).map φ z.1)) =
                Q.map φ (if SSet.stdSimplex.asOrderHom z.2.val 0 = 0 then
                  Q.map (U.unop.const ⦋0⦌ 0).op x else g.app U z.1)
              rw [hconst]
              split_ifs
              · rw [← CategoryTheory.comp_apply, ← Functor.map_comp]; rfl
              · exact (NatTrans.naturality_apply g φ z.1) }
        let d : (Λ[m + 1, (0 : Fin (m + 2))] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
          (β_ (Λ[m + 1, (0 : Fin (m + 2))] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
            MonoidalClosed.uncurry (f ≫ edgeSourceFiberToHom Q x)
        have hcompat :
            ((SSet.horn (m + 1) (0 : Fin (m + 2))).ι ▷ (∂Δ[1] : SSet.{u})) ≫ r =
              ((Λ[m + 1, (0 : Fin (m + 2))] : SSet.{u}) ◁ (SSet.boundary 1).ι) ≫ d := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have hconst := boundaryOne_const_asOrderHom z.2
          change (if SSet.stdSimplex.asOrderHom z.2.val 0 = 0 then
              Q.map (U.unop.const ⦋0⦌ 0).op x else g.app U z.1.val) =
            (MonoidalClosed.uncurry (f ≫ edgeSourceFiberToHom Q x)).app U (z.2.val, z.1)
          split_ifs with hz0
          · have hz2 : z.2.val = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
                stdSimplex1Vertex0 := by
              apply SSet.stdSimplex.ext; intro l
              change SSet.stdSimplex.asOrderHom z.2.val l = 0
              rw [hconst l, hz0]
            rw [hz2]
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (show f ≫ edgeSourceFiberToHom Q x ≫ internalHomEdgeEval₀ Q = SSet.const x by
                  dsimp only [edgeSourceFiberToHom]
                  rw [← pullback.condition]
                  apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w; rfl) U) z.1
            exact hcond.symm
          · have hz2 : z.2.val = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
                stdSimplex1Vertex1 := by
              apply SSet.stdSimplex.ext; intro l
              change SSet.stdSimplex.asOrderHom z.2.val l = 1
              rw [hconst l]
              generalize SSet.stdSimplex.asOrderHom z.2.val 0 = b at hz0 ⊢
              fin_cases b <;> simp_all
            rw [hz2]
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app sq.w U) z.1
            exact hcond.symm
        let c : (SSet.Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 2))] ∂Δ[1] : SSet.{u}) ⟶ Q :=
          (SSet.Subcomplex.unionProd.isPushout
            (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1)).desc r d hcompat
        have hrow0 : ((Δ[m + 1] : SSet.{u}) ◁ SSet.boundary.ι (1 : Fin 2)) ≫
            SSet.Subcomplex.unionProd.ι₁ (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1) ≫
              c = SSet.const x := by
          rw [← Category.assoc, Category.assoc ((Δ[m + 1] : SSet.{u}) ◁ _),
            (SSet.Subcomplex.unionProd.isPushout _ _).inl_desc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h0 : SSet.stdSimplex.asOrderHom
              ((SSet.boundary.ι (1 : Fin 2)).app U z.2).val 0 = 0 := by
            change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom 0) = 0
            generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom 0 = j; fin_cases j; rfl
          change (if SSet.stdSimplex.asOrderHom ((SSet.boundary.ι (1 : Fin 2)).app U z.2).val 0 = 0
              then Q.map (U.unop.const ⦋0⦌ 0).op x else g.app U z.1) = _
          simp only [h0, ↓reduceIte]; rfl
        obtain ⟨Φ, hΦ⟩ := extend_leftOuterHorn_unionProd_constRow0 Q x m c hrow0
        let lHom : (Δ[m + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
          MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[m + 1] : SSet.{u})).hom ≫ Φ)
        have hl0 : lHom ≫ internalHomEdgeEval₀ Q =
            toDeltaZero (Δ[m + 1] : SSet.{u}) ≫ endpointVertex Q x := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h1 := congrArg (fun ψ ↦ ψ.app U (z, SSet.stdSimplex.const 0 0 U)) hrow0
          have h2 := congrArg (fun ψ ↦ ψ.app U
            ((SSet.Subcomplex.unionProd.ι₁ _ _).app U
              (z, (SSet.boundary.ι (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)))) hΦ
          change (MonoidalClosed.uncurry lHom).app U
              ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z) = _
          dsimp only [lHom]
          rw [MonoidalClosed.uncurry_curry]
          change Φ.app U
              (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) = _
          have heq : ((SSet.Subcomplex.unionProd.ι₁
              (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1)).app U
              (z, (SSet.boundary.ι (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U))).val =
              (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) := by
            apply Prod.ext; · rfl
            · apply SSet.stdSimplex.ext; intro i; rfl
          rw [← heq]
          exact h2.trans h1
        let l : (Δ[m + 1] : SSet.{u}) ⟶ edgeSourceFiber Q x :=
          pullback.lift (toDeltaZero _) lHom hl0.symm
        refine ⟨⟨
          { l := l
            fac_left := by
              apply pullback.hom_ext
              · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
                apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
              · dsimp only [l]
                rw [Category.assoc, pullback.lift_snd]
                apply MonoidalClosed.uncurry_injective
                rw [MonoidalClosed.uncurry_natural_left]
                dsimp only [lHom]
                rw [MonoidalClosed.uncurry_curry]
                have h2 := congrArg (fun ψ ↦ SSet.Subcomplex.unionProd.ι₂
                  (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1) ≫ ψ) hΦ
                rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι,
                  (SSet.Subcomplex.unionProd.isPushout _ _).inr_desc] at h2
                apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
                have := congrArg (fun ψ ↦ ψ.app U (z.2, z.1)) h2
                exact this
            fac_right := by
              dsimp only [l, edgeSourceFiberTarget, edgeSourceFiberToHom]
              rw [← Category.assoc, pullback.lift_snd]
              apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
              have h1 := congrArg (fun ψ ↦ ψ.app U
                (z, (SSet.boundary.ι (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)))
                ((SSet.Subcomplex.unionProd.isPushout
                  (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1)).inl_desc r d hcompat)
              have h2 := congrArg (fun ψ ↦ ψ.app U
                ((SSet.Subcomplex.unionProd.ι₁ _ _).app U
                  (z, (SSet.boundary.ι (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)))) hΦ
              change (MonoidalClosed.uncurry lHom).app U
                  ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
                    stdSimplex1Vertex1, z) = g.app U z
              dsimp only [lHom]
              rw [MonoidalClosed.uncurry_curry]
              change Φ.app U
                  (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
                    stdSimplex1Vertex1) = g.app U z
              have heq : ((SSet.Subcomplex.unionProd.ι₁
                  (SSet.horn (m + 1) (0 : Fin (m + 2))) (SSet.boundary 1)).app U
                  (z, (SSet.boundary.ι (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U))).val =
                  (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
                    stdSimplex1Vertex1) := by
                apply Prod.ext; · rfl
                · apply SSet.stdSimplex.ext; intro i; rfl
              rw [← heq]
              refine h2.trans (h1.trans ?_)
              have hne : SSet.stdSimplex.asOrderHom
                  ((SSet.boundary.ι.{u} (0 : Fin 2)).app U
                    (SSet.stdSimplex.const.{u} 0 0 U)).val 0 ≠ 0 := by
                change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
                  ((SSet.stdSimplex.objEquiv (SSet.stdSimplex.const.{u} 0 0 U)).toOrderHom 0) ≠ 0
                simp [SimplexCategory.δ, Fin.succAbove]
              change (if SSet.stdSimplex.asOrderHom
                  ((SSet.boundary.ι.{u} (0 : Fin 2)).app U
                    (SSet.stdSimplex.const.{u} 0 0 U)).val 0 = 0
                  then Q.map (U.unop.const ⦋0⦌ 0).op x else g.app U z) = g.app U z
              exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hne }⟩⟩


/-! ## Section 3: `leftMappingSpaceToEndpointFiber` is a bicategorical equivalence -/

private lemma forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val'
    {X K Q : SSet.{u}} (ψ : simplicialJoin X K ⟶ Q) (a : X ⟶ Q)
    (h : simplicialJoinLeftInclusion X K ≫ ψ = a) :
    forgetAugmentation.{u}.map (fixedBaseDayConvolutionMapOfJoin ψ a h).1 = ψ := by
  exact forgetAugmentation_augmentedJoinMapOfUnderlying X K Q ψ

private lemma simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase'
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

private lemma yonedaEquiv_symm_app_id' {X : SSet.{u}} {n : SimplexCategory}
    (u : X.obj (op n)) :
    (SSet.yonedaEquiv.symm u).app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) = u := by
  simp

private lemma yonedaEquiv_symm_map_eq' {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (u : X.obj (op n)) :
    SSet.yonedaEquiv.symm (X.map f.op u) = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm u := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map f) = SSet.stdSimplex.objEquiv.symm f := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [h1, SSet.yonedaEquiv_symm_app_objEquiv_symm]

/-- Construct an `n`-simplex of `underSlice Q x` from an `(n + 1)`-simplex of `Q`
whose `0`-th vertex is `x`. -/
def underSliceSimplexOfCone (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (ψ : (Δ[n + 1] : SSet.{u}) ⟶ Q)
    (hψ : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ ψ =
      endpointVertex Q x) :
    (underSlice Q x).obj (op ⦋n⦌) :=
  SSet.yonedaEquiv
    ((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).symm
      (fixedBaseDayConvolutionMapOfJoin
        ((CoherentNerveMappingComparison.leftConeStdSimplexIso n).hom ≫ ψ)
        (SSet.yonedaEquiv.symm x)
        (by
          rw [← Category.assoc]
          change (CoherentNerveMappingComparison.leftConeVertex n ≫
            (CoherentNerveMappingComparison.leftConeStdSimplexIso n).hom) ≫ ψ = _
          rw [
            CoherentNerveMappingComparison.leftConeVertex_comp_leftConeStdSimplexIso n, hψ]
          apply SSet.yonedaEquiv.injective
          simp [endpointVertex])))

lemma underSliceSimplexToCone_ofCone (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (ψ : (Δ[n + 1] : SSet.{u}) ⟶ Q)
    (hψ : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ ψ =
      endpointVertex Q x) :
    underSliceSimplexToCone Q x (underSliceSimplexOfCone Q x ψ hψ) = ψ := by
  unfold underSliceSimplexToCone underSliceSimplexOfCone
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

lemma underSliceSimplexToCone_injective (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    {u₁ u₂ : (underSlice Q x).obj (op ⦋n⦌)}
    (h : underSliceSimplexToCone Q x u₁ = underSliceSimplexToCone Q x u₂) :
    u₁ = u₂ := by
  unfold underSliceSimplexToCone at h
  have hfor := (cancel_epi (CoherentNerveMappingComparison.leftConeStdSimplexIso n).inv).1 h
  have haug := augmentedMapToEmptyAugmentation_ext hfor
  exact SSet.yonedaEquiv.symm.injective
    ((relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).injective (Subtype.ext haug))

private lemma underSliceSimplexToCone_map' (Q : SSet.{u}) (x : Q _⦋0⦌) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : (underSlice Q x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Q x ((underSlice Q x).map f.op u) =
      SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f) ≫
        underSliceSimplexToCone Q x u := by
  unfold underSliceSimplexToCone
  rw [yonedaEquiv_symm_map_eq', relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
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

private lemma underSliceSimplexToCone_vertex0' (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
        underSliceSimplexToCone Q x u =
      endpointVertex Q x := by
  unfold underSliceSimplexToCone
  rw [← CoherentNerveMappingComparison.leftConeVertex_comp_leftConeStdSimplexIso n,
    Category.assoc, Iso.hom_inv_id_assoc]
  change simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ _ = _
  rw [simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase']
  apply SSet.yonedaEquiv.injective
  simp [endpointVertex]

private lemma underSliceSimplexToCone_d0' (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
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

private lemma curry_comp_internalHomEdgeEval₀ {A Q : SSet.{u}}
    (φ : (Δ[1] : SSet.{u}) ⊗ A ⟶ Q) :
    MonoidalClosed.curry φ ≫ internalHomEdgeEval₀ Q =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A) ≫ φ := by
  have h := MonoidalClosed.uncurry_curry φ
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  exact congrArg (fun ψ ↦ ψ.app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, a)) h

private lemma curry_comp_internalHomEdgeEval₁ {A Q : SSet.{u}}
    (φ : (Δ[1] : SSet.{u}) ⊗ A ⟶ Q) :
    MonoidalClosed.curry φ ≫ internalHomEdgeEval₁ Q =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A) ≫ φ := by
  have h := MonoidalClosed.uncurry_curry φ
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  exact congrArg (fun ψ ↦ ψ.app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, a)) h

/-- The canonical inclusion `underSlice Q x ⟶ edgeSourceFiber Q x` induced by
`underSliceConeCollapsePrism Q x`. -/
def underSliceToEdgeSourceFiber (Q : SSet.{u}) (x : Q _⦋0⦌) :
    underSlice Q x ⟶ edgeSourceFiber Q x :=
  pullback.lift
    (toDeltaZero (underSlice Q x))
    (MonoidalClosed.curry (underSliceConeCollapsePrism Q x))
    (by
      rw [curry_comp_internalHomEdgeEval₀]
      apply NatTrans.ext; funext U; rcases U with ⟨m⟩
      apply ConcreteCategory.hom_ext; intro u
      have hcol : (leftConeCollapseMap m.len).app (op m)
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex0,
            SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ 0)).app (op m)
            (SSet.stdSimplex.const 0 0 (op m)) := by
        apply SSet.stdSimplex.ext; intro i; rfl
      change (endpointVertex Q x).app (op m) (SSet.stdSimplex.const 0 0 (op m)) =
        (underSliceSimplexToCone Q x u).app (op m)
          ((leftConeCollapseMap m.len).app (op m)
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex0,
              SSet.stdSimplex.objEquiv.symm (𝟙 m)))
      rw [hcol]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (underSliceSimplexToCone_vertex0' Q x u) (op m))
        (SSet.stdSimplex.const 0 0 (op m))).symm)

@[reassoc]
lemma underSliceToEdgeSourceFiber_target (Q : SSet.{u}) (x : Q _⦋0⦌) :
    underSliceToEdgeSourceFiber Q x ≫ edgeSourceFiberTarget Q x =
      underSliceProjection Q x := by
  dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberTarget, edgeSourceFiberToHom]
  rw [← Category.assoc, pullback.lift_snd, curry_comp_internalHomEdgeEval₁]
  apply NatTrans.ext; funext U; rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro u
  change (underSliceSimplexToCone Q x u).app (op m)
      ((leftConeCollapseMap m.len).app (op m)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex1,
          SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (underSliceProjection Q x).app (op m) u
  have hcol : (leftConeCollapseMap m.len).app (op m)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex1,
        SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.δ (0 : Fin (m.len + 2))).app (op m)
        (SSet.stdSimplex.objEquiv.symm (𝟙 m)) := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [hcol]
  have hd0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceSimplexToCone_d0' Q x u) (op m))
    (SSet.stdSimplex.objEquiv.symm (𝟙 m))
  change (underSliceSimplexToCone Q x u).app (op m)
      ((SSet.stdSimplex.δ (0 : Fin (m.len + 2))).app (op m)
        (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (underSliceProjection Q x).app (op m)
      ((SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) at hd0
  rw [hd0, yonedaEquiv_symm_app_id']

private lemma underSliceConeCollapsePrism_comp_simplex' (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm u) ≫ underSliceConeCollapsePrism Q x =
      leftConeCollapseMap n ≫ underSliceSimplexToCone Q x u := by
  apply NatTrans.ext; funext U; rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro z
  let f : m ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv z.2
  have hmap : (SSet.yonedaEquiv.symm u).app (op m) z.2 = (underSlice Q x).map f.op u := by
    change (SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm f) = _
    have h1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm u) f.op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    have h1' : (Δ[n] : SSet.{u}).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        SSet.stdSimplex.objEquiv.symm f := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [h1', yonedaEquiv_symm_app_id'] at h1
    exact h1
  change (underSliceSimplexToCone Q x ((SSet.yonedaEquiv.symm u).app (op m) z.2)).app (op m)
      ((leftConeCollapseMap m.len).app (op m) (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (underSliceSimplexToCone Q x u).app (op m) ((leftConeCollapseMap n).app (op m) (z.1, z.2))
  rw [hmap, underSliceSimplexToCone_map' Q x f u]
  change (underSliceSimplexToCone Q x u).app (op m)
      ((leftConeCollapseMap m.len ≫
        SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f)).app (op m)
          (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) = _
  congr 1
  apply SSet.stdSimplex.ext; intro i
  change (CoherentNerveMappingComparison.initialAdjoinHom f).toOrderHom
      (if SSet.stdSimplex.asOrderHom z.1 i = 0 then (0 : Fin (m.len + 2)) else i.succ) =
    if SSet.stdSimplex.asOrderHom z.1 i = 0 then (0 : Fin (n + 2)) else (f.toOrderHom i).succ
  split_ifs <;> rfl

/-- `underSliceToEdgeSourceFiber Q x` is a monomorphism. -/
instance underSliceToEdgeSourceFiber_mono (Q : SSet.{u}) (x : Q _⦋0⦌) :
    Mono (underSliceToEdgeSourceFiber Q x) := by
  constructor
  intro Z f g h
  apply NatTrans.ext; funext U; rcases U with ⟨n⟩
  apply ConcreteCategory.hom_ext; intro z
  let u₁ := f.app (op n) z
  let u₂ := g.app (op n) z
  change u₁ = u₂
  have hsnd := congrArg (fun φ ↦
    SSet.yonedaEquiv.symm z ≫ φ ≫ edgeSourceFiberToHom Q x) h
  dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberToHom] at hsnd
  simp only [Category.assoc, pullback.lift_snd] at hsnd
  have hu := congrArg MonoidalClosed.uncurry hsnd
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hu
  have h1 : SSet.yonedaEquiv.symm z ≫ f = SSet.yonedaEquiv.symm u₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : SSet.yonedaEquiv.symm z ≫ g = SSet.yonedaEquiv.symm u₂ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, h1, h2, underSliceConeCollapsePrism_comp_simplex',
    underSliceConeCollapsePrism_comp_simplex'] at hu
  exact underSliceSimplexToCone_injective Q x ((cancel_epi (leftConeCollapseMap n.len)).1 hu)

/-- Pointwise minimum `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minDeltaOne : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun z ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ min (SSet.stdSimplex.asOrderHom z.1 i) (SSet.stdSimplex.asOrderHom z.2 i),
         fun a b hab ↦ le_min
          (le_trans (min_le_left _ _) (SSet.stdSimplex.monotone_apply z.1 hab))
          (le_trans (min_le_right _ _) (SSet.stdSimplex.monotone_apply z.2 hab))⟩)
  naturality U V f := by
    apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; rfl

/-- The canonical basepoint of `edgeSourceFiber Q x` (the degenerate edge at `x`). -/
def edgeSourceFiberBasepoint (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (edgeSourceFiber Q x) _⦋0⦌ :=
  (pullback.lift (𝟙 (Δ[0] : SSet.{u}))
    (MonoidalClosed.curry (SSet.const x))
    (by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      rfl)).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))

/-- The canonical basepoint of `underSlice Q x` (the degenerate edge at `x`). -/
def underSliceBasepoint (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (underSlice Q x) _⦋0⦌ :=
  underSliceSimplexOfCone Q x (SSet.const x) (by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl)

/-- Contraction of `edgeSourceFiber Q x` onto `edgeSourceFiberBasepoint Q x` via `minDeltaOne`. -/
def edgeSourceFiberContraction (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ edgeSourceFiber Q x ⟶ edgeSourceFiber Q x :=
  pullback.lift
    (toDeltaZero _)
    (MonoidalClosed.curry
      ((α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)))
    (by
      rw [curry_comp_internalHomEdgeEval₀]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      have hmin : minDeltaOne.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z.1) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i
        change min (0 : Fin 2) (SSet.stdSimplex.asOrderHom z.1 i) = 0
        exact min_eq_left (Fin.zero_le _)
      change (endpointVertex Q x).app U (SSet.stdSimplex.const 0 0 U) =
        (MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)).app U
          (minDeltaOne.app U
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z.1),
            z.2)
      rw [hmin]
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (pullback.condition (f := endpointVertex Q x) (g := internalHomEdgeEval₀ Q)) U) z.2
      exact hcond.trans rfl)

/-- The simplicial operator `φ_t : ⦋n + 1⦌ ⟶ ⦋n + 1⦌` sending `0 ↦ 0` and
`i + 1 ↦ if t(i) = 0 then 0 else i + 1`. -/
private def coneContractionHom {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (⦋n + 1⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j ↦ Fin.cases (0 : Fin (n + 2))
      (fun i ↦ if SSet.stdSimplex.asOrderHom t i = 0 then (0 : Fin (n + 2)) else i.succ) j,
     by
      intro a b hab
      cases a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Nat.not_succ_le_zero i.val)
        | succ j =>
          dsimp only [Fin.cases_succ]
          split_ifs with hi hj hj
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            have hle : SSet.stdSimplex.asOrderHom t i ≤ SSet.stdSimplex.asOrderHom t j :=
              SSet.stdSimplex.monotone_apply t (Fin.succ_le_succ_iff.mp hab)
            rw [hj] at hle
            exact hi (le_antisymm hle (Fin.zero_le _))
          · exact hab⟩

private lemma coneContractionHom_vertex0 {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ coneContractionHom t =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
  ext i; rfl

private def underSliceContractionApp (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (u : (underSlice Q x) _⦋n⦌) : (underSlice Q x) _⦋n⦌ :=
  underSliceSimplexOfCone Q x
    (SSet.stdSimplex.map (coneContractionHom t) ≫ underSliceSimplexToCone Q x u)
    (by
      rw [← Category.assoc, ← SSet.stdSimplex.map_comp, coneContractionHom_vertex0]
      exact underSliceSimplexToCone_vertex0' Q x u)

private lemma underSliceSimplexToCone_contractionApp (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (u : (underSlice Q x) _⦋n⦌) :
    underSliceSimplexToCone Q x (underSliceContractionApp Q x t u) =
      SSet.stdSimplex.map (coneContractionHom t) ≫ underSliceSimplexToCone Q x u :=
  underSliceSimplexToCone_ofCone Q x _ _

/-- Contraction of `underSlice Q x` onto `underSliceBasepoint Q x`, compatible with
`edgeSourceFiberContraction Q x` under `underSliceToEdgeSourceFiber Q x`. -/
def underSliceContraction (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ underSlice Q x ⟶ underSlice Q x where
  app U := TypeCat.ofHom fun z ↦ underSliceContractionApp Q x z.1 z.2
  naturality U V f := by
    rcases U with ⟨m⟩
    rcases V with ⟨n⟩
    rcases f with ⟨g⟩
    apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨t, u⟩
    apply underSliceSimplexToCone_injective Q x
    change underSliceSimplexToCone Q x
        (underSliceContractionApp Q x ((Δ[1] : SSet.{u}).map g.op t) ((underSlice Q x).map g.op u)) =
      underSliceSimplexToCone Q x ((underSlice Q x).map g.op (underSliceContractionApp Q x t u))
    rw [underSliceSimplexToCone_contractionApp, underSliceSimplexToCone_map' Q x g,
      underSliceSimplexToCone_map' Q x g, underSliceSimplexToCone_contractionApp,
      ← Category.assoc, ← Category.assoc, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    congr 2
    ext j
    refine Fin.cases rfl (fun i ↦ ?_) j
    have ht : SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g.op t) i =
        SSet.stdSimplex.asOrderHom t (g.toOrderHom i) := rfl
    by_cases h0 : SSet.stdSimplex.asOrderHom t (g.toOrderHom i) = 0
    · simp [coneContractionHom, CoherentNerveMappingComparison.initialAdjoinHom,
        CoherentNerveMappingComparison.initialAdjoinOrderHom, ht, h0]
    · simp [coneContractionHom, CoherentNerveMappingComparison.initialAdjoinHom,
        CoherentNerveMappingComparison.initialAdjoinOrderHom, ht, h0]

lemma underSliceContraction_comp_toEdgeSourceFiber (Q : SSet.{u}) (x : Q _⦋0⦌) :
    underSliceContraction Q x ≫ underSliceToEdgeSourceFiber Q x =
      ((Δ[1] : SSet.{u}) ◁ underSliceToEdgeSourceFiber Q x) ≫ edgeSourceFiberContraction Q x := by
  apply pullback.hom_ext
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberContraction]
    rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    have hrhs : ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}) ◁ underSliceToEdgeSourceFiber Q x) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x) =
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (underSlice Q x)).inv ≫
        (minDeltaOne ▷ underSlice Q x) ≫ underSliceConeCollapsePrism Q x := by
      rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
        ← Category.assoc ((Δ[1] ⊗ Δ[1]) ◁ underSliceToEdgeSourceFiber Q x),
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_natural_left]
      dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberToHom]
      rw [pullback.lift_snd, MonoidalClosed.uncurry_curry]
    change ((Δ[1] : SSet.{u}) ◁ underSliceContraction Q x) ≫ underSliceConeCollapsePrism Q x =
      ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}) ◁ underSliceToEdgeSourceFiber Q x) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)
    rw [hrhs]
    apply NatTrans.ext; funext U; rcases U with ⟨m⟩
    apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨s, t, u⟩
    change (underSliceSimplexToCone Q x (underSliceContractionApp Q x t u)).app (op m)
        ((leftConeCollapseMap m.len).app (op m) (s, SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
      (underSliceSimplexToCone Q x u).app (op m)
        ((leftConeCollapseMap m.len).app (op m)
          (minDeltaOne.app (op m) (s, t), SSet.stdSimplex.objEquiv.symm (𝟙 m)))
    rw [underSliceSimplexToCone_contractionApp]
    change (underSliceSimplexToCone Q x u).app (op m)
        ((SSet.stdSimplex.map (coneContractionHom t)).app (op m)
          ((leftConeCollapseMap m.len).app (op m) (s, SSet.stdSimplex.objEquiv.symm (𝟙 m)))) =
      (underSliceSimplexToCone Q x u).app (op m)
        ((leftConeCollapseMap m.len).app (op m)
          (minDeltaOne.app (op m) (s, t), SSet.stdSimplex.objEquiv.symm (𝟙 m)))
    congr 1
    apply SSet.stdSimplex.ext; intro i
    change (coneContractionHom t).toOrderHom
        (if SSet.stdSimplex.asOrderHom s i = 0 then (0 : Fin (m.len + 2)) else i.succ) =
      if min (SSet.stdSimplex.asOrderHom s i) (SSet.stdSimplex.asOrderHom t i) = 0 then
        (0 : Fin (m.len + 2))
      else i.succ
    have ha : SSet.stdSimplex.asOrderHom s i = 0 ∨ SSet.stdSimplex.asOrderHom s i = 1 := by
      generalize SSet.stdSimplex.asOrderHom s i = a; fin_cases a <;> simp
    have hb : SSet.stdSimplex.asOrderHom t i = 0 ∨ SSet.stdSimplex.asOrderHom t i = 1 := by
      generalize SSet.stdSimplex.asOrderHom t i = b; fin_cases b <;> simp
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [coneContractionHom, ha, hb]

lemma underSliceContraction_zero (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (SSet.stdSimplex.δ (1 : Fin 2) ▷ underSlice Q x) ≫ underSliceContraction Q x =
      SSet.const (underSliceBasepoint Q x) := by
  apply NatTrans.ext; funext U; rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro z
  apply underSliceSimplexToCone_injective Q x
  change underSliceSimplexToCone Q x
      (underSliceContractionApp Q x ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1) z.2) =
    underSliceSimplexToCone Q x
      ((underSlice Q x).map (SimplexCategory.const m ⦋0⦌ 0).op (underSliceBasepoint Q x))
  rw [underSliceSimplexToCone_contractionApp, underSliceSimplexToCone_map' Q x,
    underSliceBasepoint, underSliceSimplexToCone_ofCone]
  have hconst : SSet.stdSimplex.map (coneContractionHom ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1)) =
      toDeltaZero (Δ[m.len + 1] : SSet.{u}) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ 0) := by
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w
    apply SSet.stdSimplex.ext; intro i
    have h0 : ∀ k : Fin (m.len + 1),
        SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1) k = 0 := by
      intro k
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv z.1).toOrderHom k) = 0
      generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom k = j; fin_cases j; rfl
    change (coneContractionHom ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1)).toOrderHom
      (SSet.stdSimplex.asOrderHom w i) = 0
    generalize SSet.stdSimplex.asOrderHom w i = j
    refine Fin.cases rfl (fun k ↦ ?_) j
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1) k = 0
      then (0 : Fin (m.len + 2)) else k.succ) = 0
    rw [h0 k]; rfl
  rw [hconst, Category.assoc, underSliceSimplexToCone_vertex0']
  apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w; rfl

lemma underSliceContraction_one (Q : SSet.{u}) (x : Q _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (underSlice Q x)) ≫
      underSliceContraction Q x = 𝟙 (underSlice Q x) := by
  apply NatTrans.ext; funext U; rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro u
  apply underSliceSimplexToCone_injective Q x
  change underSliceSimplexToCone Q x
      (underSliceContractionApp Q x
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex1) u) =
    underSliceSimplexToCone Q x u
  rw [underSliceSimplexToCone_contractionApp]
  have hid : coneContractionHom
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op stdSimplex1Vertex1) = 𝟙 ⦋m.len + 1⦌ := by
    ext j
    refine Fin.cases rfl (fun k ↦ ?_) j
    rfl
  have hmap : SSet.stdSimplex.map (𝟙 ⦋m.len + 1⦌) = 𝟙 (Δ[m.len + 1] : SSet.{u}) :=
    SSet.stdSimplex.map_id ⦋m.len + 1⦌
  rw [hid, hmap, Category.id_comp]

lemma edgeSourceFiberContraction_zero (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (SSet.stdSimplex.δ (1 : Fin 2) ▷ edgeSourceFiber Q x) ≫ edgeSourceFiberContraction Q x =
      SSet.const (edgeSourceFiberBasepoint Q x) := by
  apply pullback.hom_ext
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · dsimp only [edgeSourceFiberContraction]
    rw [Category.assoc, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨s, t, e⟩
    have ht0 : minDeltaOne.app U (s, (SSet.stdSimplex.δ (1 : Fin 2)).app U t) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i
      change min (SSet.stdSimplex.asOrderHom s i)
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom i)) = 0
      generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = j; fin_cases j
      exact min_eq_right (Fin.zero_le _)
    let te : ((Δ[0] : SSet.{u}) ⊗ edgeSourceFiber Q x).obj U := (t, e)
    change (MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)).app U
        (minDeltaOne.app U (s, (SSet.stdSimplex.δ (1 : Fin 2)).app U t), e) =
      (MonoidalClosed.uncurry (SSet.const (edgeSourceFiberBasepoint Q x) ≫
        pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q))).app U
          (s, te)
    rw [ht0]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (pullback.condition (f := endpointVertex Q x) (g := internalHomEdgeEval₀ Q)) U) e
    have hconst : (MonoidalClosed.uncurry (SSet.const (edgeSourceFiberBasepoint Q x) ≫
        pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q))).app U
          (s, te) =
        Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x := by
      have hbp : SSet.const (X := (Δ[0] : SSet.{u}) ⊗ edgeSourceFiber Q x)
            (edgeSourceFiberBasepoint Q x) ≫
          pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q) =
          MonoidalClosed.curry (SSet.const x) := by
        have h1 : SSet.yonedaEquiv.symm (edgeSourceFiberBasepoint Q x) ≫
            pullback.snd (endpointVertex Q x) (internalHomEdgeEval₀ Q) =
            MonoidalClosed.curry (SSet.const x) := by
          have : SSet.yonedaEquiv.symm (edgeSourceFiberBasepoint Q x) =
              pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x))
                (by apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w; rfl) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            change (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x)) _).app
                (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) =
              (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x)) _).app
                (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
            congr 1
            apply SSet.stdSimplex.ext; intro i
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [this, pullback.lift_snd]
        have h2 : SSet.const (X := (Δ[0] : SSet.{u}) ⊗ edgeSourceFiber Q x)
              (edgeSourceFiberBasepoint Q x) =
            toDeltaZero _ ≫ SSet.yonedaEquiv.symm (edgeSourceFiberBasepoint Q x) := by
          apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w
          change (edgeSourceFiber Q x).map (SimplexCategory.const V.unop ⦋0⦌ 0).op
              (edgeSourceFiberBasepoint Q x) =
            (edgeSourceFiber Q x).map
              (SSet.stdSimplex.objEquiv ((toDeltaZero _).app V w)).op
              (edgeSourceFiberBasepoint Q x)
          congr 2
        rw [h2, Category.assoc, h1]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro w; rfl
      rw [hbp, MonoidalClosed.uncurry_curry]; rfl
    rw [hconst]
    exact hcond.symm

lemma edgeSourceFiberContraction_one (Q : SSet.{u}) (x : Q _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (edgeSourceFiber Q x)) ≫
      edgeSourceFiberContraction Q x = 𝟙 (edgeSourceFiber Q x) := by
  apply pullback.hom_ext
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · dsimp only [edgeSourceFiberContraction]
    rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨s, e⟩
    have hmin : minDeltaOne.app U
        (s, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) =
        s := by
      apply SSet.stdSimplex.ext; intro i
      change min (SSet.stdSimplex.asOrderHom s i) (1 : Fin 2) = SSet.stdSimplex.asOrderHom s i
      exact min_eq_left (Fin.le_last _)
    have hlhs : ((Δ[1] : SSet.{u}) ◁
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (edgeSourceFiber Q x)) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)).app U (s, e) =
      (MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)).app U
        (minDeltaOne.app U
          (s, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1),
          e) := rfl
    rw [hlhs, hmin]
    rfl

lemma underSliceBasepoint_map_toEdgeSourceFiber (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (underSliceToEdgeSourceFiber Q x).app (op ⦋0⦌) (underSliceBasepoint Q x) =
      edgeSourceFiberBasepoint Q x := by
  have h0 := congrArg (fun φ ↦ φ.app (op ⦋0⦌)
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌), underSliceBasepoint Q x))
    (show (SSet.stdSimplex.δ (1 : Fin 2) ▷ underSlice Q x) ≫
        underSliceContraction Q x ≫ underSliceToEdgeSourceFiber Q x =
        SSet.const (edgeSourceFiberBasepoint Q x) by
      rw [underSliceContraction_comp_toEdgeSourceFiber, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc,
        edgeSourceFiberContraction_zero, SSet.comp_const])
  have h1 := congrArg (fun φ ↦ φ.app (op ⦋0⦌)
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌), underSliceBasepoint Q x))
    (show (SSet.stdSimplex.δ (1 : Fin 2) ▷ underSlice Q x) ≫
        underSliceContraction Q x ≫ underSliceToEdgeSourceFiber Q x =
        SSet.const ((underSliceToEdgeSourceFiber Q x).app (op ⦋0⦌) (underSliceBasepoint Q x)) by
      rw [← Category.assoc, underSliceContraction_zero, SSet.const_comp])
  simpa [SSet.const] using h1.symm.trans h0

/-- Fiberwise retraction `Ψ : edgeSourceFiber Q x ⟶ underSlice Q x` over `Q` with
`underSliceToEdgeSourceFiber Q x ≫ Ψ = 𝟙` and fiberwise homotopy `K` from
`Ψ ≫ underSliceToEdgeSourceFiber Q x` to `𝟙`. -/
lemma exists_underSliceRetraction_and_homotopy
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    ∃ (Ψ : edgeSourceFiber Q x ⟶ underSlice Q x)
      (K : (Δ[1] : SSet.{u}) ⊗ edgeSourceFiber Q x ⟶ edgeSourceFiber Q x),
      Ψ ≫ underSliceProjection Q x = edgeSourceFiberTarget Q x ∧
      underSliceToEdgeSourceFiber Q x ≫ Ψ = 𝟙 (underSlice Q x) ∧
      K ≫ edgeSourceFiberTarget Q x =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (edgeSourceFiber Q x) ≫
          edgeSourceFiberTarget Q x ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
          (𝟙 (edgeSourceFiber Q x)) ≫ K =
        Ψ ≫ underSliceToEdgeSourceFiber Q x ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 (edgeSourceFiber Q x)) ≫ K =
        𝟙 (edgeSourceFiber Q x) := by
  let Φ := underSliceToEdgeSourceFiber Q x
  let i0 : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i0 Φ
  have hsq12_inl : sq₁₂.inl ≫ sq₁₂.ι = ((Δ[1] : SSet.{u}) ◁ Φ) := sq₁₂.inl_ι
  have hsq12_inr : sq₁₂.inr ≫ sq₁₂.ι = (i0 ▷ edgeSourceFiber Q x) := sq₁₂.inr_ι
  have hsq₁₂_la : leftAnodyneExtensions sq₁₂.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq₁₂ deltaOne_mem_leftAnodyneExtensions
  have hcompat₁ : (i0 ▷ underSlice Q x) ≫ underSliceContraction Q x =
      ((Δ[0] : SSet.{u}) ◁ Φ) ≫ SSet.const (underSliceBasepoint Q x) := by
    rw [underSliceContraction_zero, SSet.comp_const]
  let top₁ : sq₁₂.pt ⟶ underSlice Q x :=
    sq₁₂.isPushout.desc (underSliceContraction Q x) (SSet.const (underSliceBasepoint Q x))
      hcompat₁
  let bot₁ : (Δ[1] : SSet.{u}) ⊗ edgeSourceFiber Q x ⟶ Q :=
    edgeSourceFiberContraction Q x ≫ edgeSourceFiberTarget Q x
  have hcomm₁ : CommSq top₁ sq₁₂.ι (underSliceProjection Q x) bot₁ := ⟨by
    apply sq₁₂.isPushout.hom_ext
    · rw [← Category.assoc, sq₁₂.isPushout.inl_desc, ← Category.assoc, hsq12_inl]
      dsimp only [bot₁]
      rw [← underSliceToEdgeSourceFiber_target Q x, ← Category.assoc,
        underSliceContraction_comp_toEdgeSourceFiber Q x, Category.assoc]
    · rw [← Category.assoc, sq₁₂.isPushout.inr_desc, ← Category.assoc, hsq12_inr,
        SSet.const_comp]
      dsimp only [bot₁]
      rw [← Category.assoc, edgeSourceFiberContraction_zero, SSet.const_comp]
      have hbp : (underSliceProjection Q x).app (op ⦋0⦌) (underSliceBasepoint Q x) =
          (edgeSourceFiberTarget Q x).app (op ⦋0⦌) (edgeSourceFiberBasepoint Q x) := by
        rw [← underSliceBasepoint_map_toEdgeSourceFiber Q x]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (underSliceToEdgeSourceFiber_target Q x) (op ⦋0⦌))
          (underSliceBasepoint Q x)).symm
      rw [hbp]⟩
  have : HasLiftingProperty sq₁₂.ι (underSliceProjection Q x) :=
    leftAnodyneExtensions_hasLiftingProperty hsq₁₂_la
  obtain ⟨⟨hl₁⟩⟩ := HasLiftingProperty.sq_hasLift hcomm₁
  let L : (Δ[1] : SSet.{u}) ⊗ edgeSourceFiber Q x ⟶ underSlice Q x := hl₁.l
  have hL_zero : (i0 ▷ edgeSourceFiber Q x) ≫ L = SSet.const (underSliceBasepoint Q x) := by
    rw [← hsq12_inr, Category.assoc, hl₁.fac_left, sq₁₂.isPushout.inr_desc]
  have hL_U : ((Δ[1] : SSet.{u}) ◁ Φ) ≫ L = underSliceContraction Q x := by
    rw [← hsq12_inl, Category.assoc, hl₁.fac_left, sq₁₂.isPushout.inl_desc]
  have hL_proj : L ≫ underSliceProjection Q x = bot₁ := hl₁.fac_right
  let inc1 (Z : SSet.{u}) : Z ⟶ (Δ[1] : SSet.{u}) ⊗ Z :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Z)
  let Ψ : edgeSourceFiber Q x ⟶ underSlice Q x := inc1 (edgeSourceFiber Q x) ≫ L
  have hΨ_proj : Ψ ≫ underSliceProjection Q x = edgeSourceFiberTarget Q x := by
    dsimp only [Ψ]
    rw [Category.assoc, hL_proj]
    dsimp only [bot₁, inc1]
    rw [← Category.assoc, edgeSourceFiberContraction_one, Category.id_comp]
  have hΦΨ : Φ ≫ Ψ = 𝟙 (underSlice Q x) := by
    dsimp only [Ψ, inc1]
    have hinc : Φ ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 (edgeSourceFiber Q x)) =
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (underSlice Q x)) ≫
          ((Δ[1] : SSet.{u}) ◁ Φ) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp
    rw [← Category.assoc, hinc, Category.assoc, hL_U, underSliceContraction_one]
  let E := edgeSourceFiber Q x
  let j : (∂Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[1] : SSet.{u}) ⊗ E := (SSet.boundary.{u} 1).ι ▷ E
  have : Mono j := by
    constructor
    intro Z f g h
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
      simp only [j, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] at h1
      exact (cancel_mono (SSet.boundary.{u} 1).ι).1 h1
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h
      simpa only [j, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] using h2
  let sq₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i0 j
  have hsq2_inl : sq₂.inl ≫ sq₂.ι = ((Δ[1] : SSet.{u}) ◁ j) := sq₂.inl_ι
  have hsq2_inr : sq₂.inr ≫ sq₂.ι = (i0 ▷ ((Δ[1] : SSet.{u}) ⊗ E)) := sq₂.inr_ι
  have hsq₂_la : leftAnodyneExtensions sq₂.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq₂ deltaOne_mem_leftAnodyneExtensions
  let side : (Δ[1] : SSet.{u}) ⊗ ((∂Δ[1] : SSet.{u}) ⊗ E) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun z ↦
        if SSet.stdSimplex.asOrderHom z.2.1.val 0 = 0 then
          (L ≫ Φ).app U (z.1, z.2.2)
        else
          (edgeSourceFiberContraction Q x).app U (z.1, z.2.2)
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hconst : SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map f z.2.1).val) 0 =
            SSet.stdSimplex.asOrderHom z.2.1.val 0 :=
          boundaryOne_const_asOrderHom z.2.1 (f.unop.toOrderHom 0)
        change (if SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map f z.2.1).val) 0 = 0 then
            (L ≫ Φ).app V ((Δ[1] : SSet.{u}).map f z.1, E.map f z.2.2)
          else
            (edgeSourceFiberContraction Q x).app V ((Δ[1] : SSet.{u}).map f z.1, E.map f z.2.2)) =
          E.map f (if SSet.stdSimplex.asOrderHom z.2.1.val 0 = 0 then
            (L ≫ Φ).app U (z.1, z.2.2)
          else
            (edgeSourceFiberContraction Q x).app U (z.1, z.2.2))
        rw [hconst]
        let p : ((Δ[1] : SSet.{u}) ⊗ E).obj U := (z.1, z.2.2)
        split_ifs
        · exact NatTrans.naturality_apply (L ≫ Φ) f p
        · exact NatTrans.naturality_apply (edgeSourceFiberContraction Q x) f p }
  have hcompat₂ : (i0 ▷ ((∂Δ[1] : SSet.{u}) ⊗ E)) ≫ side =
      ((Δ[0] : SSet.{u}) ◁ j) ≫ SSet.const (edgeSourceFiberBasepoint Q x) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨t0, s1, e0⟩
    change (if SSet.stdSimplex.asOrderHom s1.val 0 = 0 then
        (L ≫ Φ).app U ((i0.app U t0), e0)
      else
        (edgeSourceFiberContraction Q x).app U ((i0.app U t0), e0)) =
      E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (edgeSourceFiberBasepoint Q x)
    let p0 : ((Δ[0] : SSet.{u}) ⊗ E).obj U := (t0, e0)
    split_ifs
    · have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hL_zero U) p0
      change Φ.app U (((i0 ▷ edgeSourceFiber Q x) ≫ L).app U p0) = _
      rw [h0]
      have hnat := NatTrans.naturality_apply Φ (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (underSliceBasepoint Q x)
      change Φ.app U ((underSlice Q x).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (underSliceBasepoint Q x)) = _
      rw [hnat, underSliceBasepoint_map_toEdgeSourceFiber Q x]
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (edgeSourceFiberContraction_zero Q x) U) p0
  let top₂ : sq₂.pt ⟶ E :=
    sq₂.isPushout.desc side (SSet.const (edgeSourceFiberBasepoint Q x)) hcompat₂
  let dropS : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ E) ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _)
  let bot₂ : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ E) ⟶ Q := dropS ≫ bot₁
  have hcomm₂ : CommSq top₂ sq₂.ι (edgeSourceFiberTarget Q x) bot₂ := ⟨by
    apply sq₂.isPushout.hom_ext
    · rw [← Category.assoc, sq₂.isPushout.inl_desc, ← Category.assoc, hsq2_inl]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change (edgeSourceFiberTarget Q x).app U
          (if SSet.stdSimplex.asOrderHom z.2.1.val 0 = 0 then
            (L ≫ Φ).app U (z.1, z.2.2)
          else
            (edgeSourceFiberContraction Q x).app U (z.1, z.2.2)) =
        bot₁.app U (z.1, z.2.2)
      let p : ((Δ[1] : SSet.{u}) ⊗ E).obj U := (z.1, z.2.2)
      split_ifs
      · have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (show L ≫ Φ ≫ edgeSourceFiberTarget Q x = bot₁ by
            rw [underSliceToEdgeSourceFiber_target Q x, hL_proj]) U) p
        exact h1
      · rfl
    · rw [← Category.assoc, sq₂.isPushout.inr_desc, ← Category.assoc, hsq2_inr,
        SSet.const_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let p0 : ((Δ[0] : SSet.{u}) ⊗ E).obj U := (z.1, z.2.2)
      have h0 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (show (i0 ▷ E) ≫ bot₁ =
          SSet.const ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) (edgeSourceFiberBasepoint Q x)) by
          dsimp only [bot₁]
          rw [← Category.assoc, edgeSourceFiberContraction_zero, SSet.const_comp]) U) p0
      exact h0.symm⟩
  have : HasLiftingProperty sq₂.ι (edgeSourceFiberTarget Q x) :=
    leftAnodyneExtensions_hasLiftingProperty hsq₂_la
  obtain ⟨⟨hl₂⟩⟩ := HasLiftingProperty.sq_hasLift hcomm₂
  let H : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ E) ⟶ E := hl₂.l
  let K : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := inc1 ((Δ[1] : SSet.{u}) ⊗ E) ≫ H
  refine ⟨Ψ, K, hΨ_proj, hΦΨ, ?_, ?_, ?_⟩
  · dsimp only [K]
    rw [Category.assoc, hl₂.fac_right]
    dsimp only [bot₂, bot₁, dropS, inc1]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (edgeSourceFiberContraction_one Q x) U) z.2
    exact congrArg ((edgeSourceFiberTarget Q x).app U) h1
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
    let s0 : (∂Δ[1] : SSet.{u}).obj U :=
      (SSet.boundary.ι (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)
    have hs0_val : s0.val = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    let q0 : ((Δ[1] : SSet.{u}) ⊗ ((∂Δ[1] : SSet.{u}) ⊗ E)).obj U :=
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, (s0, e))
    have hside := ConcreteCategory.congr_hom
      (NatTrans.congr_app (show ((Δ[1] : SSet.{u}) ◁ j) ≫ H = side by
        rw [← hsq2_inl, Category.assoc, hl₂.fac_left, sq₂.isPushout.inl_desc]) U)
      q0
    change H.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
          (s0.val, e)) =
      if SSet.stdSimplex.asOrderHom s0.val 0 = 0 then
        (L ≫ Φ).app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, e)
      else
        (edgeSourceFiberContraction Q x).app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, e)
      at hside
    rw [hs0_val] at hside
    have h0' : SSet.stdSimplex.asOrderHom
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) 0 = 0 :=
      rfl
    simp only [h0', ↓reduceIte] at hside
    exact hside
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
    let s1 : (∂Δ[1] : SSet.{u}).obj U :=
      (SSet.boundary.ι (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)
    have hs1_val : s1.val = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    let q1 : ((Δ[1] : SSet.{u}) ⊗ ((∂Δ[1] : SSet.{u}) ⊗ E)).obj U :=
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, (s1, e))
    have hside := ConcreteCategory.congr_hom
      (NatTrans.congr_app (show ((Δ[1] : SSet.{u}) ◁ j) ≫ H = side by
        rw [← hsq2_inl, Category.assoc, hl₂.fac_left, sq₂.isPushout.inl_desc]) U)
      q1
    change H.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
          (s1.val, e)) =
      if SSet.stdSimplex.asOrderHom s1.val 0 = 0 then
        (L ≫ Φ).app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, e)
      else (edgeSourceFiberContraction Q x).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, e)
      at hside
    rw [hs1_val] at hside
    have h1' : SSet.stdSimplex.asOrderHom
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) 0 ≠ 0 := by
      change (1 : Fin 2) ≠ 0
      decide
    simp only [h1', ↓reduceIte] at hside
    exact hside.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (edgeSourceFiberContraction_one Q x) U) e)

/-- The left mapping space `leftMappingSpace Q x y` packaged as an object of `SSet.QCat`. -/
def leftMappingSpaceQCat (Q : SSet.{u}) [SSet.Quasicategory Q] (x y : Q _⦋0⦌) :
    SSet.QCat.{u} :=
  ⟨leftMappingSpace Q x y, inferInstance⟩

/-- The functorial map on left mapping spaces in `SSet.QCat`. -/
def leftMappingSpaceQCatMap {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (x y : X.obj _⦋0⦌) :
    @leftMappingSpaceQCat X.obj X.property x y ⟶
      @leftMappingSpaceQCat Y.obj Y.property (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y) :=
  ObjectProperty.homMk (leftMappingSpaceMap F.hom x y)

/-- The cone-collapse comparison map `leftMappingSpace Q x y ⟶ endpointFiber Q x y` in `QCat`. -/
def leftMappingSpaceToEndpointFiberQCat (Q : SSet.{u}) [SSet.Quasicategory Q]
    (x y : Q _⦋0⦌) (hQ : SSet.Quasicategory (endpointFiber Q x y)) :
    leftMappingSpaceQCat Q x y ⟶ endpointFiberQCat Q x y hQ :=
  ObjectProperty.homMk (leftMappingSpaceToEndpointFiber Q x y)

/-- Inclusion of `endpointFiber Q x y` into `edgeSourceFiber Q x`. -/
private def endpointFiberToEdgeSourceFiber (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    endpointFiber Q x y ⟶ edgeSourceFiber Q x :=
  pullback.lift
    (toDeltaZero (endpointFiber Q x y))
    (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
    (by
      have hcond := congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
        (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
      simp only [Category.assoc, endpointPoint, endpointEvaluation,
        CartesianMonoidalCategory.lift_fst] at hcond
      have hu := congrArg MonoidalClosed.uncurry hcond
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
      unfold MonoidalClosed.curry' at hu
      rw [MonoidalClosed.uncurry_curry] at hu
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
      have hpt := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, e)) hu
      have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      refine hpt.trans ?_
      change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U),
            (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e) = _
      rw [h1]; rfl)

private lemma endpointFiberToEdgeSourceFiber_target (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    endpointFiberToEdgeSourceFiber Q x y ≫ edgeSourceFiberTarget Q x =
      toDeltaZero (endpointFiber Q x y) ≫ endpointVertex Q y := by
  dsimp only [endpointFiberToEdgeSourceFiber, edgeSourceFiberTarget, edgeSourceFiberToHom]
  rw [← Category.assoc, pullback.lift_snd]
  have hcond := congrArg (· ≫ CartesianMonoidalCategory.snd _ _)
    (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
  simp only [Category.assoc, endpointPoint, endpointEvaluation,
    CartesianMonoidalCategory.lift_snd] at hcond
  have hu := congrArg MonoidalClosed.uncurry hcond
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
  unfold MonoidalClosed.curry' at hu
  rw [MonoidalClosed.uncurry_curry] at hu
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
  have hpt := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, e)) hu
  have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
    apply SSet.stdSimplex.ext; intro i; rfl
  refine (Eq.trans ?_ hpt.symm)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U),
        (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e)
  rw [h1]

private def liftToEndpointFiber {Z Q : SSet.{u}} {x y : Q _⦋0⦌}
    (φ : Z ⟶ edgeSourceFiber Q x)
    (hφ : φ ≫ edgeSourceFiberTarget Q x = toDeltaZero Z ≫ endpointVertex Q y) :
    Z ⟶ endpointFiber Q x y :=
  pullback.lift
    (CartesianMonoidalCategory.toUnit Z)
    (φ ≫ edgeSourceFiberToHom Q x)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_fst]
        apply MonoidalClosed.uncurry_injective
        rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U z.1 =
            (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
          apply SSet.stdSimplex.ext; intro i
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        change (endpointVertex Q x).app U z.1 =
          ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
            ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1,
              (edgeSourceFiberToHom Q x).app U (φ.app U z.2))
        rw [h1]
        have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (pullback.condition (f := endpointVertex Q x) (g := internalHomEdgeEval₀ Q)) U)
          (φ.app U z.2)
        have hz1 : z.1 = (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₀ Q)).app U
            (φ.app U z.2) := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hz1]
        exact hcond
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U z.1 =
            (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
          apply SSet.stdSimplex.ext; intro i
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 1
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        change (endpointVertex Q y).app U z.1 =
          ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
            ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1,
              (edgeSourceFiberToHom Q x).app U (φ.app U z.2))
        rw [h1]
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app hφ U) z.2
        have hz1 : z.1 = (toDeltaZero Z).app U z.2 := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hz1]
        exact hcond.symm)

/-- The cone-collapse comparison `leftMappingSpace Q x y ⟶ endpointFiber Q x y` is a
bicategorical equivalence for every quasicategory `Q` and vertices `x, y`. -/
theorem leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x y : Q _⦋0⦌)
    (hQ : SSet.Quasicategory (endpointFiber Q x y)) :
    IsBicategoricalEquivalence (leftMappingSpaceToEndpointFiberQCat Q x y hQ) := by
  obtain ⟨Ψ, K, hΨ_proj, hΦΨ, hK_proj, hK_0, hK_1⟩ :=
    exists_underSliceRetraction_and_homotopy Q x
  let ψ : endpointFiber Q x y ⟶ leftMappingSpace Q x y :=
    pullback.lift
      (endpointFiberToEdgeSourceFiber Q x y ≫ Ψ)
      (toDeltaZero (endpointFiber Q x y))
      (by
        rw [Category.assoc, hΨ_proj, endpointFiberToEdgeSourceFiber_target Q x y])
  have hcomp_id : leftMappingSpaceToEndpointFiber Q x y ≫ ψ = 𝟙 (leftMappingSpace Q x y) := by
    apply pullback.hom_ext
    · dsimp only [ψ]
      rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      have hinc : leftMappingSpaceToEndpointFiber Q x y ≫ endpointFiberToEdgeSourceFiber Q x y =
          leftMappingSpaceToUnderSlice Q x y ≫ underSliceToEdgeSourceFiber Q x := by
        apply pullback.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        · dsimp only [leftMappingSpaceToEndpointFiber, endpointFiberToEdgeSourceFiber,
            underSliceToEdgeSourceFiber]
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
            pullback.lift_snd]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_curry]
      rw [← Category.assoc, hinc, Category.assoc, hΦΨ, Category.comp_id]
      rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  let Ky : (Δ[1] : SSet.{u}) ⊗ endpointFiber Q x y ⟶ endpointFiber Q x y :=
    liftToEndpointFiber
      (((Δ[1] : SSet.{u}) ◁ endpointFiberToEdgeSourceFiber Q x y) ≫ K)
      (by
        rw [Category.assoc, hK_proj, ← Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
          endpointFiberToEdgeSourceFiber_target Q x y]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl)
  let EF := endpointFiber Q x y
  let H : EF ⊗ (Δ[1] : SSet.{u}) ⟶ EF := (β_ EF (Δ[1] : SSet.{u})).hom ≫ Ky
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom EF).obj EF := MonoidalClosed.curry H
  have hedge_eval : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom EF).obj EF)).symm (edgeMap.app (op ⦋0⦌) v)) =
        (MonoidalCategory.rightUnitor EF).inv ≫
          (EF ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v) ≫ H := by
    intro v
    rw [unitHomEquiv_symm_natural]
    dsimp only [edgeMap]
    rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let fSSet : leftMappingSpace Q x y ⟶ EF := leftMappingSpaceToEndpointFiber Q x y
  let eHom : SSet.Edge
      (SSet.unitHomEquiv ((ihom EF).obj EF) (MonoidalClosed.curry' (ψ ≫ fSSet)))
      (SSet.unitHomEquiv ((ihom EF).obj EF) (MonoidalClosed.curry' (𝟙 EF))) :=
    SSet.Edge.mk (SSet.yonedaEquiv edgeMap)
      (by
        apply (SSet.unitHomEquiv ((ihom EF).obj EF)).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry'_injective
        rw [MonoidalClosed.uncurry'_curry']
        have h0 : ((ihom EF).obj EF).δ 1 (SSet.yonedaEquiv edgeMap) =
            edgeMap.app (op ⦋0⦌) stdSimplex1Vertex0 := by
          have hs : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
            apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
          rw [hs]
          exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm.trans (by simp [SSet.yonedaEquiv])
        rw [h0, hedge_eval]
        apply pullback.hom_ext
        · exact Subsingleton.elim _ _
        · dsimp only [H, Ky, liftToEndpointFiber, fSSet, leftMappingSpaceToEndpointFiber, ψ]
          simp only [Category.assoc, pullback.lift_snd]
          have hlift : (MonoidalCategory.rightUnitor EF).inv ≫
              (EF ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0) ≫
              (β_ EF (Δ[1] : SSet.{u})).hom ≫
              ((Δ[1] : SSet.{u}) ◁ endpointFiberToEdgeSourceFiber Q x y) =
              endpointFiberToEdgeSourceFiber Q x y ≫
                CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
                  (𝟙 (edgeSourceFiber Q x)) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
              apply SSet.stdSimplex.ext; intro i; rfl
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e; rfl
          have hcomp : (MonoidalCategory.rightUnitor EF).inv ≫
              (EF ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0) ≫
              (β_ EF (Δ[1] : SSet.{u})).hom ≫
              ((Δ[1] : SSet.{u}) ◁ endpointFiberToEdgeSourceFiber Q x y) ≫
              K ≫ edgeSourceFiberToHom Q x =
              endpointFiberToEdgeSourceFiber Q x y ≫
                (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
                  (𝟙 (edgeSourceFiber Q x)) ≫ K) ≫ edgeSourceFiberToHom Q x := by
            simpa only [Category.assoc] using congrArg (· ≫ K ≫ edgeSourceFiberToHom Q x) hlift
          rw [hcomp, hK_0]
          simp only [Category.assoc]
          dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberToHom]
          rw [pullback.lift_snd]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_curry, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
          dsimp only [leftMappingSpaceToUnderSlice]
          rw [pullback.lift_fst])
      (by
        apply (SSet.unitHomEquiv ((ihom EF).obj EF)).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry'_injective
        rw [MonoidalClosed.uncurry'_curry']
        have h1 : ((ihom EF).obj EF).δ 0 (SSet.yonedaEquiv edgeMap) =
            edgeMap.app (op ⦋0⦌) stdSimplex1Vertex1 := by
          have hs : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
            apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
          rw [hs]
          exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm.trans (by simp [SSet.yonedaEquiv])
        rw [h1, hedge_eval]
        apply pullback.hom_ext
        · exact Subsingleton.elim _ _
        · dsimp only [H, Ky, liftToEndpointFiber]
          simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          have hlift : (MonoidalCategory.rightUnitor EF).inv ≫
              (EF ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1) ≫
              (β_ EF (Δ[1] : SSet.{u})).hom ≫
              ((Δ[1] : SSet.{u}) ◁ endpointFiberToEdgeSourceFiber Q x y) =
              endpointFiberToEdgeSourceFiber Q x y ≫
                CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
                  (𝟙 (edgeSourceFiber Q x)) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
              apply SSet.stdSimplex.ext; intro i; rfl
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e; rfl
          have hcomp : (MonoidalCategory.rightUnitor EF).inv ≫
              (EF ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1) ≫
              (β_ EF (Δ[1] : SSet.{u})).hom ≫
              ((Δ[1] : SSet.{u}) ◁ endpointFiberToEdgeSourceFiber Q x y) ≫
              K ≫ edgeSourceFiberToHom Q x =
              endpointFiberToEdgeSourceFiber Q x y ≫
                (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
                  (𝟙 (edgeSourceFiber Q x)) ≫ K) ≫ edgeSourceFiberToHom Q x := by
            simpa only [Category.assoc] using congrArg (· ≫ K ≫ edgeSourceFiberToHom Q x) hlift
          rw [hcomp, hK_1, Category.id_comp]
          dsimp only [endpointFiberToEdgeSourceFiber, edgeSourceFiberToHom]
          exact pullback.lift_snd _ _ _)
  let QA : SSet.QCat.{u} := leftMappingSpaceQCat Q x y
  let QB : SSet.QCat.{u} := endpointFiberQCat Q x y hQ
  let f : QA ⟶ QB := leftMappingSpaceToEndpointFiberQCat Q x y hQ
  let g : QB ⟶ QA := ObjectProperty.homMk ψ
  let : Category (QA ⟶ QA) := SSet.QCat.bicategory.homCategory QA QA
  let : Category (QB ⟶ QB) := SSet.QCat.bicategory.homCategory QB QB
  have hfg : f ≫ g = 𝟙 QA := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hcomp_id
  let unit : 𝟙 QA ≅ f ≫ g := eqToIso hfg.symm
  let counit : g ≫ f ≅ 𝟙 QB :=
    twoIsoOfInternalHomPointwiseEquivalence (K := QB) (Q := QB) (f := g ≫ f) (g := 𝟙 QB) eHom
      (fun z ↦ by
        have heq := endpointFiber_edges_are_equivalences Q x y
          (internalHomEdgeApp (K := QB) (Q := QB) (f := g ≫ f) (g := 𝟙 QB) eHom z).edge
        exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' _) (SSet.Edge.mk'_edge _).symm heq)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- Under `EndpointFiberLocalEquivalenceInput F hX hY`, the induced map on left mapping spaces
`leftMappingSpaceQCatMap F x y` is a bicategorical equivalence. -/
theorem leftMappingSpaceQCatMap_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    (x y : X.obj _⦋0⦌) :
    IsBicategoricalEquivalence (leftMappingSpaceQCatMap F x y) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have hX_eq : IsBicategoricalEquivalence
      (leftMappingSpaceToEndpointFiberQCat X.obj x y (hX x y)) :=
    leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence X.obj x y (hX x y)
  have hY_eq : IsBicategoricalEquivalence
      (leftMappingSpaceToEndpointFiberQCat Y.obj
        (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
        (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) :=
    leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence Y.obj
      (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
      (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))
  have hcomp : IsBicategoricalEquivalence
      (leftMappingSpaceQCatMap F x y ≫
        leftMappingSpaceToEndpointFiberQCat Y.obj
          (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
          (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) := by
    have hnat : leftMappingSpaceQCatMap F x y ≫
        leftMappingSpaceToEndpointFiberQCat Y.obj
          (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
          (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) =
        leftMappingSpaceToEndpointFiberQCat X.obj x y (hX x y) ≫
          endpointFiberQCatMap F x y (hX x y)
            (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact leftMappingSpaceToEndpointFiber_naturality F.hom x y
    rw [hnat]
    exact IsBicategoricalEquivalence.comp hX_eq (hlocal x y)
  exact IsBicategoricalEquivalence.of_comp_right hY_eq hcomp

/-- Relative homotopy lifting in every dimension `k : ℕ` for `leftMappingSpaceQCatMap F x y`. -/
theorem leftMappingSpaceQCatMap_relativeHomotopyLift
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    (x y : X.obj _⦋0⦌) (k : ℕ) :
    RelativeHomotopyLiftAt (leftMappingSpaceQCatMap F x y) k :=
  relativeHomotopyLift_of_isBicategoricalEquivalence _
    (leftMappingSpaceQCatMap_isBicategoricalEquivalence F hX hY hlocal x y) k

/-! ## Section 4: Uniform inductive pinching for `RelativeHomotopyLiftAt F (n + 2)` -/

/-- Fill an inner horn `Λ[n + 2, i]` in a quasicategory from a compatible family of faces. -/
private lemma fillInnerHorn' {Q : SSet.{u}} [SSet.Quasicategory Q]
    {n : ℕ} (i : Fin (n + 3)) (hi0 : 0 < i) (hin : i < Fin.last (n + 2))
    (f : ∀ j : Fin (n + 3), j ≠ i → ((Δ[n + 1] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k hk) :
    ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ Q,
      ∀ (j : Fin (n + 3)) (hj : j ≠ i), SSet.stdSimplex.δ j ≫ σ = f j hj := by
  have hcompat : SSet.horn.IsCompatible f := fun j k hj hk hjk ↦ hf j k hj hk hjk
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling hi0 hin hcompat.desc
  refine ⟨σ, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι_assoc i j hj, ← hσ, hcompat.ι_desc]

/-- Fill an inner horn `Λ[n + 2, i]` against an inner fibration `p : E ⟶ B`. -/
private lemma fillInnerHornOver {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    {n : ℕ} (i : Fin (n + 3)) (hi0 : 0 < i) (hin : i < Fin.last (n + 2))
    (f : ∀ j : Fin (n + 3), j ≠ i → ((Δ[n + 1] : SSet.{u}) ⟶ E))
    (hf : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k hk)
    (b : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hb : ∀ (j : Fin (n + 3)) (hj : j ≠ i), f j hj ≫ p = SSet.stdSimplex.δ j ≫ b) :
    ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ E,
      σ ≫ p = b ∧
      ∀ (j : Fin (n + 3)) (hj : j ≠ i), SSet.stdSimplex.δ j ≫ σ = f j hj := by
  have hcompat : SSet.horn.IsCompatible f := fun j k hj hk hjk ↦ hf j k hj hk hjk
  have hsq : CommSq hcompat.desc (SSet.horn (n + 2) i).ι p b := ⟨by
    apply SSet.horn.hom_ext
    intro j hj
    have h := hb j hj
    rw [← hcompat.ι_desc j hj, Category.assoc] at h
    rw [← SSet.horn.ι_ι i j hj, Category.assoc] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n + 1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))⟩
  have : HasLiftingProperty (SSet.horn (n + 2) i).ι p :=
    SSet.InnerFibration.mem (SSet.horn (n + 2) i).ι
      (SSet.horn_ι_mem_innerHornInclusions hi0 hin)
  refine ⟨hsq.lift, hsq.fac_right, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι_assoc i j hj, hsq.fac_left, hcompat.ι_desc]

/-- Factor a simplex morphism `α : m ⟶ ⦋n + 1⦌` missing `i` through `SimplexCategory.δ i`. -/
private def factorThroughDelta {m : SimplexCategory} {n : ℕ}
    (α : m ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ∉ Set.range α.toOrderHom) :
    m ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a ↦
      if h : α.toOrderHom a < i then
        (α.toOrderHom a).castPred (Fin.ne_last_of_lt h)
      else
        (α.toOrderHom a).pred (fun h0 ↦ by
          have hne : α.toOrderHom a ≠ i := fun heq ↦ hi ⟨a, heq⟩
          have hge : i ≤ α.toOrderHom a := not_lt.mp h
          have hlt : i < α.toOrderHom a := lt_of_le_of_ne hge hne.symm
          rw [h0] at hlt
          exact Fin.not_lt_zero i hlt),
     by
      intro a b hab
      have hα : (α.toOrderHom a).val ≤ (α.toOrderHom b).val := α.toOrderHom.monotone hab
      have hnea : α.toOrderHom a ≠ i := fun heq ↦ hi ⟨a, heq⟩
      have hneb : α.toOrderHom b ≠ i := fun heq ↦ hi ⟨b, heq⟩
      dsimp only
      split_ifs <;>
        simp only [Fin.le_def, Fin.coe_castPred, Fin.val_pred] at * <;>
        omega⟩

private lemma factorThroughDelta_comp_δ {m : SimplexCategory} {n : ℕ}
    (α : m ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ∉ Set.range α.toOrderHom) :
    factorThroughDelta α i hi ≫ SimplexCategory.δ i = α := by
  ext a
  have hne : α.toOrderHom a ≠ i := fun heq ↦ hi ⟨a, heq⟩
  change (i.succAbove ((factorThroughDelta α i hi).toOrderHom a)).val = (α.toOrderHom a).val
  dsimp only [factorThroughDelta, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt i _ (by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]
      exact h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc i _ (by
      have : i.val < (α.toOrderHom a).val := lt_of_le_of_ne (not_lt.mp h) (by
        intro heq; exact hne (Fin.ext heq.symm))
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]; omega)]
    simp only [Fin.val_succ, Fin.val_pred]
    have : i.val < (α.toOrderHom a).val := lt_of_le_of_ne (not_lt.mp h) (by
      intro heq; exact hne (Fin.ext heq.symm))
    omega

private lemma factorThroughDelta_unique {m : SimplexCategory} {n : ℕ}
    (α : m ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ∉ Set.range α.toOrderHom)
    (g : m ⟶ ⦋n⦌) (hg : g ≫ SimplexCategory.δ i = α) :
    g = factorThroughDelta α i hi := by
  have hcomp : g ≫ SimplexCategory.δ i = factorThroughDelta α i hi ≫ SimplexCategory.δ i :=
    hg.trans (factorThroughDelta_comp_δ α i hi).symm
  ext a
  have ha := congrArg (fun f : m ⟶ ⦋n + 1⦌ ↦ f.toOrderHom a) hcomp
  exact congrArg Fin.val (Fin.succAbove_right_injective ha)

/-- Construct a morphism `∂Δ[1] ⟶ Q` from two vertices `p₀, p₁ : Δ[0] ⟶ Q`. -/
private def boundaryOneDesc {Q : SSet.{u}}
    (p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ Q) :
    (SSet.boundary.{u} 1 : SSet.{u}) ⟶ Q where
  app U := TypeCat.ofHom fun x ↦
    let c0 : (Δ[0] : SSet.{u}).obj U :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
    if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then p₁.app U c0 else p₀.app U c0
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro x
    have hconst : ∀ a : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv x.1).toOrderHom a =
          (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
      intro a
      have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom := x.2
      generalize hg : (SSet.stdSimplex.objEquiv x.1).toOrderHom = g at hns ⊢
      by_cases h0 : g 0 = 0
      · rw [h0]
        by_contra ha
        have ha1 : g a = 1 := by
          rcases Fin.eq_zero_or_eq_succ (g a) with h | ⟨b, hb⟩
          · exact absurd h ha
          · fin_cases b; exact hb
        apply hns; intro b; fin_cases b
        · exact ⟨0, h0⟩
        · exact ⟨a, ha1⟩
      · have h01 : g 0 = 1 := by
          rcases Fin.eq_zero_or_eq_succ (g 0) with h | ⟨b, hb⟩
          · exact absurd h h0
          · fin_cases b; exact hb
        rw [h01]
        exact le_antisymm (Fin.le_last _) (h01 ▸ g.monotone (Fin.zero_le a))
    have h0eq : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x.1)).toOrderHom 0 =
        (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := hconst (f.unop.toOrderHom 0)
    dsimp only [types_comp_apply]
    change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x.1)).toOrderHom 0 = 0
      then p₁.app V _ else p₀.app V _) =
      Q.map f (if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then p₁.app U _ else p₀.app U _)
    rw [h0eq]
    split_ifs
    · exact NatTrans.naturality_apply p₁ f
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    · exact NatTrans.naturality_apply p₀ f
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))

private lemma boundaryOneDesc_ι₀ {Q : SSet.{u}} (p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ Q) :
    SSet.boundary.ι (0 : Fin 2) ≫ boundaryOneDesc p₀ p₁ = p₀ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  change (if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)).toOrderHom 0 = 0
    then p₁.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    else p₀.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
    p₀.app U z
  have hval : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)).toOrderHom 0 =
      1 := by
    change (0 : Fin 2).succAbove ((SSet.stdSimplex.objEquiv z).toOrderHom 0) = 1
    have hz0 : (SSet.stdSimplex.objEquiv z).toOrderHom 0 = 0 := Fin.eq_zero _
    rw [hz0]; rfl
  rw [hval]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte]
  congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma boundaryOneDesc_ι₁ {Q : SSet.{u}} (p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ Q) :
    SSet.boundary.ι (1 : Fin 2) ≫ boundaryOneDesc p₀ p₁ = p₁ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  change (if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)).toOrderHom 0 = 0
    then p₁.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    else p₀.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
    p₁.app U z
  have hval : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)).toOrderHom 0 =
      0 := by
    change (1 : Fin 2).succAbove ((SSet.stdSimplex.objEquiv z).toOrderHom 0) = 0
    have hz0 : (SSet.stdSimplex.objEquiv z).toOrderHom 0 = 0 := Fin.eq_zero _
    rw [hz0]; rfl
  rw [hval]
  simp only [↓reduceIte]
  congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma boundaryDesc_indep {Q : SSet.{u}} {n : ℕ}
    (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k)
    {U : SimplexCategoryᵒᵖ} (α : U.unop ⟶ ⦋n + 2⦌)
    (i j : Fin (n + 3)) (hi : i ∉ Set.range α.toOrderHom) (hj : j ∉ Set.range α.toOrderHom) :
    (f i).app U (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α i hi)) =
      (f j).app U (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α j hj)) := by
  have hlt : ∀ (i j : Fin (n + 3)) (hi : i ∉ Set.range α.toOrderHom)
      (hj : j ∉ Set.range α.toOrderHom) (hij : i < j),
      (f i).app U (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α i hi)) =
        (f j).app U (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α j hj)) := by
    intro i j hi hj hij
    let gᵢ := factorThroughDelta α i hi
    let gⱼ := factorThroughDelta α j hj
    let jp : Fin (n + 2) := j.pred (Fin.ne_zero_of_lt hij)
    let ic : Fin (n + 2) := i.castPred (Fin.ne_last_of_lt hij)
    have hjp : jp ∉ Set.range gᵢ.toOrderHom := by
      rintro ⟨a, ha⟩
      have h1 := congrArg (fun φ : U.unop ⟶ ⦋n + 2⦌ ↦ φ.toOrderHom a)
        (factorThroughDelta_comp_δ α i hi)
      have h2 : i.succAbove jp = j := by
        rw [Fin.succAbove_of_le_castSucc i jp (by
          simp only [jp, Fin.le_def, Fin.val_castSucc, Fin.val_pred, Fin.lt_def] at hij ⊢; omega)]
        exact Fin.succ_pred j _
      exact hj ⟨a, (by rw [← h1]; change i.succAbove (gᵢ.toOrderHom a) = j; rw [ha, h2])⟩
    let h : U.unop ⟶ ⦋n⦌ := factorThroughDelta gᵢ jp hjp
    have hh1 : h ≫ SimplexCategory.δ jp = gᵢ := factorThroughDelta_comp_δ gᵢ jp hjp
    have hh2 : h ≫ SimplexCategory.δ ic = gⱼ := by
      apply factorThroughDelta_unique α j hj (h ≫ SimplexCategory.δ ic)
      rw [Category.assoc]
      have hδ : SimplexCategory.δ ic ≫ SimplexCategory.δ j =
          SimplexCategory.δ jp ≫ SimplexCategory.δ i := by
        ext a
        change (j.succAbove (ic.succAbove a)).val = (i.succAbove (jp.succAbove a)).val
        simp only [Fin.succAbove, ic, jp, Fin.lt_def, Fin.val_castSucc,
          Fin.coe_castPred, Fin.val_pred] at hij ⊢
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
      rw [hδ, ← Category.assoc, hh1, factorThroughDelta_comp_δ]
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (hf i j hij) U)
      (SSet.stdSimplex.objEquiv.symm h)
    change (f i).app U (SSet.stdSimplex.objEquiv.symm (h ≫ SimplexCategory.δ jp)) =
      (f j).app U (SSet.stdSimplex.objEquiv.symm (h ≫ SimplexCategory.δ ic)) at hcomp
    rwa [hh1, hh2] at hcomp
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hi hj hij
  · rfl
  · exact (hlt j i hj hi hji).symm

private lemma boundary_exists_missing {n : ℕ} {U : SimplexCategoryᵒᵖ}
    (x : (SSet.boundary.{u} (n + 2)).obj U) :
    ∃ i : Fin (n + 3), i ∉ Set.range (SSet.stdSimplex.objEquiv x.1).toOrderHom := by
  have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom := x.2
  simp only [Function.Surjective, not_forall] at hns
  obtain ⟨i, hi⟩ := hns
  exact ⟨i, fun ⟨a, ha⟩ ↦ hi ⟨a, ha⟩⟩

/-- Construct a morphism `∂Δ[n + 2] ⟶ Q` from a compatible family of faces `Fin (n + 3) → (Δ[n + 1] ⟶ Q)`. -/
private def boundaryDesc {Q : SSet.{u}} {n : ℕ}
    (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k) :
    (SSet.boundary.{u} (n + 2) : SSet.{u}) ⟶ Q where
  app U := TypeCat.ofHom fun x ↦
    let i := (boundary_exists_missing x).choose
    let hi := (boundary_exists_missing x).choose_spec
    (f i).app U (SSet.stdSimplex.objEquiv.symm
      (factorThroughDelta (SSet.stdSimplex.objEquiv x.1) i hi))
  naturality U V g := by
    apply ConcreteCategory.hom_ext; intro x
    let i := (boundary_exists_missing x).choose
    let hi := (boundary_exists_missing x).choose_spec
    let α : U.unop ⟶ ⦋n + 2⦌ := SSet.stdSimplex.objEquiv x.1
    let gx : (SSet.boundary.{u} (n + 2) : SSet.{u}).obj V :=
      ((SSet.boundary.{u} (n + 2) : SSet.{u}).map g) x
    have hα' : SSet.stdSimplex.objEquiv gx.1 = g.unop ≫ α := rfl
    have hi' : i ∉ Set.range (SSet.stdSimplex.objEquiv gx.1).toOrderHom := by
      rintro ⟨a, ha⟩
      rw [hα'] at ha
      exact hi ⟨g.unop.toOrderHom a, ha⟩
    dsimp only [types_comp_apply]
    change (f (boundary_exists_missing gx).choose).app V _ =
      Q.map g ((f i).app U (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α i hi)))
    rw [boundaryDesc_indep f hf (SSet.stdSimplex.objEquiv gx.1)
      (boundary_exists_missing gx).choose i (boundary_exists_missing gx).choose_spec hi']
    have hfac : factorThroughDelta (SSet.stdSimplex.objEquiv gx.1) i hi' =
        g.unop ≫ factorThroughDelta α i hi := by
      apply (factorThroughDelta_unique _ i hi' (g.unop ≫ factorThroughDelta α i hi) ?_).symm
      rw [Category.assoc, factorThroughDelta_comp_δ, hα']
    rw [hfac]
    exact NatTrans.naturality_apply (f i) g
      (SSet.stdSimplex.objEquiv.symm (factorThroughDelta α i hi))

private lemma boundaryDesc_ι {Q : SSet.{u}} {n : ℕ}
    (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k)
    (i : Fin (n + 3)) :
    SSet.boundary.ι i ≫ boundaryDesc f hf = f i := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  let x : (SSet.boundary.{u} (n + 2)).obj U := (SSet.boundary.ι i).app U z
  have hα : SSet.stdSimplex.objEquiv x.1 = SSet.stdSimplex.objEquiv z ≫ SimplexCategory.δ i := rfl
  have hi : i ∉ Set.range (SSet.stdSimplex.objEquiv x.1).toOrderHom := by
    rintro ⟨a, ha⟩
    rw [hα] at ha
    exact Fin.succAbove_ne i _ ha
  change (f (boundary_exists_missing x).choose).app U
    (SSet.stdSimplex.objEquiv.symm
      (factorThroughDelta (SSet.stdSimplex.objEquiv x.1)
        (boundary_exists_missing x).choose (boundary_exists_missing x).choose_spec)) =
    (f i).app U z
  rw [boundaryDesc_indep f hf (SSet.stdSimplex.objEquiv x.1)
    (boundary_exists_missing x).choose i (boundary_exists_missing x).choose_spec hi]
  have hfac : factorThroughDelta (SSet.stdSimplex.objEquiv x.1) i hi =
      SSet.stdSimplex.objEquiv z :=
    (factorThroughDelta_unique (SSet.stdSimplex.objEquiv x.1) i hi
      (SSet.stdSimplex.objEquiv z) hα.symm).symm
  rw [hfac, Equiv.symm_apply_apply]

private lemma underSliceSimplexToCone_naturality' {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌)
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
  rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm u) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  have hu := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj X)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
    (SSet.yonedaEquiv.symm u) (𝟙 (underSlice X x))
  simp only [Category.comp_id] at hu
  rw [hu, Functor.map_comp, hT]
  simp only [Category.assoc]
  rfl

/-! ### Part 4A: Base case (`d₀ fX = SSet.const x_last`) via `leftMappingSpace` -/

/-- First index `c ≤ d` where a monotone map `α : ⦋d⦌ ⟶ ⦋k + 1⦌` is nonzero, given
`α (Fin.last d) ≠ 0`. -/
private def firstNonZeroIdx {d k : ℕ} (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (h : α.toOrderHom (Fin.last d) ≠ 0) : ℕ :=
  Nat.find (⟨d, ⟨Nat.lt_succ_self d, h⟩⟩ : ∃ c : ℕ, ∃ hc : c < d + 1, α.toOrderHom ⟨c, hc⟩ ≠ 0)

private lemma firstNonZeroIdx_le {d k : ℕ} (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (h : α.toOrderHom (Fin.last d) ≠ 0) :
    firstNonZeroIdx α h ≤ d := by
  rcases Nat.find_spec (⟨d, ⟨Nat.lt_succ_self d, h⟩⟩ :
    ∃ c : ℕ, ∃ hc : c < d + 1, α.toOrderHom ⟨c, hc⟩ ≠ 0) with ⟨hc, _⟩
  exact Nat.le_of_lt_succ hc

private lemma firstNonZeroIdx_eq_zero_of_lt {d k : ℕ} (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (h : α.toOrderHom (Fin.last d) ≠ 0) (i : Fin (d + 1)) (hi : i.val < firstNonZeroIdx α h) :
    α.toOrderHom i = 0 := by
  by_contra hne
  have hle : firstNonZeroIdx α h ≤ i.val := Nat.find_min' _ ⟨i.isLt, hne⟩
  omega

private lemma firstNonZeroIdx_ne_zero_of_ge {d k : ℕ} (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (h : α.toOrderHom (Fin.last d) ≠ 0) (i : Fin (d + 1)) (hi : firstNonZeroIdx α h ≤ i.val) :
    α.toOrderHom i ≠ 0 := by
  have hspec := Nat.find_spec (⟨d, ⟨Nat.lt_succ_self d, h⟩⟩ :
    ∃ c : ℕ, ∃ hc : c < d + 1, α.toOrderHom ⟨c, hc⟩ ≠ 0)
  rcases hspec with ⟨hc, hne⟩
  intro h0
  have hmono : (α.toOrderHom ⟨firstNonZeroIdx α h, hc⟩).val ≤ (α.toOrderHom i).val :=
    α.toOrderHom.monotone (by simpa [Fin.le_def] using hi)
  rw [h0] at hmono
  exact hne (Fin.ext (Nat.eq_zero_of_le_zero hmono))

/-- Transport a homotopy `K_u : Δ[k] ⟶ ihom Δ[1] (underSlice Q x)` to a homotopy
`Δ[k + 1] ⟶ ihom Δ[1] Q` fixing vertex `0` at `x`. -/
private def coneShiftHom (d c : ℕ) (hc : c ≤ d) :
    (⦋d - c⦌ : SimplexCategory) ⟶ ⦋d⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a ↦ ⟨c + a.val, by have ha := a.isLt; dsimp only [SimplexCategory.len_mk] at ha ⊢; omega⟩,
     fun _ _ hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩

private def conePredTailHom {d k : ℕ} (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
    (h : α.toOrderHom (Fin.last d) ≠ 0) :
    (⦋d - firstNonZeroIdx α h⦌ : SimplexCategory) ⟶ ⦋k⦌ :=
  let c := firstNonZeroIdx α h
  let hc : c ≤ d := firstNonZeroIdx_le α h
  SimplexCategory.Hom.mk
    ⟨fun a ↦
      let idx : Fin (d + 1) := (coneShiftHom d c hc).toOrderHom a
      ⟨(α.toOrderHom idx).val - 1, by
        have hlt := (α.toOrderHom idx).isLt
        have hne := firstNonZeroIdx_ne_zero_of_ge α h idx (by change c ≤ c + a.val; omega)
        have hpos : 0 < (α.toOrderHom idx).val := Nat.pos_of_ne_zero (fun hz ↦ hne (Fin.ext hz))
        dsimp only [SimplexCategory.len_mk] at hlt ⊢; omega⟩,
     fun a b hab ↦ by
      have hmono : (α.toOrderHom ((coneShiftHom d c hc).toOrderHom a)).val ≤
          (α.toOrderHom ((coneShiftHom d c hc).toOrderHom b)).val :=
        α.toOrderHom.monotone ((coneShiftHom d c hc).toOrderHom.monotone hab)
      simp only [Fin.le_def]; omega⟩

private def coneCollapseIndexHom (d c : ℕ) (hc : c ≤ d) :
    (⦋d⦌ : SimplexCategory) ⟶ ⦋(d - c) + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ if i.val < c then 0 else
      ⟨i.val - c + 1, by have hi := i.isLt; dsimp only [SimplexCategory.len_mk] at hi ⊢; omega⟩,
     fun a b hab ↦ by
      simp only [Fin.le_def] at hab; dsimp only
      split_ifs <;> simp only [Fin.le_def, Fin.val_zero] <;> omega⟩

private def coneHomotopyPrismOfUnderSliceHomotopy (Q : SSet.{u}) (x : Q _⦋0⦌) {k : ℕ}
    (K_u : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Q x)) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u})) ⟶ Q := by
  let φ_u : ((Δ[1] : SSet.{u}) ⊗ (Δ[k] : SSet.{u})) ⟶ underSlice Q x := MonoidalClosed.uncurry K_u
  refine
    { app := fun U ↦ TypeCat.ofHom fun z ↦
        let d := U.unop.len
        let t : (⦋d⦌ : SimplexCategory) ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv z.1
        let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv z.2
        if h : α.toOrderHom (Fin.last d) = 0 then
          Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
        else
          let c := firstNonZeroIdx α h
          let hc : c ≤ d := firstNonZeroIdx_le α h
          let u_S : (underSlice Q x).obj (op ⦋d - c⦌) :=
            φ_u.app (op ⦋d - c⦌)
              (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ t),
               SSet.stdSimplex.objEquiv.symm (conePredTailHom α h))
          (underSliceSimplexToCone Q x u_S).app U
            (SSet.stdSimplex.objEquiv.symm (coneCollapseIndexHom d c hc))
      naturality := fun U V g ↦ by
        apply ConcreteCategory.hom_ext; intro z
        rcases z with ⟨z1, z2⟩
        let d := U.unop.len
        let d' := V.unop.len
        let gHom : (⦋d'⦌ : SimplexCategory) ⟶ ⦋d⦌ := g.unop
        let t : (⦋d⦌ : SimplexCategory) ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv z1
        let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv z2
        let t' : (⦋d'⦌ : SimplexCategory) ⟶ ⦋1⦌ := gHom ≫ t
        let α' : (⦋d'⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := gHom ≫ α
        dsimp only [types_comp_apply]
        change (if h' : α'.toOrderHom (Fin.last d') = 0 then _ else _) =
          Q.map g (if h : α.toOrderHom (Fin.last d) = 0 then _ else _)
        by_cases h' : α'.toOrderHom (Fin.last d') = 0
        · simp only [h', ↓reduceDIte]
          by_cases h : α.toOrderHom (Fin.last d) = 0
          · simp only [h, ↓reduceDIte]
            rw [← types_comp_apply, ← Q.map_comp]
            congr 1
          · simp only [h, ↓reduceDIte]
            let c := firstNonZeroIdx α h
            let hc : c ≤ d := firstNonZeroIdx_le α h
            let u_S : (underSlice Q x).obj (op ⦋d - c⦌) :=
              φ_u.app (op ⦋d - c⦌)
                (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ t),
                 SSet.stdSimplex.objEquiv.symm (conePredTailHom α h))
            let γ_S : (⦋d⦌ : SimplexCategory) ⟶ ⦋(d - c) + 1⦌ := coneCollapseIndexHom d c hc
            rw [← NatTrans.naturality_apply (underSliceSimplexToCone Q x u_S) g]
            have hzero : gHom ≫ γ_S =
                SimplexCategory.const V.unop ⦋0⦌ 0 ≫
                  SimplexCategory.const ⦋0⦌ ⦋(d - c) + 1⦌ 0 := by
              ext i
              have hαi : α.toOrderHom (gHom.toOrderHom i) = 0 := by
                have hle : (α'.toOrderHom i).val ≤ (α'.toOrderHom (Fin.last d')).val :=
                  α'.toOrderHom.monotone (Fin.le_last i)
                rw [h'] at hle
                exact Fin.ext (Nat.eq_zero_of_le_zero hle)
              have hltc : (gHom.toOrderHom i).val < c := by
                by_contra hge
                exact firstNonZeroIdx_ne_zero_of_ge α h (gHom.toOrderHom i) (not_lt.mp hge) hαi
              change (if (gHom.toOrderHom i).val < c then (0 : Fin ((d - c) + 2)) else _).val = 0
              simp only [hltc, ↓reduceIte, Fin.val_zero]
            have hv0 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (underSliceSimplexToCone_vertex0' Q x u_S) V)
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0))
            change (underSliceSimplexToCone Q x u_S).app V
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0 ≫
                SimplexCategory.const ⦋0⦌ ⦋(d - c) + 1⦌ 0)) =
              Q.map (SimplexCategory.const V.unop ⦋0⦌ 0).op x at hv0
            rw [← hzero] at hv0
            exact hv0.symm
        · have h : α.toOrderHom (Fin.last d) ≠ 0 := by
            intro hz
            have hle : (α.toOrderHom (gHom.toOrderHom (Fin.last d'))).val ≤
                (α.toOrderHom (Fin.last d)).val :=
              α.toOrderHom.monotone (Fin.le_last _)
            rw [hz] at hle
            exact h' (Fin.ext (Nat.eq_zero_of_le_zero hle))
          simp only [h', h, ↓reduceDIte]
          let c := firstNonZeroIdx α h
          let hc : c ≤ d := firstNonZeroIdx_le α h
          let c' := firstNonZeroIdx α' h'
          let hc' : c' ≤ d' := firstNonZeroIdx_le α' h'
          let ι_S : (⦋d - c⦌ : SimplexCategory) ⟶ ⦋d⦌ := coneShiftHom d c hc
          let ι_S' : (⦋d' - c'⦌ : SimplexCategory) ⟶ ⦋d'⦌ := coneShiftHom d' c' hc'
          let β_S : (⦋d - c⦌ : SimplexCategory) ⟶ ⦋k⦌ := conePredTailHom α h
          let β_S' : (⦋d' - c'⦌ : SimplexCategory) ⟶ ⦋k⦌ := conePredTailHom α' h'
          let u_S : (underSlice Q x).obj (op ⦋d - c⦌) :=
            φ_u.app (op ⦋d - c⦌)
              (SSet.stdSimplex.objEquiv.symm (ι_S ≫ t), SSet.stdSimplex.objEquiv.symm β_S)
          let u_S' : (underSlice Q x).obj (op ⦋d' - c'⦌) :=
            φ_u.app (op ⦋d' - c'⦌)
              (SSet.stdSimplex.objEquiv.symm (ι_S' ≫ t'), SSet.stdSimplex.objEquiv.symm β_S')
          let γ_S : (⦋d⦌ : SimplexCategory) ⟶ ⦋(d - c) + 1⦌ := coneCollapseIndexHom d c hc
          let γ_S' : (⦋d'⦌ : SimplexCategory) ⟶ ⦋(d' - c') + 1⦌ := coneCollapseIndexHom d' c' hc'
          have hge_c : ∀ a : Fin ((d' - c') + 1),
              c ≤ (gHom.toOrderHom (ι_S'.toOrderHom a)).val := by
            intro a
            by_contra hlt
            have h0 := firstNonZeroIdx_eq_zero_of_lt α h
              (gHom.toOrderHom (ι_S'.toOrderHom a)) (not_le.mp hlt)
            exact firstNonZeroIdx_ne_zero_of_ge α' h' (ι_S'.toOrderHom a)
              (by change c' ≤ c' + a.val; omega) h0
          let hMap : (⦋d' - c'⦌ : SimplexCategory) ⟶ ⦋d - c⦌ :=
            SimplexCategory.Hom.mk
              ⟨fun a ↦ ⟨(gHom.toOrderHom (ι_S'.toOrderHom a)).val - c, by
                have hlt := (gHom.toOrderHom (ι_S'.toOrderHom a)).isLt
                dsimp only [SimplexCategory.len_mk] at hlt ⊢; omega⟩,
               fun a b hab ↦ by
                have hmono : (gHom.toOrderHom (ι_S'.toOrderHom a)).val ≤
                    (gHom.toOrderHom (ι_S'.toOrderHom b)).val :=
                  gHom.toOrderHom.monotone (ι_S'.toOrderHom.monotone hab)
                simp only [Fin.le_def]; omega⟩
          have hι : hMap ≫ ι_S = ι_S' ≫ gHom := by
            ext a
            have hge := hge_c a
            change c + ((gHom.toOrderHom (ι_S'.toOrderHom a)).val - c) =
              (gHom.toOrderHom (ι_S'.toOrderHom a)).val
            omega
          have hu_eq : u_S' = (underSlice Q x).map hMap.op u_S := by
            rw [← NatTrans.naturality_apply φ_u hMap.op]
            dsimp only [u_S']
            congr 1
            apply Prod.ext
            · apply SSet.stdSimplex.objEquiv.injective
              change ι_S' ≫ gHom ≫ t = hMap ≫ ι_S ≫ t
              rw [← Category.assoc, ← Category.assoc, hι]
            · apply SSet.stdSimplex.objEquiv.injective
              ext a
              have hidx : ι_S.toOrderHom (hMap.toOrderHom a) = gHom.toOrderHom (ι_S'.toOrderHom a) :=
                congrArg (fun f : (⦋d' - c'⦌ : SimplexCategory) ⟶ ⦋d⦌ ↦ f.toOrderHom a) hι
              change (α.toOrderHom (gHom.toOrderHom (ι_S'.toOrderHom a))).val - 1 =
                (α.toOrderHom (ι_S.toOrderHom (hMap.toOrderHom a))).val - 1
              rw [hidx]
          have hγ : γ_S' ≫ CoherentNerveMappingComparison.initialAdjoinHom hMap = gHom ≫ γ_S := by
            ext i
            by_cases hi : i.val < c'
            · have hαi : α.toOrderHom (gHom.toOrderHom i) = 0 :=
                firstNonZeroIdx_eq_zero_of_lt α' h' i hi
              have hltc : (gHom.toOrderHom i).val < c := by
                by_contra hge
                exact firstNonZeroIdx_ne_zero_of_ge α h (gHom.toOrderHom i) (not_lt.mp hge) hαi
              change ((CoherentNerveMappingComparison.initialAdjoinHom hMap).toOrderHom
                (if i.val < c' then 0 else _)).val =
                (if (gHom.toOrderHom i).val < c then (0 : Fin ((d - c) + 2)) else _).val
              simp only [hi, hltc, ↓reduceIte]; rfl
            · have hge' : c' ≤ i.val := not_lt.mp hi
              have hne : α.toOrderHom (gHom.toOrderHom i) ≠ 0 :=
                firstNonZeroIdx_ne_zero_of_ge α' h' i hge'
              have hge : c ≤ (gHom.toOrderHom i).val := by
                by_contra hlt
                exact hne (firstNonZeroIdx_eq_zero_of_lt α h (gHom.toOrderHom i) (not_le.mp hlt))
              have hnlt : ¬ (gHom.toOrderHom i).val < c := not_lt.mpr hge
              have hi_lt : i.val < d' + 1 := i.isLt
              have hg_lt : (gHom.toOrderHom i).val < d + 1 := (gHom.toOrderHom i).isLt
              change ((CoherentNerveMappingComparison.initialAdjoinHom hMap).toOrderHom
                (if i.val < c' then 0 else ⟨i.val - c' + 1, by
                  dsimp only [SimplexCategory.len_mk]; omega⟩)).val =
                (if (gHom.toOrderHom i).val < c then (0 : Fin ((d - c) + 2)) else
                  ⟨(gHom.toOrderHom i).val - c + 1, by omega⟩).val
              simp only [hi, hnlt, ↓reduceIte]
              have hidx : ι_S'.toOrderHom ⟨i.val - c', by
                  dsimp only [SimplexCategory.len_mk]; omega⟩ = i := by
                ext; change c' + (i.val - c') = i.val; omega
              change ((gHom.toOrderHom (ι_S'.toOrderHom ⟨i.val - c', by
                  dsimp only [SimplexCategory.len_mk]; omega⟩)).val - c) + 1 =
                (gHom.toOrderHom i).val - c + 1
              rw [hidx]
          change (underSliceSimplexToCone Q x u_S').app V (SSet.stdSimplex.objEquiv.symm γ_S') =
            Q.map g ((underSliceSimplexToCone Q x u_S).app U (SSet.stdSimplex.objEquiv.symm γ_S))
          rw [hu_eq, underSliceSimplexToCone_map' Q x hMap u_S,
            ← NatTrans.naturality_apply (underSliceSimplexToCone Q x u_S) g]
          change (underSliceSimplexToCone Q x u_S).app V
              (SSet.stdSimplex.objEquiv.symm
                (γ_S' ≫ CoherentNerveMappingComparison.initialAdjoinHom hMap)) =
            (underSliceSimplexToCone Q x u_S).app V (SSet.stdSimplex.objEquiv.symm (gHom ≫ γ_S))
          rw [hγ] }

/-- Curried homotopy `Δ[k + 1] ⟶ ihom Δ[1] Q` obtained from `K_u : Δ[k] ⟶ ihom Δ[1] (underSlice Q x)`. -/
private def coneHomotopyOfUnderSliceHomotopy (Q : SSet.{u}) (x : Q _⦋0⦌) {k : ℕ}
    (K_u : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Q x)) :
    (Δ[k + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  MonoidalClosed.curry (coneHomotopyPrismOfUnderSliceHomotopy Q x K_u)

private lemma coneCollapseIndexHom_comp_initialAdjoinHom {d k : ℕ}
    (α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌) (h : α.toOrderHom (Fin.last d) ≠ 0) :
    coneCollapseIndexHom d (firstNonZeroIdx α h) (firstNonZeroIdx_le α h) ≫
        CoherentNerveMappingComparison.initialAdjoinHom (conePredTailHom α h) = α := by
  ext i
  set c := firstNonZeroIdx α h
  by_cases hi : i.val < c
  · have h0 := firstNonZeroIdx_eq_zero_of_lt α h i hi
    change ((CoherentNerveMappingComparison.initialAdjoinHom (conePredTailHom α h)).toOrderHom
      (if i.val < c then 0 else _)).val = (α.toOrderHom i).val
    simp only [hi, ↓reduceIte, h0]; rfl
  · have hge : c ≤ i.val := not_lt.mp hi
    have hne := firstNonZeroIdx_ne_zero_of_ge α h i hge
    have hpos : 0 < (α.toOrderHom i).val := Nat.pos_of_ne_zero (fun hz ↦ hne (Fin.ext hz))
    have hi_lt : i.val < d + 1 := i.isLt
    change ((CoherentNerveMappingComparison.initialAdjoinHom (conePredTailHom α h)).toOrderHom
      (if i.val < c then 0 else ⟨i.val - c + 1, by
        dsimp only [SimplexCategory.len_mk]; omega⟩)).val = (α.toOrderHom i).val
    simp only [hi, ↓reduceIte]
    have hidx : (coneShiftHom d c (firstNonZeroIdx_le α h)).toOrderHom
        ⟨i.val - c, by dsimp only [SimplexCategory.len_mk]; omega⟩ = i := by
      ext; change c + (i.val - c) = i.val; omega
    change ((α.toOrderHom ((coneShiftHom d c (firstNonZeroIdx_le α h)).toOrderHom
      ⟨i.val - c, by dsimp only [SimplexCategory.len_mk]; omega⟩)).val - 1) + 1 =
      (α.toOrderHom i).val
    rw [hidx]; omega

private lemma coneHomotopyOfUnderSliceHomotopy_eval₀ (Q : SSet.{u}) (x : Q _⦋0⦌) {k : ℕ}
    (K_u : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Q x)) :
    coneHomotopyOfUnderSliceHomotopy Q x K_u ≫ internalHomEdgeEval₀ Q =
      underSliceSimplexToCone Q x
        (SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₀ (underSlice Q x))) := by
  unfold coneHomotopyOfUnderSliceHomotopy
  rw [curry_comp_internalHomEdgeEval₀]
  let u₀ : (underSlice Q x).obj (op ⦋k⦌) :=
    SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₀ (underSlice Q x))
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  let d := U.unop.len
  let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv z
  change (if h : α.toOrderHom (Fin.last d) = 0 then _ else _) =
    (underSliceSimplexToCone Q x u₀).app U z
  by_cases h : α.toOrderHom (Fin.last d) = 0
  · simp only [h, ↓reduceDIte]
    have hzero : α = SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 := by
      ext i
      have hle : (α.toOrderHom i).val ≤ (α.toOrderHom (Fin.last d)).val :=
        α.toOrderHom.monotone (Fin.le_last i)
      rw [h] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hv0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (underSliceSimplexToCone_vertex0' Q x u₀) U)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    change (underSliceSimplexToCone Q x u₀).app U
        (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) =
      Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x at hv0
    rw [← hzero] at hv0
    have hz : SSet.stdSimplex.objEquiv.symm α = z := Equiv.symm_apply_apply _ z
    rw [hz] at hv0
    exact hv0.symm
  · simp only [h, ↓reduceDIte]
    let c := firstNonZeroIdx α h
    let hc : c ≤ d := firstNonZeroIdx_le α h
    let β_S : (⦋d - c⦌ : SimplexCategory) ⟶ ⦋k⦌ := conePredTailHom α h
    have huS : (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
        (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫
          SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)),
         SSet.stdSimplex.objEquiv.symm β_S) =
        (underSlice Q x).map β_S.op u₀ := by
      have heval : K_u ≫ internalHomEdgeEval₀ (underSlice Q x) =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[k] : SSet.{u})) ≫
            MonoidalClosed.uncurry K_u := by
        have h1 := curry_comp_internalHomEdgeEval₀ (MonoidalClosed.uncurry K_u)
        rwa [MonoidalClosed.curry_uncurry] at h1
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app heval (op ⦋d - c⦌))
        (SSet.stdSimplex.objEquiv.symm β_S)
      have hsymm : (K_u ≫ internalHomEdgeEval₀ (underSlice Q x)).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm β_S) = (underSlice Q x).map β_S.op u₀ := by
        rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₀ (underSlice Q x))]
        exact SSet.yonedaEquiv_symm_app_objEquiv_symm u₀ β_S
      rw [← hsymm, hpt]
      change (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌) (_, _) =
        (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌) (_, _)
      congr 1
    change (underSliceSimplexToCone Q x
        ((MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫
            SSet.stdSimplex.objEquiv
              ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)),
           SSet.stdSimplex.objEquiv.symm β_S))).app U
        (SSet.stdSimplex.objEquiv.symm (coneCollapseIndexHom d c hc)) =
      (underSliceSimplexToCone Q x u₀).app U z
    rw [huS, underSliceSimplexToCone_map' Q x β_S u₀]
    change (underSliceSimplexToCone Q x u₀).app U
        (SSet.stdSimplex.objEquiv.symm
          (coneCollapseIndexHom d c hc ≫ CoherentNerveMappingComparison.initialAdjoinHom β_S)) =
      (underSliceSimplexToCone Q x u₀).app U z
    rw [coneCollapseIndexHom_comp_initialAdjoinHom α h, Equiv.symm_apply_apply]

private lemma coneHomotopyOfUnderSliceHomotopy_eval₁ (Q : SSet.{u}) (x : Q _⦋0⦌) {k : ℕ}
    (K_u : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Q x)) :
    coneHomotopyOfUnderSliceHomotopy Q x K_u ≫ internalHomEdgeEval₁ Q =
      underSliceSimplexToCone Q x
        (SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₁ (underSlice Q x))) := by
  unfold coneHomotopyOfUnderSliceHomotopy
  rw [curry_comp_internalHomEdgeEval₁]
  let u₁ : (underSlice Q x).obj (op ⦋k⦌) :=
    SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₁ (underSlice Q x))
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  let d := U.unop.len
  let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv z
  change (if h : α.toOrderHom (Fin.last d) = 0 then _ else _) =
    (underSliceSimplexToCone Q x u₁).app U z
  by_cases h : α.toOrderHom (Fin.last d) = 0
  · simp only [h, ↓reduceDIte]
    have hzero : α = SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 := by
      ext i
      have hle : (α.toOrderHom i).val ≤ (α.toOrderHom (Fin.last d)).val :=
        α.toOrderHom.monotone (Fin.le_last i)
      rw [h] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hv0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (underSliceSimplexToCone_vertex0' Q x u₁) U)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    change (underSliceSimplexToCone Q x u₁).app U
        (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) =
      Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x at hv0
    rw [← hzero] at hv0
    have hz : SSet.stdSimplex.objEquiv.symm α = z := Equiv.symm_apply_apply _ z
    rw [hz] at hv0
    exact hv0.symm
  · simp only [h, ↓reduceDIte]
    let c := firstNonZeroIdx α h
    let hc : c ≤ d := firstNonZeroIdx_le α h
    let β_S : (⦋d - c⦌ : SimplexCategory) ⟶ ⦋k⦌ := conePredTailHom α h
    have huS : (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
        (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫
          SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)),
         SSet.stdSimplex.objEquiv.symm β_S) =
        (underSlice Q x).map β_S.op u₁ := by
      have heval : K_u ≫ internalHomEdgeEval₁ (underSlice Q x) =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[k] : SSet.{u})) ≫
            MonoidalClosed.uncurry K_u := by
        have h1 := curry_comp_internalHomEdgeEval₁ (MonoidalClosed.uncurry K_u)
        rwa [MonoidalClosed.curry_uncurry] at h1
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app heval (op ⦋d - c⦌))
        (SSet.stdSimplex.objEquiv.symm β_S)
      have hsymm : (K_u ≫ internalHomEdgeEval₁ (underSlice Q x)).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm β_S) = (underSlice Q x).map β_S.op u₁ := by
        rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (K_u ≫ internalHomEdgeEval₁ (underSlice Q x))]
        exact SSet.yonedaEquiv_symm_app_objEquiv_symm u₁ β_S
      rw [← hsymm, hpt]
      change (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌) (_, _) =
        (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌) (_, _)
      congr 1
    change (underSliceSimplexToCone Q x
        ((MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫
            SSet.stdSimplex.objEquiv
              ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)),
           SSet.stdSimplex.objEquiv.symm β_S))).app U
        (SSet.stdSimplex.objEquiv.symm (coneCollapseIndexHom d c hc)) =
      (underSliceSimplexToCone Q x u₁).app U z
    rw [huS, underSliceSimplexToCone_map' Q x β_S u₁]
    change (underSliceSimplexToCone Q x u₁).app U
        (SSet.stdSimplex.objEquiv.symm
          (coneCollapseIndexHom d c hc ≫ CoherentNerveMappingComparison.initialAdjoinHom β_S)) =
      (underSliceSimplexToCone Q x u₁).app U z
    rw [coneCollapseIndexHom_comp_initialAdjoinHom α h, Equiv.symm_apply_apply]

private lemma coneHomotopyOfUnderSliceHomotopy_δ₀ (Q : SSet.{u}) (x y : Q _⦋0⦌) {k : ℕ}
    (K_L : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (leftMappingSpace Q x y)) :
    SSet.stdSimplex.δ (0 : Fin (k + 2)) ≫
        coneHomotopyOfUnderSliceHomotopy Q x
          (K_L ≫ (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Q x y)) =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (SSet.const y) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  unfold coneHomotopyOfUnderSliceHomotopy constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  rcases z with ⟨z1, z2⟩
  let d := U.unop.len
  let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ :=
    SSet.stdSimplex.objEquiv z2 ≫ SimplexCategory.δ (0 : Fin (k + 2))
  have hne : α.toOrderHom (Fin.last d) ≠ 0 := Fin.succ_ne_zero _
  change (if h : α.toOrderHom (Fin.last d) = 0 then
      Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x else _) =
    Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y
  simp only [hne, ↓reduceDIte]
  let c := firstNonZeroIdx α hne
  have hc0 : c = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' _ ⟨Nat.zero_lt_succ d, Fin.succ_ne_zero _⟩
  let hc : c ≤ d := firstNonZeroIdx_le α hne
  let u_S : (underSlice Q x).obj (op ⦋d - c⦌) :=
    (MonoidalClosed.uncurry
      (K_L ≫ (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Q x y))).app (op ⦋d - c⦌)
      (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ SSet.stdSimplex.objEquiv z1),
       SSet.stdSimplex.objEquiv.symm (conePredTailHom α hne))
  let isoHom : (⦋d⦌ : SimplexCategory) ⟶ ⦋d - c⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun i ↦ ⟨i.val, by have hi := i.isLt; dsimp only [SimplexCategory.len_mk] at hi ⊢; omega⟩,
       fun _ _ hab ↦ hab⟩
  have hγ : coneCollapseIndexHom d c hc = isoHom ≫ SimplexCategory.δ (0 : Fin ((d - c) + 2)) := by
    ext i
    have hnot : ¬ i.val < c := by rw [hc0]; omega
    change (if i.val < c then (0 : Fin ((d - c) + 2)) else ⟨i.val - c + 1, _⟩).val =
      ((0 : Fin ((d - c) + 2)).succAbove (isoHom.toOrderHom i)).val
    simp only [hnot, ↓reduceIte, Fin.succAbove_zero, Fin.val_succ]
    change i.val - c + 1 = i.val + 1
    rw [hc0]; omega
  change (underSliceSimplexToCone Q x u_S).app U
      (SSet.stdSimplex.objEquiv.symm (coneCollapseIndexHom d c hc)) =
    Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y
  rw [hγ]
  have hd0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceSimplexToCone_d0' Q x u_S) U)
    (SSet.stdSimplex.objEquiv.symm isoHom)
  change (underSliceSimplexToCone Q x u_S).app U
      (SSet.stdSimplex.objEquiv.symm (isoHom ≫ SimplexCategory.δ (0 : Fin ((d - c) + 2)))) =
    (underSliceProjection Q x).app U ((underSlice Q x).map isoHom.op u_S) at hd0
  rw [hd0, NatTrans.naturality_apply (underSliceProjection Q x) isoHom.op u_S]
  have hproj : (underSliceProjection Q x).app (op ⦋d - c⦌) u_S =
      Q.map (SimplexCategory.const ⦋d - c⦌ ⦋0⦌ 0).op y := by
    have hun : MonoidalClosed.uncurry
        (K_L ≫ (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Q x y)) =
        MonoidalClosed.uncurry K_L ≫ leftMappingSpaceToUnderSlice Q x y := by
      rw [MonoidalClosed.uncurry_natural_right]
    have hconst : leftMappingSpaceToUnderSlice Q x y ≫ underSliceProjection Q x =
        SSet.const y := by
      dsimp only [leftMappingSpaceToUnderSlice]
      rw [pullback.condition]
      apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro w
      change Q.map (SimplexCategory.const W.unop ⦋0⦌ 0).op y =
        Q.map (SimplexCategory.const W.unop ⦋0⦌ 0).op y; rfl
    dsimp only [u_S]
    rw [hun]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (MonoidalClosed.uncurry K_L ≫ ·) hconst) (op ⦋d - c⦌)) _
  rw [hproj, ← types_comp_apply, ← Q.map_comp]
  congr 1

private lemma coneHomotopyOfUnderSliceHomotopy_δ_succ (Q : SSet.{u}) (x : Q _⦋0⦌) {k : ℕ}
    (K_u : (Δ[k + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Q x))
    (j : Fin (k + 2)) (u_j : (underSlice Q x).obj (op ⦋k⦌))
    (hj : SSet.stdSimplex.δ j ≫ K_u =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm u_j)) :
    SSet.stdSimplex.δ j.succ ≫ coneHomotopyOfUnderSliceHomotopy Q x K_u =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (underSliceSimplexToCone Q x u_j) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  unfold coneHomotopyOfUnderSliceHomotopy constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  rcases z with ⟨z1, z2⟩
  let d := U.unop.len
  let β : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv z2
  let α : (⦋d⦌ : SimplexCategory) ⟶ ⦋k + 2⦌ := β ≫ SimplexCategory.δ j.succ
  change (if h : α.toOrderHom (Fin.last d) = 0 then _ else _) =
    (underSliceSimplexToCone Q x u_j).app U z2
  have hsucc0 : ∀ b : Fin (k + 2), j.succ.succAbove b = 0 ↔ b = 0 := by
    intro b
    constructor
    · intro hb
      have h0 : j.succ.succAbove (0 : Fin (k + 2)) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]; rfl
      exact Fin.succAbove_right_injective (hb.trans h0.symm)
    · rintro rfl
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]; rfl
  by_cases h : α.toOrderHom (Fin.last d) = 0
  · simp only [h, ↓reduceDIte]
    have hβ0 : β.toOrderHom (Fin.last d) = 0 := (hsucc0 _).mp h
    have hzero : β = SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 := by
      ext i
      have hle : (β.toOrderHom i).val ≤ (β.toOrderHom (Fin.last d)).val :=
        β.toOrderHom.monotone (Fin.le_last i)
      rw [hβ0] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hv0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (underSliceSimplexToCone_vertex0' Q x u_j) U)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
    change (underSliceSimplexToCone Q x u_j).app U
        (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) =
      Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x at hv0
    rw [← hzero] at hv0
    have hz2 : SSet.stdSimplex.objEquiv.symm β = z2 := Equiv.symm_apply_apply _ z2
    rw [hz2] at hv0
    exact hv0.symm
  · simp only [h, ↓reduceDIte]
    have hβne : β.toOrderHom (Fin.last d) ≠ 0 := fun hz ↦ h ((hsucc0 _).mpr hz)
    have hc_eq : firstNonZeroIdx α h = firstNonZeroIdx β hβne := by
      unfold firstNonZeroIdx
      congr 1; funext c; apply propext
      constructor
      · rintro ⟨hc, hne⟩; exact ⟨hc, fun hz ↦ hne ((hsucc0 _).mpr hz)⟩
      · rintro ⟨hc, hne⟩; exact ⟨hc, fun hz ↦ hne ((hsucc0 _).mp hz)⟩
    let c := firstNonZeroIdx α h
    let hc : c ≤ d := firstNonZeroIdx_le α h
    let β'_S : (⦋d - c⦌ : SimplexCategory) ⟶ ⦋k⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun a ↦
          let idx : Fin (d + 1) := (coneShiftHom d c hc).toOrderHom a
          ⟨(β.toOrderHom idx).val - 1, by
            have hlt := (β.toOrderHom idx).isLt
            have hneα := firstNonZeroIdx_ne_zero_of_ge α h idx (by change c ≤ c + a.val; omega)
            have hneβ : β.toOrderHom idx ≠ 0 := fun hz ↦ hneα ((hsucc0 _).mpr hz)
            have hpos : 0 < (β.toOrderHom idx).val :=
              Nat.pos_of_ne_zero (fun hz ↦ hneβ (Fin.ext hz))
            dsimp only [SimplexCategory.len_mk] at hlt ⊢; omega⟩,
         fun a b hab ↦ by
          have hmono : (β.toOrderHom ((coneShiftHom d c hc).toOrderHom a)).val ≤
              (β.toOrderHom ((coneShiftHom d c hc).toOrderHom b)).val :=
            β.toOrderHom.monotone ((coneShiftHom d c hc).toOrderHom.monotone hab)
          simp only [Fin.le_def]; omega⟩
    have htail : conePredTailHom α h = β'_S ≫ SimplexCategory.δ j := by
      ext a
      let idx : Fin (d + 1) := (coneShiftHom d c hc).toOrderHom a
      have hneα := firstNonZeroIdx_ne_zero_of_ge α h idx (by change c ≤ c + a.val; omega)
      have hneβ : β.toOrderHom idx ≠ 0 := fun hz ↦ hneα ((hsucc0 _).mpr hz)
      have hpos : 0 < (β.toOrderHom idx).val := Nat.pos_of_ne_zero (fun hz ↦ hneβ (Fin.ext hz))
      change (j.succ.succAbove (β.toOrderHom idx)).val - 1 =
        (j.succAbove (β'_S.toOrderHom a)).val
      have hβ'_val : (β'_S.toOrderHom a).val = (β.toOrderHom idx).val - 1 := rfl
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;>
        (simp only [Fin.val_castSucc, Fin.val_succ] at *; rw [hβ'_val] at *; try omega)
    have huS : (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
        (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ SSet.stdSimplex.objEquiv z1),
         SSet.stdSimplex.objEquiv.symm (conePredTailHom α h)) =
        (underSlice Q x).map β'_S.op u_j := by
      rw [htail]
      have hun := congrArg MonoidalClosed.uncurry hj
      rw [MonoidalClosed.uncurry_natural_left] at hun
      unfold constantInternalHomFamily at hun
      rw [MonoidalClosed.uncurry_curry] at hun
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hun (op ⦋d - c⦌)) (
        (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ SSet.stdSimplex.objEquiv z1),
         SSet.stdSimplex.objEquiv.symm β'_S) :
          ((Δ[1] : SSet.{u}) ⊗ (Δ[k] : SSet.{u})).obj (op ⦋d - c⦌))
      change (MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ SSet.stdSimplex.objEquiv z1),
           SSet.stdSimplex.objEquiv.symm (β'_S ≫ SimplexCategory.δ j)) =
        (SSet.yonedaEquiv.symm u_j).app (op ⦋d - c⦌) (SSet.stdSimplex.objEquiv.symm β'_S) at hpt
      rw [hpt, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    change (underSliceSimplexToCone Q x
        ((MonoidalClosed.uncurry K_u).app (op ⦋d - c⦌)
          (SSet.stdSimplex.objEquiv.symm (coneShiftHom d c hc ≫ SSet.stdSimplex.objEquiv z1),
           SSet.stdSimplex.objEquiv.symm (conePredTailHom α h)))).app U
        (SSet.stdSimplex.objEquiv.symm (coneCollapseIndexHom d c hc)) =
      (underSliceSimplexToCone Q x u_j).app U z2
    rw [huS, underSliceSimplexToCone_map' Q x β'_S u_j]
    have hcomp : coneCollapseIndexHom d c hc ≫
        CoherentNerveMappingComparison.initialAdjoinHom β'_S = β := by
      ext i
      by_cases hi : i.val < c
      · have h0α := firstNonZeroIdx_eq_zero_of_lt α h i hi
        have h0β : β.toOrderHom i = 0 := (hsucc0 _).mp h0α
        change ((CoherentNerveMappingComparison.initialAdjoinHom β'_S).toOrderHom
          (if i.val < c then 0 else _)).val = (β.toOrderHom i).val
        simp only [hi, ↓reduceIte, h0β]; rfl
      · have hge : c ≤ i.val := not_lt.mp hi
        have hneα := firstNonZeroIdx_ne_zero_of_ge α h i hge
        have hneβ : β.toOrderHom i ≠ 0 := fun hz ↦ hneα ((hsucc0 _).mpr hz)
        have hpos : 0 < (β.toOrderHom i).val := Nat.pos_of_ne_zero (fun hz ↦ hneβ (Fin.ext hz))
        have hi_lt : i.val < d + 1 := i.isLt
        change ((CoherentNerveMappingComparison.initialAdjoinHom β'_S).toOrderHom
          (if i.val < c then 0 else ⟨i.val - c + 1, by
            dsimp only [SimplexCategory.len_mk]; omega⟩)).val = (β.toOrderHom i).val
        simp only [hi, ↓reduceIte]
        have hidx : (coneShiftHom d c hc).toOrderHom
            ⟨i.val - c, by dsimp only [SimplexCategory.len_mk]; omega⟩ = i := by
          ext; change c + (i.val - c) = i.val; omega
        change ((β.toOrderHom ((coneShiftHom d c hc).toOrderHom
          ⟨i.val - c, by dsimp only [SimplexCategory.len_mk]; omega⟩)).val - 1) + 1 =
          (β.toOrderHom i).val
        rw [hidx]; omega
    change (underSliceSimplexToCone Q x u_j).app U
        (SSet.stdSimplex.objEquiv.symm
          (coneCollapseIndexHom d c hc ≫ CoherentNerveMappingComparison.initialAdjoinHom β'_S)) =
      (underSliceSimplexToCone Q x u_j).app U z2
    rw [hcomp, Equiv.symm_apply_apply]

/-- Base case of inductive pinching: if `d₀ fX` is constant at `x_last`, the relative homotopy
lifting problem of dimension `k + 2` reduces to `leftMappingSpaceQCatMap F x₀ x_last` of
dimension `k + 1`. -/
private lemma relativeHomotopyLift_of_d0_const
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    (k : ℕ)
    (fX : (SSet.boundary.{u} (k + 2) : SSet.{u}) ⟶ X.obj)
    (g₀ : (Δ[k + 2] : SSet.{u}) ⟶ Y.obj)
    (hcompat : fX ≫ F.hom = (SSet.boundary.{u} (k + 2)).ι ≫ g₀)
    (x_last : X.obj _⦋0⦌)
    (hd0 : SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX = SSet.const x_last) :
    ∃ (lX : (Δ[k + 2] : SSet.{u}) ⟶ X.obj)
      (K : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj),
      (SSet.boundary.{u} (k + 2)).ι ≫ lX = fX ∧
      K ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom ∧
      K ≫ internalHomEdgeEval₁ Y.obj = g₀ ∧
      (SSet.boundary.{u} (k + 2)).ι ≫ K =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom) := by
  let x₀ : X.obj _⦋0⦌ := SSet.yonedaEquiv
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
      SSet.boundary.ι (1 : Fin (k + 3)) ≫ fX)
  let y₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
  let y_last : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x_last
  have hbd_compat : ∀ (a b : Fin (k + 3)) (hab : a < b),
      SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ SSet.boundary.ι a =
        SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ SSet.boundary.ι b := by
    intro a b hab
    apply (cancel_mono (SSet.boundary.{u} (k + 2)).ι).1
    simp only [Category.assoc, SSet.boundary.ι_ι]
    change SSet.stdSimplex.map (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) ≫
        SSet.stdSimplex.map (SimplexCategory.δ a) =
      SSet.stdSimplex.map (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) ≫
        SSet.stdSimplex.map (SimplexCategory.δ b)
    rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    congr 1; ext i
    change (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i)).val =
      (b.succAbove ((a.castPred (Fin.ne_last_of_lt hab)).succAbove i)).val
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred] at hab ⊢
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hface_v0 : ∀ j : Fin (k + 2),
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
          SSet.boundary.ι j.succ ≫ fX =
        endpointVertex X.obj x₀ := by
    intro j
    have hx0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
        SSet.boundary.ι (1 : Fin (k + 3)) ≫ fX = endpointVertex X.obj x₀ := by
      apply SSet.yonedaEquiv.injective
      change x₀ = X.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₀
      have h1 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [h1, op_id, X.obj.map_id]; rfl
    by_cases hj : j = 0
    · subst hj; exact hx0
    · have h1lt : (1 : Fin (k + 3)) < j.succ := by
        simp only [Fin.lt_def, Fin.val_one, Fin.val_succ]
        have : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        omega
      have hc1 : SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋k⦌ 0 ≫
            SimplexCategory.δ ((1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt h1lt)) := by
        ext a
        have hpos : (0 : Fin (k + 1)).castSucc < (1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt h1lt) := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]; simp
        change 0 = (((1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt h1lt)).succAbove 0).val
        rw [Fin.succAbove_of_castSucc_lt _ _ hpos]; rfl
      have hc2 : SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋k⦌ 0 ≫
            SimplexCategory.δ (j.succ.pred (Fin.ne_zero_of_lt h1lt)) := by
        ext a
        have hpos : (0 : Fin (k + 1)).castSucc < j.succ.pred (Fin.ne_zero_of_lt h1lt) := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_pred, Fin.val_succ, Fin.val_zero]
          have : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          omega
        change 0 = ((j.succ.pred (Fin.ne_zero_of_lt h1lt)).succAbove 0).val
        rw [Fin.succAbove_of_castSucc_lt _ _ hpos]; rfl
      rw [hc1, SSet.stdSimplex.map_comp, Category.assoc]
      change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0) ≫
          SSet.stdSimplex.δ ((1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt h1lt)) ≫
          SSet.boundary.ι j.succ ≫ fX = _
      rw [← Category.assoc (SSet.stdSimplex.δ _),
        ← hbd_compat (1 : Fin (k + 3)) j.succ h1lt, Category.assoc, ← Category.assoc]
      change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (j.succ.pred (Fin.ne_zero_of_lt h1lt)))) ≫
          SSet.boundary.ι (1 : Fin (k + 3)) ≫ fX = _
      rw [← SSet.stdSimplex.map_comp, ← hc2]
      exact hx0
  have hface_d0 : ∀ j : Fin (k + 2),
      SSet.stdSimplex.δ (0 : Fin (k + 2)) ≫ SSet.boundary.ι j.succ ≫ fX = SSet.const x_last := by
    intro j
    have h0lt : (0 : Fin (k + 3)) < j.succ := Fin.succ_pos j
    have h0eq : (0 : Fin (k + 3)).castPred (Fin.ne_last_of_lt h0lt) = 0 := by
      ext; simp
    rw [← Category.assoc, ← h0eq, ← hbd_compat 0 j.succ h0lt, Category.assoc, hd0]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last =
      X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last
    rfl
  have hg0_v0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ 0) ≫ g₀ =
      endpointVertex Y.obj y₀ := by
    have hc : SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 ≫ SimplexCategory.δ (1 : Fin (k + 3)) := by
      ext a
      have hpos : (0 : Fin (k + 2)).castSucc < (1 : Fin (k + 3)) := by
        rw [Fin.lt_def, Fin.val_castSucc]; simp
      change 0 = ((1 : Fin (k + 3)).succAbove 0).val
      rw [Fin.succAbove_of_castSucc_lt _ _ hpos]; rfl
    rw [hc, SSet.stdSimplex.map_comp, Category.assoc]
    change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
        SSet.stdSimplex.δ (1 : Fin (k + 3)) ≫ g₀ = _
    rw [← SSet.boundary.ι_ι_assoc (1 : Fin (k + 3)), ← hcompat, ← Category.assoc,
      ← Category.assoc, Category.assoc (SSet.stdSimplex.map _)]
    change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
        SSet.boundary.ι (0 : Fin (k + 2)).succ ≫ fX) ≫ F.hom = _
    rw [hface_v0 0]
    apply SSet.yonedaEquiv.injective
    simp [endpointVertex, y₀]
  have hg0_d0 : SSet.stdSimplex.δ (0 : Fin (k + 3)) ≫ g₀ = SSet.const y_last := by
    rw [← SSet.boundary.ι_ι_assoc (0 : Fin (k + 3)), ← hcompat, ← Category.assoc, hd0]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change F.hom.app U (X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last) =
      Y.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (F.hom.app (op ⦋0⦌) x_last)
    exact NatTrans.naturality_apply F.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last
  -- Build `g₀_L : Δ[k + 1] ⟶ leftMappingSpace Y.obj y₀ y_last`
  let g₀_u : (underSlice Y.obj y₀).obj (op ⦋k + 1⦌) :=
    underSliceSimplexOfCone Y.obj y₀ g₀ hg0_v0
  let g₀_L : (Δ[k + 1] : SSet.{u}) ⟶ leftMappingSpace Y.obj y₀ y_last :=
    pullback.lift (SSet.yonedaEquiv.symm g₀_u) (toDeltaZero _) (by
      rw [← underSliceSimplexToCone_d0' Y.obj y₀ g₀_u,
        underSliceSimplexToCone_ofCone, hg0_d0]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change Y.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y_last =
        Y.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y_last; rfl)
  -- Build `fX_L_face j : Δ[k] ⟶ leftMappingSpace X.obj x₀ x_last` for `j : Fin (k + 2)`
  let fX_u_face : Fin (k + 2) → (underSlice X.obj x₀).obj (op ⦋k⦌) := fun j ↦
    underSliceSimplexOfCone X.obj x₀ (SSet.boundary.ι j.succ ≫ fX) (hface_v0 j)
  let fX_L_face : Fin (k + 2) → ((Δ[k] : SSet.{u}) ⟶ leftMappingSpace X.obj x₀ x_last) :=
    fun j ↦ pullback.lift (SSet.yonedaEquiv.symm (fX_u_face j)) (toDeltaZero _) (by
      rw [← underSliceSimplexToCone_d0' X.obj x₀ (fX_u_face j),
        underSliceSimplexToCone_ofCone, hface_d0 j]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last =
        X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last; rfl)
  -- Assemble `fX_L : ∂Δ[k + 1] ⟶ leftMappingSpace X.obj x₀ x_last`
  have hfX_L_exists : ∃ fX_L : (SSet.boundary.{u} (k + 1) : SSet.{u}) ⟶
      leftMappingSpace X.obj x₀ x_last,
      ∀ j : Fin (k + 2), SSet.boundary.ι j ≫ fX_L = fX_L_face j := by
    cases k with
    | zero =>
      refine ⟨boundaryOneDesc (fX_L_face 0) (fX_L_face 1), fun j ↦ ?_⟩
      fin_cases j
      · exact boundaryOneDesc_ι₀ _ _
      · exact boundaryOneDesc_ι₁ _ _
    | succ k' =>
      have hf_compat : ∀ (a b : Fin (k' + 3)) (hab : a < b),
          SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ fX_L_face a =
            SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ fX_L_face b := by
        intro a b hab
        apply pullback.hom_ext
        · simp only [Category.assoc, fX_L_face, pullback.lift_fst]
          apply SSet.yonedaEquiv.injective
          apply underSliceSimplexToCone_injective X.obj x₀
          change underSliceSimplexToCone X.obj x₀ (SSet.yonedaEquiv
              (SSet.stdSimplex.map (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) ≫
                SSet.yonedaEquiv.symm (fX_u_face a))) =
            underSliceSimplexToCone X.obj x₀ (SSet.yonedaEquiv
              (SSet.stdSimplex.map (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) ≫
                SSet.yonedaEquiv.symm (fX_u_face b)))
          rw [← yonedaEquiv_symm_map_eq' (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))),
            ← yonedaEquiv_symm_map_eq' (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))),
            Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            underSliceSimplexToCone_map', underSliceSimplexToCone_map',
            underSliceSimplexToCone_ofCone, underSliceSimplexToCone_ofCone]
          have h1 : CoherentNerveMappingComparison.initialAdjoinHom
              (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) =
              SimplexCategory.δ (b.succ.pred (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.mpr hab))) := by
            ext i
            cases i using Fin.cases with
            | zero =>
              have hpos : (0 : Fin (k' + 2)).castSucc <
                  b.succ.pred (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.mpr hab)) := by
                rw [Fin.lt_def, Fin.val_castSucc, Fin.val_pred, Fin.val_succ, Fin.val_zero]
                rw [Fin.lt_def] at hab
                omega
              change 0 = (((b.succ.pred _).succAbove 0)).val
              rw [Fin.succAbove_of_castSucc_lt _ _ hpos]; rfl
            | succ i' =>
              change ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i').val + 1 =
                ((b.succ.pred (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.mpr hab))).succAbove
                  i'.succ).val
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred]
              split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
          have h2 : CoherentNerveMappingComparison.initialAdjoinHom
              (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) =
              SimplexCategory.δ
                (a.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.mpr hab))) := by
            ext i
            cases i using Fin.cases with
            | zero =>
              have hpos : (0 : Fin (k' + 2)).castSucc <
                  a.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.mpr hab)) := by
                rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ, Fin.val_zero]
                omega
              change 0 =
                (((a.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.mpr hab))).succAbove
                  0)).val
              rw [Fin.succAbove_of_castSucc_lt _ _ hpos]; rfl
            | succ i' =>
              change ((a.castPred (Fin.ne_last_of_lt hab)).succAbove i').val + 1 =
                ((a.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.mpr hab))).succAbove
                  i'.succ).val
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred]
              split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
          rw [h1, h2]
          change SSet.stdSimplex.δ _ ≫ SSet.boundary.ι a.succ ≫ fX =
            SSet.stdSimplex.δ _ ≫ SSet.boundary.ι b.succ ≫ fX
          rw [← Category.assoc, ← Category.assoc,
            hbd_compat a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab)]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      exact ⟨boundaryDesc fX_L_face hf_compat, fun j ↦ boundaryDesc_ι fX_L_face hf_compat j⟩
  obtain ⟨fX_L, hfX_L⟩ := hfX_L_exists
  have hcompat_L : fX_L ≫ (leftMappingSpaceQCatMap F x₀ x_last).hom =
      (SSet.boundary.{u} (k + 1)).ι ≫ g₀_L := by
    apply SSet.boundary.hom_ext
    intro j
    change SSet.boundary.ι j ≫ fX_L ≫ leftMappingSpaceMap F.hom x₀ x_last =
      SSet.boundary.ι j ≫ (SSet.boundary.{u} (k + 1)).ι ≫ g₀_L
    rw [← Category.assoc, hfX_L j, ← Category.assoc, SSet.boundary.ι_ι]
    apply pullback.hom_ext
    · simp only [leftMappingSpaceMap, leftMappingSpaceToUnderSlice, fX_L_face, g₀_L,
        Category.assoc, pullback.lift_fst]
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      apply underSliceSimplexToCone_injective Y.obj y₀
      have hmap_lhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (fX_u_face j) ≫ underSliceMap F.hom x₀) =
          (underSliceMap F.hom x₀).app (op ⦋k⦌) (fX_u_face j) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hmap_rhs : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm g₀_u) =
          (underSlice Y.obj y₀).map (SimplexCategory.δ j).op g₀_u := by
        change SSet.yonedaEquiv
          (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ SSet.yonedaEquiv.symm g₀_u) = _
        rw [← yonedaEquiv_symm_map_eq' (SimplexCategory.δ j), Equiv.apply_symm_apply]
      rw [hmap_lhs, hmap_rhs, underSliceSimplexToCone_naturality',
        underSliceSimplexToCone_map', underSliceSimplexToCone_ofCone, underSliceSimplexToCone_ofCone]
      have hδ : CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j) =
          SimplexCategory.δ j.succ := by
        ext i
        cases i using Fin.cases with
        | zero =>
          change 0 = (j.succ.succAbove 0).val
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]; rfl
        | succ i' =>
          change (j.succAbove i').val + 1 = (j.succ.succAbove i'.succ).val
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
      rw [hδ]
      change SSet.boundary.ι j.succ ≫ fX ≫ F.hom = SSet.stdSimplex.δ j.succ ≫ g₀
      rw [hcompat, ← Category.assoc, SSet.boundary.ι_ι]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  -- Lift in `leftMappingSpaceQCatMap F x₀ x_last`
  obtain ⟨lX_L_raw, K_L_raw, hlX_L_bd, hKL_0, hKL_1, hKL_bd⟩ :=
    leftMappingSpaceQCatMap_relativeHomotopyLift F hX hY hlocal x₀ x_last (k + 1)
      fX_L g₀_L hcompat_L
  let lX_L : (Δ[k + 1] : SSet.{u}) ⟶ leftMappingSpace X.obj x₀ x_last := lX_L_raw
  let K_L : (Δ[k + 1] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (leftMappingSpace Y.obj y₀ y_last) := K_L_raw
  change (SSet.boundary.{u} (k + 1)).ι ≫ lX_L = fX_L at hlX_L_bd
  change K_L ≫ internalHomEdgeEval₀ (leftMappingSpace Y.obj y₀ y_last) =
    lX_L ≫ leftMappingSpaceMap F.hom x₀ x_last at hKL_0
  change K_L ≫ internalHomEdgeEval₁ (leftMappingSpace Y.obj y₀ y_last) = g₀_L at hKL_1
  change (SSet.boundary.{u} (k + 1)).ι ≫ K_L =
    constantInternalHomFamily (A := (Δ[1] : SSet.{u}))
      (fX_L ≫ leftMappingSpaceMap F.hom x₀ x_last) at hKL_bd
  -- Transport `lX_L` and `K_L` back to `X` and `Y`
  let lX_u : (underSlice X.obj x₀).obj (op ⦋k + 1⦌) :=
    SSet.yonedaEquiv (lX_L ≫ leftMappingSpaceToUnderSlice X.obj x₀ x_last)
  let lX : (Δ[k + 2] : SSet.{u}) ⟶ X.obj := underSliceSimplexToCone X.obj x₀ lX_u
  let K_u : (Δ[k + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (underSlice Y.obj y₀) :=
    K_L ≫ (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Y.obj y₀ y_last)
  let K : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    coneHomotopyOfUnderSliceHomotopy Y.obj y₀ K_u
  refine ⟨lX, K, ?_, ?_, ?_, ?_⟩
  · -- `(∂Δ[k + 2]).ι ≫ lX = fX`
    apply SSet.boundary.hom_ext
    intro j
    cases j using Fin.cases with
    | zero =>
      change SSet.boundary.ι (0 : Fin (k + 3)) ≫ (SSet.boundary.{u} (k + 2)).ι ≫ lX =
        SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX
      rw [← Category.assoc, SSet.boundary.ι_ι, hd0]
      dsimp only [lX]
      rw [underSliceSimplexToCone_d0' X.obj x₀ lX_u, Equiv.symm_apply_apply, Category.assoc]
      dsimp only [leftMappingSpaceToUnderSlice]
      rw [pullback.condition]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last =
        X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last; rfl
    | succ j' =>
      change SSet.boundary.ι j'.succ ≫ (SSet.boundary.{u} (k + 2)).ι ≫ lX =
        SSet.boundary.ι j'.succ ≫ fX
      rw [← Category.assoc, SSet.boundary.ι_ι]
      have hδ : CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.δ j') =
          SimplexCategory.δ j'.succ := by
        ext i
        cases i using Fin.cases with
        | zero =>
          change 0 = (j'.succ.succAbove 0).val
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j')]; rfl
        | succ i' =>
          change (j'.succAbove i').val + 1 = (j'.succ.succAbove i'.succ).val
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
      dsimp only [lX]
      change SSet.stdSimplex.map (SimplexCategory.δ j'.succ) ≫ _ = _
      rw [← hδ, ← underSliceSimplexToCone_map' X.obj x₀ (SimplexCategory.δ j') lX_u]
      have hu_eq : (underSlice X.obj x₀).map (SimplexCategory.δ j').op lX_u = fX_u_face j' := by
        apply SSet.yonedaEquiv.symm.injective
        rw [yonedaEquiv_symm_map_eq' (SimplexCategory.δ j') lX_u, Equiv.symm_apply_apply,
          ← Category.assoc]
        change (SSet.stdSimplex.δ j' ≫ lX_L) ≫ leftMappingSpaceToUnderSlice X.obj x₀ x_last = _
        rw [← SSet.boundary.ι_ι j', Category.assoc, Category.assoc,
          ← Category.assoc (SSet.boundary.{u} (k + 1)).ι, hlX_L_bd,
          ← Category.assoc, hfX_L j']
        exact pullback.lift_fst _ _ _
      rw [hu_eq, underSliceSimplexToCone_ofCone]
  · -- `K ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom`
    dsimp only [K]
    rw [coneHomotopyOfUnderSliceHomotopy_eval₀]
    have hev0 : K_u ≫ internalHomEdgeEval₀ (underSlice Y.obj y₀) =
        SSet.yonedaEquiv.symm ((underSliceMap F.hom x₀).app (op ⦋k + 1⦌) lX_u) := by
      dsimp only [K_u]
      have hnat : (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Y.obj y₀ y_last) ≫
          internalHomEdgeEval₀ (underSlice Y.obj y₀) =
          internalHomEdgeEval₀ (leftMappingSpace Y.obj y₀ y_last) ≫
            leftMappingSpaceToUnderSlice Y.obj y₀ y_last := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro φ; rfl
      rw [Category.assoc, hnat, ← Category.assoc, hKL_0, Category.assoc]
      have hcomm : leftMappingSpaceMap F.hom x₀ x_last ≫
          leftMappingSpaceToUnderSlice Y.obj y₀ y_last =
          leftMappingSpaceToUnderSlice X.obj x₀ x_last ≫ underSliceMap F.hom x₀ :=
        pullback.lift_fst _ _ _
      rw [hcomm, ← Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rw [hev0, Equiv.apply_symm_apply, underSliceSimplexToCone_naturality']
  · -- `K ≫ internalHomEdgeEval₁ Y.obj = g₀`
    dsimp only [K]
    rw [coneHomotopyOfUnderSliceHomotopy_eval₁]
    have hev1 : K_u ≫ internalHomEdgeEval₁ (underSlice Y.obj y₀) =
        SSet.yonedaEquiv.symm g₀_u := by
      dsimp only [K_u]
      have hnat : (ihom (Δ[1] : SSet.{u})).map (leftMappingSpaceToUnderSlice Y.obj y₀ y_last) ≫
          internalHomEdgeEval₁ (underSlice Y.obj y₀) =
          internalHomEdgeEval₁ (leftMappingSpace Y.obj y₀ y_last) ≫
            leftMappingSpaceToUnderSlice Y.obj y₀ y_last := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro φ; rfl
      rw [Category.assoc, hnat, ← Category.assoc, hKL_1]
      exact pullback.lift_fst _ _ _
    rw [hev1, Equiv.apply_symm_apply, underSliceSimplexToCone_ofCone]
  · -- `(∂Δ[k + 2]).ι ≫ K = constantInternalHomFamily (fX ≫ F.hom)`
    apply SSet.boundary.hom_ext
    intro j
    cases j using Fin.cases with
    | zero =>
      change SSet.boundary.ι (0 : Fin (k + 3)) ≫ (SSet.boundary.{u} (k + 2)).ι ≫ K =
        SSet.boundary.ι (0 : Fin (k + 3)) ≫
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      have hrhs : SSet.boundary.ι (0 : Fin (k + 3)) ≫
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom) =
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (SSet.const y_last) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left]
        unfold constantInternalHomFamily
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, ← Category.assoc]
        have hsnd : (Δ[1] : SSet.{u}) ◁ SSet.boundary.ι (0 : Fin (k + 3)) ≫
            SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u})
              (SSet.boundary.{u} (k + 2) : SSet.{u}) =
            SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫
              SSet.boundary.ι (0 : Fin (k + 3)) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl
        rw [hsnd, Category.assoc, ← Category.assoc (SSet.boundary.ι (0 : Fin (k + 3))), hd0]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        change F.hom.app U (X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last) =
          Y.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (F.hom.app (op ⦋0⦌) x_last)
        exact NatTrans.naturality_apply F.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last
      rw [hrhs]
      exact coneHomotopyOfUnderSliceHomotopy_δ₀ Y.obj y₀ y_last K_L
    | succ j' =>
      change SSet.boundary.ι j'.succ ≫ (SSet.boundary.{u} (k + 2)).ι ≫ K =
        SSet.boundary.ι j'.succ ≫
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      let u_j : (underSlice Y.obj y₀).obj (op ⦋k⦌) :=
        (underSliceMap F.hom x₀).app (op ⦋k⦌) (fX_u_face j')
      have hj' : SSet.stdSimplex.δ j' ≫ K_u =
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm u_j) := by
        dsimp only [K_u]
        rw [← Category.assoc, ← SSet.boundary.ι_ι j', Category.assoc, Category.assoc,
          ← Category.assoc (SSet.boundary.{u} (k + 1)).ι, hKL_bd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
        unfold constantInternalHomFamily
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        have hsnd : (Δ[1] : SSet.{u}) ◁ SSet.boundary.ι j' ≫
            SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u})
              (SSet.boundary.{u} (k + 1) : SSet.{u}) =
            SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
              SSet.boundary.ι j' := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl
        rw [← Category.assoc, ← Category.assoc, hsnd, Category.assoc, Category.assoc]
        have h1 : (SSet.boundary.ι j' ≫ fX_L) ≫
            leftMappingSpaceMap F.hom x₀ x_last ≫
            leftMappingSpaceToUnderSlice Y.obj y₀ y_last = SSet.yonedaEquiv.symm u_j := by
          rw [hfX_L j']
          have hcomm : leftMappingSpaceMap F.hom x₀ x_last ≫
              leftMappingSpaceToUnderSlice Y.obj y₀ y_last =
              leftMappingSpaceToUnderSlice X.obj x₀ x_last ≫ underSliceMap F.hom x₀ :=
            pullback.lift_fst _ _ _
          rw [hcomm, ← Category.assoc]
          have hfst : fX_L_face j' ≫ leftMappingSpaceToUnderSlice X.obj x₀ x_last =
              SSet.yonedaEquiv.symm (fX_u_face j') := pullback.lift_fst _ _ _
          rw [hfst]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [Category.assoc fX_L, ← Category.assoc (SSet.boundary.ι j') fX_L, h1]
      rw [coneHomotopyOfUnderSliceHomotopy_δ_succ Y.obj y₀ K_u j' u_j hj']
      have hcone : underSliceSimplexToCone Y.obj y₀ u_j =
          SSet.boundary.ι j'.succ ≫ fX ≫ F.hom := by
        dsimp only [u_j]
        rw [underSliceSimplexToCone_naturality', underSliceSimplexToCone_ofCone, Category.assoc]
      rw [hcone]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl

/-- Simplicial cosimplicial face compatibility `δ (b - 1) ≫ δ a = δ a ≫ δ b` for `a < b`. -/
private lemma stdSimplex_δ_comp_δ {n : ℕ} (a b : Fin (n + 3)) (hab : a < b) :
    SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ SSet.stdSimplex.δ a =
      SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ SSet.stdSimplex.δ b := by
  change SSet.stdSimplex.map (SimplexCategory.δ (b.pred (Fin.ne_zero_of_lt hab))) ≫
      SSet.stdSimplex.map (SimplexCategory.δ a) =
    SSet.stdSimplex.map (SimplexCategory.δ (a.castPred (Fin.ne_last_of_lt hab))) ≫
      SSet.stdSimplex.map (SimplexCategory.δ b)
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1; ext i
  change (a.succAbove ((b.pred (Fin.ne_zero_of_lt hab)).succAbove i)).val =
    (b.succAbove ((a.castPred (Fin.ne_last_of_lt hab)).succAbove i)).val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred] at hab ⊢
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Boundary face compatibility `δ (b - 1) ≫ boundary.ι a = δ a ≫ boundary.ι b` for `a < b`. -/
private lemma boundary_ι_compat {n : ℕ} (a b : Fin (n + 3)) (hab : a < b) :
    SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫
        (SSet.boundary.ι (n := n + 1) a : (Δ[n + 1] : SSet.{u}) ⟶ (SSet.boundary.{u} (n + 2))) =
      SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫
        (SSet.boundary.ι (n := n + 1) b : (Δ[n + 1] : SSet.{u}) ⟶ (SSet.boundary.{u} (n + 2))) := by
  apply (cancel_mono (SSet.boundary.{u} (n + 2)).ι).1
  simp only [Category.assoc, SSet.boundary.ι_ι]
  exact stdSimplex_δ_comp_δ a b hab

/-- Cosimplicial identity `δ j ≫ σ (last (n + 1)) = σ (last n) ≫ δ j` for `j < n + 1`. -/
private lemma stdSimplex_δ_comp_σ_last_of_lt {n : ℕ} (j : Fin (n + 3)) (hj : j.val < n + 1) :
    SSet.stdSimplex.δ j ≫ SSet.stdSimplex.σ (Fin.last (n + 1)) =
      SSet.stdSimplex.σ (Fin.last n) ≫ SSet.stdSimplex.δ ⟨j.val, by omega⟩ := by
  change SSet.stdSimplex.map (SimplexCategory.δ j) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (Fin.last (n + 1))) =
    SSet.stdSimplex.map (SimplexCategory.σ (Fin.last n)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ ⟨j.val, by omega⟩)
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1; ext a
  change ((Fin.last (n + 1)).predAbove (j.succAbove a)).val =
    ((⟨j.val, by omega⟩ : Fin (n + 2)).succAbove ((Fin.last n).predAbove a)).val
  simp only [Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs <;>
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred, Fin.val_pred] at * <;>
    (split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred, Fin.val_pred] at *) <;>
    omega

/-- Cosimplicial identity `δ j ≫ σ (last n) = 𝟙` when `n ≤ j`. -/
private lemma stdSimplex_δ_comp_σ_last_eq_id {n : ℕ} (j : Fin (n + 2)) (hj : n ≤ j.val) :
    SSet.stdSimplex.δ j ≫ SSet.stdSimplex.σ (Fin.last n) = 𝟙 (Δ[n] : SSet.{u}) := by
  rw [← SSet.stdSimplex.map_id]
  change SSet.stdSimplex.map (SimplexCategory.δ j) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (Fin.last n)) =
    SSet.stdSimplex.map (𝟙 ⦋n⦌)
  rw [← SSet.stdSimplex.map_comp]
  congr 1; ext a
  change ((Fin.last n).predAbove (j.succAbove a)).val = a.val
  by_cases h1 : a.castSucc < j
  · simp only [Fin.succAbove, h1, ↓reduceIte, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_last]
    simp only [Fin.lt_def, Fin.val_castSucc] at h1
    have h2 : ¬ n < a.val := by omega
    simp only [h2, ↓reduceDIte, Fin.coe_castPred, Fin.val_castSucc]
  · simp only [Fin.succAbove, h1, ↓reduceIte, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last]
    simp only [Fin.lt_def, Fin.val_castSucc] at h1
    have h2 : n < a.val + 1 := by omega
    simp only [h2, ↓reduceDIte, Fin.val_pred, Fin.val_succ]
    omega

/-- Paired endpoint evaluation `(eval₀, eval₁) : ihom Δ[1] Q ⟶ Q ⊗ Q`. -/
private def internalHomEdgeEvalPair (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q) ⟶ Q ⊗ Q :=
  CartesianMonoidalCategory.lift (internalHomEdgeEval₀ Q) (internalHomEdgeEval₁ Q)

private instance internalHomEdgeEvalPair_innerFibration (Q : SSet.{u}) [SSet.Quasicategory Q] :
    SSet.InnerFibration (internalHomEdgeEvalPair Q) := by
  let iso0 : ((ihom (Δ[0] : SSet.{u})).obj Q) ≅ Q := ihomDeltaZeroIso Q
  have hevalPair_fac :
      endpointEvaluation Q ≫ (iso0.hom ⊗ₘ iso0.hom) = internalHomEdgeEvalPair Q := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [internalHomEdgeEvalPair, endpointEvaluation, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      have hnat0 : MonoidalClosed.uncurry
          (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Q) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q) =
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Q := by
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
      rw [Category.id_comp] at hnat0
      have hnat := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, s)) hnat0
      have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      refine hnat.trans ?_
      change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), s) = _
      rw [h1]; rfl
    · simp only [internalHomEdgeEvalPair, endpointEvaluation, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.lift_snd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      have hnat0 : MonoidalClosed.uncurry
          (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Q) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
          (SSet.stdSimplex.δ (0 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Q := by
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
      rw [Category.id_comp] at hnat0
      have hnat := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, s)) hnat0
      have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      refine hnat.trans ?_
      change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), s) = _
      rw [h1]; rfl
  rw [← hevalPair_fac]
  have : SSet.InnerFibration (iso0.hom ⊗ₘ iso0.hom) := ⟨SSet.innerFibrations.of_isIso _⟩
  exact ⟨SSet.innerFibrations.comp_mem _ _ SSet.InnerFibration.mem SSet.InnerFibration.mem⟩

private lemma comp_constantInternalHomFamily' {A B C Q : SSet.{u}} (f : A ⟶ B) (g : B ⟶ Q) :
    f ≫ constantInternalHomFamily (A := C) g = constantInternalHomFamily (A := C) (f ≫ g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  unfold constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl

private lemma constantInternalHomFamily_eval₀' {B Q : SSet.{u}} (g : B ⟶ Q) :
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) g ≫ internalHomEdgeEval₀ Q = g := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have h := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry (SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B ≫ g)))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x)
  exact h

private lemma constantInternalHomFamily_eval₁' {B Q : SSet.{u}} (g : B ⟶ Q) :
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) g ≫ internalHomEdgeEval₁ Q = g := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have h := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry (SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B ≫ g)))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x)
  exact h

/-- Single inductive pinching step in dimension `k + 2`: replaces `(fX, g₀)` with `(f'X, g'₀)`
whose `d₀` face is pinched one step closer to the last vertex (`σ (last k) ≫ δ 0 ≫ d₀ fX`),
and transfers any relative homotopy lift of `(f'X, g'₀)` back to `(fX, g₀)` via inner horn
filling in `X` and `ihom Δ[1] Y` over `internalHomEdgeEvalPair Y`. -/
private lemma relativeHomotopyLift_pinch_step
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (k : ℕ)
    (fX : (SSet.boundary.{u} (k + 2) : SSet.{u}) ⟶ X.obj)
    (g₀ : (Δ[k + 2] : SSet.{u}) ⟶ Y.obj)
    (hcompat : fX ≫ F.hom = (SSet.boundary.{u} (k + 2)).ι ≫ g₀) :
    ∃ (f'X : (SSet.boundary.{u} (k + 2) : SSet.{u}) ⟶ X.obj)
      (g'₀ : (Δ[k + 2] : SSet.{u}) ⟶ Y.obj),
      f'X ≫ F.hom = (SSet.boundary.{u} (k + 2)).ι ≫ g'₀ ∧
      SSet.boundary.ι (0 : Fin (k + 3)) ≫ f'X =
        SSet.stdSimplex.σ (Fin.last k) ≫ SSet.stdSimplex.δ (0 : Fin (k + 2)) ≫
          SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX ∧
      ((∃ (l'X : (Δ[k + 2] : SSet.{u}) ⟶ X.obj)
          (K' : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj),
          (SSet.boundary.{u} (k + 2)).ι ≫ l'X = f'X ∧
          K' ≫ internalHomEdgeEval₀ Y.obj = l'X ≫ F.hom ∧
          K' ≫ internalHomEdgeEval₁ Y.obj = g'₀ ∧
          (SSet.boundary.{u} (k + 2)).ι ≫ K' =
            constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (f'X ≫ F.hom)) →
       (∃ (lX : (Δ[k + 2] : SSet.{u}) ⟶ X.obj)
          (K : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj),
          (SSet.boundary.{u} (k + 2)).ι ≫ lX = fX ∧
          K ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom ∧
          K ≫ internalHomEdgeEval₁ Y.obj = g₀ ∧
          (SSet.boundary.{u} (k + 2)).ι ≫ K =
            constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom))) := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  have hg₀_face : ∀ j : Fin (k + 3), SSet.stdSimplex.δ j ≫ g₀ = SSet.boundary.ι j ≫ fX ≫ F.hom := by
    intro j
    rw [← SSet.boundary.ι_ι j, Category.assoc, ← hcompat]
  -- Step 1: Fill Λ[k + 2, 1] in X to obtain `sX : Δ[k + 2] ⟶ X.obj`
  obtain ⟨sX, hsX⟩ := fillInnerHorn' (n := k) (Q := X.obj) (1 : Fin (k + 3))
    (by simp [Fin.lt_def])
    (by simp [Fin.lt_def, Fin.val_last])
    (fun j _ ↦ SSet.boundary.ι j ≫ fX)
    (fun a b _ _ hab ↦ by rw [← Category.assoc, ← Category.assoc, boundary_ι_compat a b hab])
  -- Step 2: Fill Λ[k + 3, 1] in Y to obtain `σY : Δ[k + 3] ⟶ Y.obj`
  let FY : ∀ j : Fin (k + 4), j ≠ (1 : Fin (k + 4)) → ((Δ[k + 2] : SSet.{u}) ⟶ Y.obj) :=
    fun j _ ↦
      if h1 : j.val < k + 2 then
        SSet.stdSimplex.σ (Fin.last (k + 1)) ≫ SSet.boundary.ι ⟨j.val, by omega⟩ ≫ fX ≫ F.hom
      else if h2 : j.val = k + 2 then
        g₀
      else
        sX ≫ F.hom
  have hFY_compat : ∀ (a b : Fin (k + 4)) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a < b),
      SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ FY a ha =
        SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ FY b hb := by
    intro a b ha hb hab
    have hab_val : a.val < b.val := hab
    have ha_ne1 : a.val ≠ 1 := fun h ↦ ha (Fin.ext h)
    dsimp only [FY]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1'' _
    · -- a < k + 2, b < k + 2
      rw [← Category.assoc (SSet.stdSimplex.δ (b.pred _)),
        stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.val_pred]; omega),
        ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
        stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.coe_castPred]; omega),
        Category.assoc, Category.assoc]
      congr 1
      have hlt : (⟨a.val, by omega⟩ : Fin (k + 3)) < ⟨b.val, by omega⟩ := hab_val
      have hpred :
          (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by simp [Fin.val_pred]; omega⟩ : Fin (k + 2)) =
          (⟨b.val, by omega⟩ : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred]
      have hcast :
          (⟨(a.castPred (Fin.ne_last_of_lt hab)).val, by simp [Fin.coe_castPred]; omega⟩ :
            Fin (k + 2)) =
          (⟨a.val, by omega⟩ : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by
        ext; simp [Fin.coe_castPred]
      rw [hpred, hcast, ← Category.assoc (SSet.stdSimplex.δ _), boundary_ι_compat _ _ hlt,
        Category.assoc]
    · -- a < k + 2, b = k + 2
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp,
        hg₀_face]
      congr 2
    · -- a < k + 2, b = k + 3
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp,
        ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
        hsX (a.castPred (Fin.ne_last_of_lt hab)) (by
          intro h; apply ha_ne1
          have := congrArg Fin.val h; simp [Fin.coe_castPred] at this; exact this),
        Category.assoc]
      congr 2
    · omega
    · omega
    · -- a = k + 2, b = k + 3
      have h1 : b.pred (Fin.ne_zero_of_lt hab) = a.castPred (Fin.ne_last_of_lt hab) := by
        ext; simp [Fin.val_pred, Fin.coe_castPred]; omega
      rw [h1, hg₀_face, ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)), hsX _ (by
        intro h; have := congrArg Fin.val h; simp [Fin.coe_castPred, ha2] at this),
        Category.assoc]
    · omega
    · omega
    · omega
  obtain ⟨σY, hσY⟩ := fillInnerHorn' (n := k + 1) (Q := Y.obj) (1 : Fin (k + 4))
    (by simp [Fin.lt_def])
    (by simp [Fin.lt_def, Fin.val_last])
    FY hFY_compat
  let g'₀ : (Δ[k + 2] : SSet.{u}) ⟶ Y.obj := SSet.stdSimplex.δ (1 : Fin (k + 4)) ≫ σY
  -- Step 3: Build `f'X : ∂Δ[k + 2] ⟶ X.obj`
  let f'X_face : Fin (k + 3) → ((Δ[k + 1] : SSet.{u}) ⟶ X.obj) := fun j ↦
    if h0 : j.val = 0 then
      SSet.stdSimplex.σ (Fin.last k) ≫ SSet.stdSimplex.δ (0 : Fin (k + 2)) ≫
        SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX
    else if h1 : j.val < k + 1 then
      SSet.stdSimplex.σ (Fin.last k) ≫ SSet.stdSimplex.δ ⟨1, by omega⟩ ≫
        SSet.boundary.ι ⟨j.val + 1, by omega⟩ ≫ fX
    else if h2 : j.val = k + 1 then
      SSet.boundary.ι (1 : Fin (k + 3)) ≫ fX
    else
      SSet.stdSimplex.δ (1 : Fin (k + 3)) ≫ sX
  have hf'X_compat : ∀ (a b : Fin (k + 3)) (hab : a < b),
      SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ f'X_face a =
        SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ f'X_face b := by
    intro a b hab
    have hab_val : a.val < b.val := hab
    dsimp only [f'X_face]
    split_ifs with ha0 hb0 hb1 hb2 ha1 hb0' hb1' hb2' ha2 hb0'' hb1'' hb2''
    · omega
    · -- a = 0, 0 < b < k + 1 (so k ≥ 1)
      cases k with
      | zero => omega
      | succ k' =>
        rw [← Category.assoc (SSet.stdSimplex.δ (b.pred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.val_pred]; omega),
          ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.coe_castPred]; omega),
          Category.assoc, Category.assoc]
        congr 1
        have hlt1 : (0 : Fin (k' + 4)) < ⟨b.val + 1, by omega⟩ :=
          show 0 < b.val + 1 by omega
        have ha0' : (⟨(a.castPred (Fin.ne_last_of_lt hab)).val, by
            simp [Fin.coe_castPred]; omega⟩ : Fin (k' + 2)) = 0 := by
          ext; simp [Fin.coe_castPred, ha0]
        have h1 : SSet.stdSimplex.δ (0 : Fin (k' + 2)) ≫
            SSet.stdSimplex.δ (⟨1, by omega⟩ : Fin (k' + 3)) =
            SSet.stdSimplex.δ (0 : Fin (k' + 2)) ≫ SSet.stdSimplex.δ (0 : Fin (k' + 3)) :=
          (stdSimplex_δ_comp_δ (0 : Fin (k' + 3)) (1 : Fin (k' + 3)) (by simp)).symm
        have h0eq : (0 : Fin (k' + 4)).castPred (Fin.ne_last_of_lt hlt1) = 0 := by ext; simp
        have hrhs : SSet.stdSimplex.δ (0 : Fin (k' + 3)) ≫
              SSet.boundary.ι (⟨b.val + 1, by omega⟩ : Fin (k' + 4)) =
            SSet.stdSimplex.δ ((⟨b.val + 1, by omega⟩ : Fin (k' + 4)).pred
              (Fin.ne_zero_of_lt hlt1)) ≫ SSet.boundary.ι (0 : Fin (k' + 4)) := by
          rw [← h0eq, ← boundary_ι_compat (0 : Fin (k' + 4)) ⟨b.val + 1, by omega⟩ hlt1]
        rw [ha0', ← Category.assoc (SSet.stdSimplex.δ (0 : Fin (k' + 2))), h1, Category.assoc,
          ← Category.assoc (SSet.stdSimplex.δ (0 : Fin (k' + 3)))
            (SSet.boundary.ι ⟨b.val + 1, by omega⟩),
          hrhs]
        simp only [Category.assoc]
        rw [← Category.assoc (SSet.stdSimplex.δ _),
          ← Category.assoc (SSet.stdSimplex.δ (0 : Fin (k' + 2)))]
        congr 1
        have hlt2 : (0 : Fin (k' + 3)) < (⟨b.val + 1, by omega⟩ : Fin (k' + 4)).pred
            (Fin.ne_zero_of_lt hlt1) :=
          show 0 < b.val by omega
        have h2 := stdSimplex_δ_comp_δ (0 : Fin (k' + 3))
          ((⟨b.val + 1, by omega⟩ : Fin (k' + 4)).pred (Fin.ne_zero_of_lt hlt1)) hlt2
        have hp1 : (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by
            simp [Fin.val_pred]; omega⟩ : Fin (k' + 2)) =
            ((⟨b.val + 1, by omega⟩ : Fin (k' + 4)).pred (Fin.ne_zero_of_lt hlt1)).pred
              (Fin.ne_zero_of_lt hlt2) := by
          ext; simp [Fin.val_pred]
        have hp2 : (0 : Fin (k' + 3)).castPred (Fin.ne_last_of_lt hlt2) = 0 := by ext; simp
        rw [hp1, ← hp2]
        exact h2
    · -- a = 0, b = k + 1
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp]
      have hlt : (0 : Fin (k + 3)) < 1 := by simp
      have h := boundary_ι_compat (0 : Fin (k + 3)) 1 hlt
      have hp1 : (0 : Fin (k + 2)) = (1 : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp
      have hp2 : a.castPred (Fin.ne_last_of_lt hab) =
          (0 : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by
        ext; simp [ha0]
      rw [hp1, hp2, ← Category.assoc, ← Category.assoc, h]
    · -- a = 0, b = k + 2
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp]
      have hlt : (0 : Fin (k + 3)) < 1 := by simp
      have h := stdSimplex_δ_comp_δ (0 : Fin (k + 3)) 1 hlt
      rw [← Category.assoc (SSet.stdSimplex.δ (a.castPred _))]
      have hca : a.castPred (Fin.ne_last_of_lt hab) =
          (0 : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by
        ext; simp [ha0]
      have hp1 : (1 : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) = 0 := by ext; simp
      rw [hca, ← h, Category.assoc, hsX 0 (by simp)]
      rw [hp1]
    · omega
    · -- 0 < a < b < k + 1 (so k ≥ 2)
      cases k with
      | zero => omega
      | succ k' =>
        rw [← Category.assoc (SSet.stdSimplex.δ (b.pred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.val_pred]; omega),
          ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.coe_castPred]; omega),
          Category.assoc, Category.assoc]
        congr 1
        have hlt_b : (⟨1, by omega⟩ : Fin (k' + 3)) < ⟨b.val, by omega⟩ :=
          show 1 < b.val by omega
        have hlt_ab : (⟨a.val + 1, by omega⟩ : Fin (k' + 4)) < ⟨b.val + 1, by omega⟩ :=
          show a.val + 1 < b.val + 1 by omega
        rw [← Category.assoc (SSet.stdSimplex.δ _),
          ← Category.assoc (SSet.stdSimplex.δ (⟨(a.castPred _).val, _⟩ : Fin (k' + 2)))]
        have hL : SSet.stdSimplex.δ
              (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by simp [Fin.val_pred]; omega⟩ :
                Fin (k' + 2)) ≫
            SSet.stdSimplex.δ (⟨1, by omega⟩ : Fin (k' + 3)) =
            SSet.stdSimplex.δ (⟨1, by omega⟩ : Fin (k' + 2)) ≫
            SSet.stdSimplex.δ (⟨b.val, by omega⟩ : Fin (k' + 3)) := by
          have h := stdSimplex_δ_comp_δ (⟨1, by omega⟩ : Fin (k' + 3)) ⟨b.val, by omega⟩ hlt_b
          have hp1 : (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by simp [Fin.val_pred]; omega⟩ :
              Fin (k' + 2)) = (⟨b.val, by omega⟩ : Fin (k' + 3)).pred (Fin.ne_zero_of_lt hlt_b) := by
            ext; simp [Fin.val_pred]
          have hp2 : (⟨1, by omega⟩ : Fin (k' + 2)) =
              (⟨1, by omega⟩ : Fin (k' + 3)).castPred (Fin.ne_last_of_lt hlt_b) := by
            ext; simp
          rw [hp1, hp2]; exact h
        rw [hL, Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (⟨b.val, by omega⟩ : Fin (k' + 3)))]
        have hbc := boundary_ι_compat (⟨a.val + 1, by omega⟩ : Fin (k' + 4)) ⟨b.val + 1, by omega⟩ hlt_ab
        have hbp : (⟨b.val, by omega⟩ : Fin (k' + 3)) =
            (⟨b.val + 1, by omega⟩ : Fin (k' + 4)).pred (Fin.ne_zero_of_lt hlt_ab) := by
          ext; simp [Fin.val_pred]
        rw [hbp, hbc]
        simp only [Category.assoc]
        rw [← Category.assoc (SSet.stdSimplex.δ (⟨1, by omega⟩ : Fin (k' + 2))),
          ← Category.assoc (SSet.stdSimplex.δ (⟨(a.castPred (Fin.ne_last_of_lt hab)).val,
            by simp [Fin.coe_castPred]; omega⟩ : Fin (k' + 2)))]
        congr 1
        have hlt1a : (⟨1, by omega⟩ : Fin (k' + 3)) < ⟨a.val + 1, by omega⟩ :=
          show 1 < a.val + 1 by omega
        have h := stdSimplex_δ_comp_δ (⟨1, by omega⟩ : Fin (k' + 3)) ⟨a.val + 1, by omega⟩ hlt1a
        have hp1 : (⟨1, by omega⟩ : Fin (k' + 2)) =
            (⟨1, by omega⟩ : Fin (k' + 3)).castPred (Fin.ne_last_of_lt hlt1a) := by
          ext; simp
        have hp2 : (⟨a.val + 1, by omega⟩ : Fin (k' + 4)).castPred (Fin.ne_last_of_lt hlt_ab) =
            ⟨a.val + 1, by omega⟩ := by
          ext; simp
        have hp3 : (⟨(a.castPred (Fin.ne_last_of_lt hab)).val, by
            simp [Fin.coe_castPred]; omega⟩ : Fin (k' + 2)) =
            (⟨a.val + 1, by omega⟩ : Fin (k' + 3)).pred (Fin.ne_zero_of_lt hlt1a) := by
          ext; simp [Fin.val_pred]
        rw [hp1, hp2, hp3]; exact h.symm
    · -- 0 < a < k + 1, b = k + 1
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp]
      have hlt : (1 : Fin (k + 3)) < ⟨a.val + 1, by omega⟩ := show 1 < a.val + 1 by omega
      have h := boundary_ι_compat (1 : Fin (k + 3)) ⟨a.val + 1, by omega⟩ hlt
      have hp1 : (⟨1, by omega⟩ : Fin (k + 2)) =
          (1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by ext; simp
      have hp2 : a.castPred (Fin.ne_last_of_lt hab) =
          (⟨a.val + 1, by omega⟩ : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred]
      rw [hp1, hp2, ← Category.assoc, ← Category.assoc, h.symm]
    · -- 0 < a < k + 1, b = k + 2
      rw [← Category.assoc,
        stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp]
      have hlt : (1 : Fin (k + 3)) < ⟨a.val + 1, by omega⟩ := show 1 < a.val + 1 by omega
      have h := stdSimplex_δ_comp_δ (1 : Fin (k + 3)) ⟨a.val + 1, by omega⟩ hlt
      rw [← Category.assoc (SSet.stdSimplex.δ (a.castPred _))]
      have hca : a.castPred (Fin.ne_last_of_lt hab) =
          (⟨a.val + 1, by omega⟩ : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.coe_castPred, Fin.val_pred]
      rw [hca, h, Category.assoc, hsX ⟨a.val + 1, by omega⟩ (by
        intro heq; have := congrArg Fin.val heq; simp at this; omega)]
      have hp1 : (⟨1, by omega⟩ : Fin (k + 2)) =
          (1 : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by ext; simp
      rw [hp1]
    · omega
    · omega
    · omega
    · -- a = k + 1, b = k + 2
      have hlt : (1 : Fin (k + 3)) < Fin.last (k + 2) := by simp [Fin.lt_def, Fin.val_last]
      have h := stdSimplex_δ_comp_δ (1 : Fin (k + 3)) (Fin.last (k + 2)) hlt
      rw [← Category.assoc (SSet.stdSimplex.δ (a.castPred _))]
      have hca : a.castPred (Fin.ne_last_of_lt hab) =
          (Fin.last (k + 2) : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.coe_castPred, Fin.val_pred, Fin.val_last]; omega
      rw [hca, h, Category.assoc, hsX (Fin.last (k + 2)) (by
        intro heq; have := congrArg Fin.val heq; simp [Fin.val_last] at this)]
      have hb1 : b.pred (Fin.ne_zero_of_lt hab) =
          (Fin.last (k + 2) : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred, Fin.val_last]; omega
      rw [hb1, ← Category.assoc, boundary_ι_compat (1 : Fin (k + 3)) (Fin.last (k + 2)) hlt,
        Category.assoc]
    · omega
    · omega
    · omega
    · omega
  let f'X : (SSet.boundary.{u} (k + 2) : SSet.{u}) ⟶ X.obj :=
    boundaryDesc f'X_face hf'X_compat
  have hf'X_ι : ∀ j : Fin (k + 3), SSet.boundary.ι j ≫ f'X = f'X_face j :=
    fun j ↦ boundaryDesc_ι f'X_face hf'X_compat j
  have hcompat' : f'X ≫ F.hom = (SSet.boundary.{u} (k + 2)).ι ≫ g'₀ := by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc, hf'X_ι j, ← Category.assoc, SSet.boundary.ι_ι]
    dsimp only [g'₀, f'X_face]
    split_ifs with h0 h1 h2
    · -- j = 0
      have hlt : (0 : Fin (k + 4)) < 1 := by simp [Fin.lt_def]
      have h := stdSimplex_δ_comp_δ (0 : Fin (k + 4)) 1 hlt
      have hj0 : j = (0 : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) := by
        ext; simp [Fin.coe_castPred, h0]
      rw [hj0, ← Category.assoc _ (SSet.stdSimplex.δ (1 : Fin (k + 4))), ← h, Category.assoc _ _ σY,
        hσY 0 (by simp)]
      dsimp only [FY]
      rw [dite_eq_left (by simp),
        ← Category.assoc (SSet.stdSimplex.δ ((1 : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt))),
        stdSimplex_δ_comp_σ_last_of_lt _ (by simp)]
      simp only [Category.assoc]
      rfl
    · -- 0 < j < k + 1
      have hlt : (1 : Fin (k + 4)) < ⟨j.val + 1, by omega⟩ := show 1 < j.val + 1 by omega
      have h := stdSimplex_δ_comp_δ (1 : Fin (k + 4)) ⟨j.val + 1, by omega⟩ hlt
      have hj : j = (⟨j.val + 1, by omega⟩ : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred]
      have h_rhs : SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ (1 : Fin (k + 4)) =
          SSet.stdSimplex.δ ((1 : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt)) ≫
          SSet.stdSimplex.δ ⟨j.val + 1, by omega⟩ := by
        exact (congrArg (fun x ↦ SSet.stdSimplex.δ x ≫ SSet.stdSimplex.δ (1 : Fin (k + 4))) hj).trans h
      rw [← Category.assoc _ (SSet.stdSimplex.δ (1 : Fin (k + 4))), h_rhs, Category.assoc _ _ σY,
        hσY ⟨j.val + 1, by omega⟩ (by
          intro heq; have := congrArg Fin.val heq; simp at this; omega)]
      dsimp only [FY]
      rw [dite_eq_left (by simp; omega),
        ← Category.assoc (SSet.stdSimplex.δ ((1 : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt))),
        stdSimplex_δ_comp_σ_last_of_lt _ (by simp; omega)]
      simp only [Category.assoc]
      rfl
    · -- j = k + 1
      have hlt : (1 : Fin (k + 4)) < ⟨k + 2, by omega⟩ := show 1 < k + 2 by omega
      have h := stdSimplex_δ_comp_δ (1 : Fin (k + 4)) ⟨k + 2, by omega⟩ hlt
      have hj : j = (⟨k + 2, by omega⟩ : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred, h2]
      rw [hj, ← Category.assoc _ (SSet.stdSimplex.δ (1 : Fin (k + 4))), h, Category.assoc _ _ σY,
        hσY ⟨k + 2, by omega⟩ (by
          intro heq; have := congrArg Fin.val heq; simp at this)]
      dsimp only [FY]
      rw [dite_eq_right (by simp), dite_eq_left (by simp), hg₀_face]
      have h1 : (1 : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) = 1 := by ext; simp
      rw [h1, Category.assoc]
    · -- j = k + 2
      have hlt : (1 : Fin (k + 4)) < Fin.last (k + 3) := by simp [Fin.lt_def, Fin.val_last]
      have h := stdSimplex_δ_comp_δ (1 : Fin (k + 4)) (Fin.last (k + 3)) hlt
      have hj : j = (Fin.last (k + 3) : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
        ext; simp [Fin.val_pred, Fin.val_last]; omega
      rw [hj, ← Category.assoc _ (SSet.stdSimplex.δ (1 : Fin (k + 4))), h, Category.assoc _ _ σY,
        hσY (Fin.last (k + 3)) (by
          intro heq; have := congrArg Fin.val heq; simp [Fin.val_last] at this)]
      dsimp only [FY]
      rw [dite_eq_right (by simp [Fin.val_last]), dite_eq_right (by simp [Fin.val_last]),
        ← Category.assoc]
      have h1 : (1 : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) = 1 := by ext; simp
      rw [h1]
  refine ⟨f'X, g'₀, hcompat', ?_, ?_⟩
  · rw [hf'X_ι (0 : Fin (k + 3))]
    dsimp only [f'X_face]
    rw [dite_eq_left (by simp)]
  · rintro ⟨l'X, K', hl'X_bd, hK'_0, hK'_1, hK'_bd⟩
    have hl'X_face : ∀ j : Fin (k + 3), SSet.stdSimplex.δ j ≫ l'X = f'X_face j := by
      intro j
      rw [← SSet.boundary.ι_ι j, Category.assoc, hl'X_bd, hf'X_ι j]
    have hK'_face : ∀ j : Fin (k + 3), SSet.stdSimplex.δ j ≫ K' =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (f'X_face j ≫ F.hom) := by
      intro j
      rw [← SSet.boundary.ι_ι j, Category.assoc, hK'_bd, comp_constantInternalHomFamily',
        ← Category.assoc, hf'X_ι j]
    -- Step 4a: Fill Λ[k + 3, k + 2] in X to obtain `σX` and `lX := d_{k + 2} σX`
    let mIdx : Fin (k + 4) := ⟨k + 2, by omega⟩
    let GX : ∀ j : Fin (k + 4), j ≠ mIdx → ((Δ[k + 2] : SSet.{u}) ⟶ X.obj) :=
      fun j _ ↦
        if h1 : j.val = 1 then
          l'X
        else if h2 : j.val < k + 2 then
          SSet.stdSimplex.σ (Fin.last (k + 1)) ≫ SSet.boundary.ι ⟨j.val, by omega⟩ ≫ fX
        else
          sX
    have hGX_compat : ∀ (a b : Fin (k + 4)) (ha : a ≠ mIdx) (hb : b ≠ mIdx) (hab : a < b),
        SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ GX a ha =
          SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ GX b hb := by
      intro a b ha hb hab
      have hab_val : a.val < b.val := hab
      have ha_nem : a.val ≠ k + 2 := fun h ↦ ha (Fin.ext h)
      have hb_nem : b.val ≠ k + 2 := fun h ↦ hb (Fin.ext h)
      dsimp only [GX]
      split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1'' hb2''
      · omega
      · -- a = 1, 1 < b < k + 2
        rw [hl'X_face (b.pred (Fin.ne_zero_of_lt hab))]
        dsimp only [f'X_face]
        rw [dite_eq_right (by simp [Fin.val_pred]; omega),
          dite_eq_left (by simp [Fin.val_pred]; omega),
          ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.coe_castPred, ha1]; omega),
          Category.assoc]
        have hp1 : (⟨(a.castPred (Fin.ne_last_of_lt hab)).val, by
            simp [Fin.coe_castPred, ha1]⟩ : Fin (k + 2)) = ⟨1, by omega⟩ := by
          ext; simp [ha1]
        have hp2 : (⟨(b.pred (Fin.ne_zero_of_lt hab)).val + 1, by
            simp [Fin.val_pred]; omega⟩ : Fin (k + 3)) = ⟨b.val, by omega⟩ := by
          ext; simp [Fin.val_pred]; omega
        rw [hp1, hp2]
      · -- a = 1, b = k + 3
        rw [hl'X_face (b.pred (Fin.ne_zero_of_lt hab))]
        dsimp only [f'X_face]
        rw [dite_eq_right (by simp [Fin.val_pred]; omega),
          dite_eq_right (by simp [Fin.val_pred]; omega),
          dite_eq_right (by simp [Fin.val_pred]; omega)]
        have hp1 : a.castPred (Fin.ne_last_of_lt hab) = 1 := by ext; simp [ha1]
        rw [hp1]
      · -- a = 0, b = 1
        rw [hl'X_face (a.castPred (Fin.ne_last_of_lt hab))]
        dsimp only [f'X_face]
        have ha_val0 : a.val = 0 := by omega
        rw [dite_eq_left (by simp [Fin.coe_castPred, ha_val0]),
          ← Category.assoc (SSet.stdSimplex.δ (b.pred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.val_pred, hb1']),
          Category.assoc]
        have hbp : (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by simp [Fin.val_pred, hb1']⟩ :
            Fin (k + 2)) = 0 := by
          ext; simp [Fin.val_pred, hb1']
        have ha0 : (⟨a.val, by omega⟩ : Fin (k + 3)) = 0 := by ext; exact ha_val0
        rw [hbp, ha0]
      · -- a < k + 2 (a ≠ 1), b < k + 2 (b ≠ 1)
        rw [← Category.assoc (SSet.stdSimplex.δ (b.pred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.val_pred]; omega),
          ← Category.assoc (SSet.stdSimplex.δ (a.castPred _)),
          stdSimplex_δ_comp_σ_last_of_lt _ (by simp [Fin.coe_castPred]; omega),
          Category.assoc, Category.assoc]
        congr 1
        have hlt : (⟨a.val, by omega⟩ : Fin (k + 3)) < ⟨b.val, by omega⟩ := hab_val
        have hpred :
            (⟨(b.pred (Fin.ne_zero_of_lt hab)).val, by simp [Fin.val_pred]; omega⟩ : Fin (k + 2)) =
            (⟨b.val, by omega⟩ : Fin (k + 3)).pred (Fin.ne_zero_of_lt hlt) := by
          ext; simp [Fin.val_pred]
        have hcast :
            (⟨(a.castPred (Fin.ne_last_of_lt hab)).val, by simp [Fin.coe_castPred]; omega⟩ :
              Fin (k + 2)) =
            (⟨a.val, by omega⟩ : Fin (k + 3)).castPred (Fin.ne_last_of_lt hlt) := by
          ext; simp [Fin.coe_castPred]
        rw [hpred, hcast, ← Category.assoc, ← Category.assoc, boundary_ι_compat _ _ hlt]
      · -- a < k + 2 (a ≠ 1), b = k + 3
        rw [← Category.assoc,
          stdSimplex_δ_comp_σ_last_eq_id _ (by simp [Fin.val_pred]; omega), Category.id_comp,
          hsX (a.castPred (Fin.ne_last_of_lt hab)) (by
            intro h; apply ha1
            have := congrArg Fin.val h; simp [Fin.coe_castPred] at this; exact this)]
        congr 1
      · omega
      · omega
      · omega
    obtain ⟨σX, hσX⟩ := fillInnerHorn' (n := k + 1) (Q := X.obj) mIdx
      (by simp [mIdx, Fin.lt_def])
      (by simp [mIdx, Fin.lt_def, Fin.val_last])
      GX hGX_compat
    let lX : (Δ[k + 2] : SSet.{u}) ⟶ X.obj := SSet.stdSimplex.δ mIdx ≫ σX
    have hlX_bd : (SSet.boundary.{u} (k + 2)).ι ≫ lX = fX := by
      apply SSet.boundary.hom_ext; intro j
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [lX]
      by_cases hj : j.val < k + 2
      · have hlt : (⟨j.val, by omega⟩ : Fin (k + 4)) < mIdx := by simp [mIdx, Fin.lt_def, hj]
        have h := stdSimplex_δ_comp_δ (⟨j.val, by omega⟩ : Fin (k + 4)) mIdx hlt
        have hj_eq : j = (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) := by
          ext; simp [Fin.coe_castPred]
        rw [hj_eq, ← Category.assoc, ← h, Category.assoc,
          hσX ⟨j.val, by omega⟩ (by intro heq; have := congrArg Fin.val heq; simp [mIdx] at this; omega)]
        dsimp only [GX]
        by_cases hj1 : j.val = 1
        · rw [dite_eq_left hj1, hl'X_face]
          dsimp only [f'X_face]
          rw [dite_eq_right (by simp [mIdx, Fin.val_pred]),
            dite_eq_right (by simp [mIdx, Fin.val_pred]),
            dite_eq_left (by simp [mIdx, Fin.val_pred])]
          have h1 : (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) = 1 := by
            ext; simp [hj1]
          rw [h1]
        · rw [dite_eq_right hj1, dite_eq_left hj, ← Category.assoc,
            stdSimplex_δ_comp_σ_last_eq_id _ (by simp [mIdx, Fin.val_pred]), Category.id_comp]
          have h1 : (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) =
              ⟨j.val, by omega⟩ := by ext; simp
          rw [h1]
      · -- j = k + 2
        have hlt : mIdx < Fin.last (k + 3) := by simp [mIdx, Fin.lt_def, Fin.val_last]
        have h := stdSimplex_δ_comp_δ mIdx (Fin.last (k + 3)) hlt
        have hj_eq : j = (Fin.last (k + 3) : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
          ext; simp [Fin.val_pred, Fin.val_last]; omega
        rw [hj_eq, ← Category.assoc, h, Category.assoc,
          hσX (Fin.last (k + 3)) (by intro heq; have := congrArg Fin.val heq; simp [mIdx, Fin.val_last] at this)]
        dsimp only [GX]
        rw [dite_eq_right (by simp [Fin.val_last]), dite_eq_right (by simp [Fin.val_last]),
          hsX _ (by intro heq; have := congrArg Fin.val heq; simp [mIdx, Fin.coe_castPred] at this)]
        have hlast : mIdx.castPred (Fin.ne_last_of_lt hlt) =
            (Fin.last (k + 3) : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
          ext; simp [mIdx, Fin.val_pred, Fin.val_last]
        rw [hlast]
    -- Step 4b: Fill Λ[k + 3, k + 2] in `ihom Δ[1] Y` over `internalHomEdgeEvalPair Y`
    let H_face : ∀ j : Fin (k + 4), j ≠ mIdx →
        ((Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj) :=
      fun j hj ↦
        if h1 : j.val = 1 then
          K'
        else
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (GX j hj ≫ F.hom)
    have hH_compat : ∀ (a b : Fin (k + 4)) (ha : a ≠ mIdx) (hb : b ≠ mIdx) (hab : a < b),
        SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ H_face a ha =
          SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ H_face b hb := by
      intro a b ha hb hab
      have hGX := hGX_compat a b ha hb hab
      dsimp only [H_face]
      split_ifs with ha1 hb1 hb1'
      · omega
      · rw [hK'_face, comp_constantInternalHomFamily', ← Category.assoc]
        congr 1
        have h1 : f'X_face (b.pred (Fin.ne_zero_of_lt hab)) =
            SSet.stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab)) ≫ GX a ha := by
          dsimp only [GX]; rw [dite_eq_left ha1, hl'X_face]
        rw [h1, hGX]
      · rw [hK'_face, comp_constantInternalHomFamily', ← Category.assoc]
        congr 1
        have h1 : f'X_face (a.castPred (Fin.ne_last_of_lt hab)) =
            SSet.stdSimplex.δ (a.castPred (Fin.ne_last_of_lt hab)) ≫ GX b hb := by
          dsimp only [GX]; rw [dite_eq_left hb1', hl'X_face]
        rw [h1, hGX]
      · rw [comp_constantInternalHomFamily', comp_constantInternalHomFamily',
          ← Category.assoc, ← Category.assoc, hGX]
    let basePair : (Δ[k + 3] : SSet.{u}) ⟶ Y.obj ⊗ Y.obj :=
      CartesianMonoidalCategory.lift (σX ≫ F.hom) σY
    have hH_over : ∀ (j : Fin (k + 4)) (hj : j ≠ mIdx),
        H_face j hj ≫ internalHomEdgeEvalPair Y.obj = SSet.stdSimplex.δ j ≫ basePair := by
      intro j hj
      apply CartesianMonoidalCategory.hom_ext
      · simp only [internalHomEdgeEvalPair, basePair, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        dsimp only [H_face]
        split_ifs with hj1
        · rw [hK'_0, ← Category.assoc, hσX j hj]
          dsimp only [GX]; rw [dite_eq_left hj1]
        · rw [constantInternalHomFamily_eval₀', ← Category.assoc, hσX j hj]
      · simp only [internalHomEdgeEvalPair, basePair, Category.assoc,
          CartesianMonoidalCategory.lift_snd]
        dsimp only [H_face]
        split_ifs with hj1
        · rw [hK'_1]
          dsimp only [g'₀]
          have hj1' : j = 1 := Fin.ext hj1
          rw [hj1']
        · rw [constantInternalHomFamily_eval₁', hσY j (fun h ↦ hj1 (congrArg Fin.val h))]
          dsimp only [GX, FY]
          rw [dite_eq_right hj1]
          split_ifs with hj2 hj3
          · rw [Category.assoc, Category.assoc]
          · exfalso; exact hj (Fin.ext hj3)
          · rfl
    obtain ⟨σH, hσH_over, hσH_face⟩ := fillInnerHornOver (internalHomEdgeEvalPair Y.obj)
      (n := k + 1) mIdx
      (by simp [mIdx, Fin.lt_def])
      (by simp [mIdx, Fin.lt_def, Fin.val_last])
      H_face hH_compat basePair hH_over
    let K : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
      SSet.stdSimplex.δ mIdx ≫ σH
    refine ⟨lX, K, hlX_bd, ?_, ?_, ?_⟩
    · -- `K ≫ eval₀ = lX ≫ F.hom`
      dsimp only [K, lX]
      have h0 : σH ≫ internalHomEdgeEval₀ Y.obj = σX ≫ F.hom := by
        have := congrArg (· ≫ CartesianMonoidalCategory.fst Y.obj Y.obj) hσH_over
        simpa only [internalHomEdgeEvalPair, basePair, Category.assoc,
          CartesianMonoidalCategory.lift_fst] using this
      rw [Category.assoc, h0, Category.assoc]
    · -- `K ≫ eval₁ = g₀`
      dsimp only [K]
      have h1 : σH ≫ internalHomEdgeEval₁ Y.obj = σY := by
        have := congrArg (· ≫ CartesianMonoidalCategory.snd Y.obj Y.obj) hσH_over
        simpa only [internalHomEdgeEvalPair, basePair, Category.assoc,
          CartesianMonoidalCategory.lift_snd] using this
      rw [Category.assoc, h1, hσY mIdx (by intro h; have := congrArg Fin.val h; simp [mIdx] at this)]
      dsimp only [FY]
      rw [dite_eq_right (by simp [mIdx]), dite_eq_left (by simp [mIdx])]
    · -- `(∂Δ[k + 2]).ι ≫ K = constantInternalHomFamily (fX ≫ F.hom)`
      apply SSet.boundary.hom_ext; intro j
      rw [← Category.assoc, SSet.boundary.ι_ι, comp_constantInternalHomFamily', ← Category.assoc]
      by_cases hj : j.val < k + 2
      · have hlt : (⟨j.val, by omega⟩ : Fin (k + 4)) < mIdx := by simp [mIdx, Fin.lt_def, hj]
        have h := stdSimplex_δ_comp_δ (⟨j.val, by omega⟩ : Fin (k + 4)) mIdx hlt
        have hj_eq : j = (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) := by
          ext; simp [Fin.coe_castPred]
        rw [hj_eq, ← h, Category.assoc,
          hσH_face ⟨j.val, by omega⟩
            (by intro heq; have := congrArg Fin.val heq; simp [mIdx] at this; omega)]
        dsimp only [H_face]
        by_cases hj1 : j.val = 1
        · rw [dite_eq_left hj1, hK'_face]
          dsimp only [f'X_face]
          rw [dite_eq_right (by simp [mIdx, Fin.val_pred]),
            dite_eq_right (by simp [mIdx, Fin.val_pred]),
            dite_eq_left (by simp [mIdx, Fin.val_pred])]
          have h1 : (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) = 1 := by
            ext; simp [hj1]
          rw [h1, Category.assoc]
        · rw [dite_eq_right hj1, comp_constantInternalHomFamily']
          dsimp only [GX]
          rw [dite_eq_right hj1, dite_eq_left hj, ← Category.assoc, ← Category.assoc,
            stdSimplex_δ_comp_σ_last_eq_id _ (by simp [mIdx, Fin.val_pred]), Category.id_comp,
            Category.assoc]
          have h1 : (⟨j.val, by omega⟩ : Fin (k + 4)).castPred (Fin.ne_last_of_lt hlt) =
              ⟨j.val, by omega⟩ := by ext; simp
          rw [h1]
      · -- j = k + 2
        have hlt : mIdx < Fin.last (k + 3) := by simp [mIdx, Fin.lt_def, Fin.val_last]
        have h := stdSimplex_δ_comp_δ mIdx (Fin.last (k + 3)) hlt
        have hj_eq : j = (Fin.last (k + 3) : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
          ext; simp [Fin.val_pred, Fin.val_last]; omega
        rw [hj_eq, h, Category.assoc,
          hσH_face (Fin.last (k + 3))
            (by intro heq; have := congrArg Fin.val heq; simp [mIdx, Fin.val_last] at this)]
        dsimp only [H_face, GX]
        rw [dite_eq_right (by simp [Fin.val_last]), dite_eq_right (by simp [Fin.val_last]),
          dite_eq_right (by simp [Fin.val_last]), comp_constantInternalHomFamily', ← Category.assoc,
          hsX _ (by intro heq; have := congrArg Fin.val heq; simp [mIdx, Fin.coe_castPred] at this)]
        have hlast : mIdx.castPred (Fin.ne_last_of_lt hlt) =
            (Fin.last (k + 3) : Fin (k + 4)).pred (Fin.ne_zero_of_lt hlt) := by
          ext; simp [mIdx, Fin.val_pred, Fin.val_last]
        rw [hlast, Category.assoc]

/-- One step of the pinching endomorphism on `⦋k + 1⦌`: `i ↦ min (i + 1) (k + 1)`. -/
private def pinchStepHom (k : ℕ) : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋k + 1⦌ :=
  SimplexCategory.σ (Fin.last k) ≫ SimplexCategory.δ (0 : Fin (k + 2))

private lemma pinchStepHom_val (k : ℕ) (i : Fin (k + 2)) :
    ((pinchStepHom k).toOrderHom i).val = min (i.val + 1) (k + 1) := by
  change ((0 : Fin (k + 2)).succAbove ((Fin.last k).predAbove i)).val = min (i.val + 1) (k + 1)
  rw [Fin.succAbove_zero, Fin.val_succ]
  by_cases hi : i.val ≤ k
  · have h1 : ¬ (Fin.last k).castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
    simp only [Fin.predAbove, h1, ↓reduceDIte, Fin.coe_castPred]
    omega
  · have h1 : (Fin.last k).castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
    simp only [Fin.predAbove, h1, ↓reduceDIte, Fin.val_pred]
    omega

/-- `r`-fold iterate of `pinchStepHom k`, sending `i ↦ min (i + r) (k + 1)`. -/
private def pinchIterHom (k : ℕ) : ℕ → ((⦋k + 1⦌ : SimplexCategory) ⟶ ⦋k + 1⦌)
  | 0 => 𝟙 ⦋k + 1⦌
  | r + 1 => pinchStepHom k ≫ pinchIterHom k r

private lemma pinchIterHom_val (k r : ℕ) (i : Fin (k + 2)) :
    ((pinchIterHom k r).toOrderHom i).val = min (i.val + r) (k + 1) := by
  induction r generalizing i with
  | zero =>
    change i.val = min (i.val + 0) (k + 1)
    omega
  | succ r ih =>
    change ((pinchIterHom k r).toOrderHom ((pinchStepHom k).toOrderHom i)).val = _
    rw [ih, pinchStepHom_val]
    omega

private lemma pinchIterHom_full (k : ℕ) :
    pinchIterHom k (k + 1) =
      SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1)) := by
  ext i
  rw [pinchIterHom_val]
  change min (i.val + (k + 1)) (k + 1) = (Fin.last (k + 1)).val
  simp only [Fin.val_last]
  omega

/-- Relative homotopy lifting in every dimension `k + 2` (`m ≥ 2`) under
`EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem relativeHomotopyLift_ge_two
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) (k : ℕ) :
    RelativeHomotopyLiftAt F (k + 2) := by
  have hpinch : ∀ (d : ℕ), d ≤ k + 1 →
      ∀ (fX : (SSet.boundary.{u} (k + 2) : SSet.{u}) ⟶ X.obj)
        (g₀ : (Δ[k + 2] : SSet.{u}) ⟶ Y.obj),
        fX ≫ F.hom = (SSet.boundary.{u} (k + 2)).ι ≫ g₀ →
        (∃ u : (Δ[k + 1] : SSet.{u}) ⟶ X.obj,
          SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX =
            SSet.stdSimplex.map (pinchIterHom k (k + 1 - d)) ≫ u) →
        ∃ (lX : (Δ[k + 2] : SSet.{u}) ⟶ X.obj)
          (K : (Δ[k + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj),
          (SSet.boundary.{u} (k + 2)).ι ≫ lX = fX ∧
          K ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom ∧
          K ≫ internalHomEdgeEval₁ Y.obj = g₀ ∧
          (SSet.boundary.{u} (k + 2)).ι ≫ K =
            constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom) := by
    intro d
    induction d with
    | zero =>
      intro _ fX g₀ hcompat ⟨u, hu⟩
      simp only [Nat.sub_zero, pinchIterHom_full, SSet.stdSimplex.map_comp, Category.assoc] at hu
      let x_last : X.obj _⦋0⦌ := SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) ≫ u)
      have hd0 : SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX = SSet.const x_last := by
        rw [hu]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have hz : (SSet.stdSimplex.map (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0)).app U z =
            (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          apply SSet.stdSimplex.ext; intro i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) ≫ u).app U
            ((SSet.stdSimplex.map (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0)).app U z) =
          X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x_last
        rw [hz, NatTrans.naturality_apply]
        rfl
      exact relativeHomotopyLift_of_d0_const F hX hY hlocal k fX g₀ hcompat x_last hd0
    | succ d ih =>
      intro hd fX g₀ hcompat ⟨u, hu⟩
      obtain ⟨f'X, g'₀, hcompat', hd0', hback⟩ := relativeHomotopyLift_pinch_step F k fX g₀ hcompat
      apply hback
      apply ih (by omega) f'X g'₀ hcompat'
      refine ⟨u, ?_⟩
      rw [hd0', hu]
      have hsub : k + 1 - d = (k + 1 - (d + 1)) + 1 := by omega
      rw [hsub]
      change (SSet.stdSimplex.map (SimplexCategory.σ (Fin.last k)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (k + 2)))) ≫
          SSet.stdSimplex.map (pinchIterHom k (k + 1 - (d + 1))) ≫ u =
        SSet.stdSimplex.map (pinchStepHom k ≫ pinchIterHom k (k + 1 - (d + 1))) ≫ u
      rw [← SSet.stdSimplex.map_comp, ← Category.assoc, ← SSet.stdSimplex.map_comp]
      rfl
  intro fX g₀ hcompat
  exact hpinch (k + 1) le_rfl fX g₀ hcompat
    ⟨SSet.boundary.ι (0 : Fin (k + 3)) ≫ fX, by
      simp [pinchIterHom]⟩

/-- Relative homotopy lifting in every dimension `n + 3` (`m ≥ 3`) under
`EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem relativeHomotopyLift_ge_three
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) (n : ℕ) :
    RelativeHomotopyLiftAt F (n + 3) :=
  relativeHomotopyLift_ge_two F hX hY hlocal (n + 1)

/-! ## Section 5: Unconditional `EndpointFiberRecognitionContract` -/

/-- Unconditional positive-dimensional boundary lifting for `counitMappingCylinderProj F`
under `EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem endpointFiberMappingCylinderPosBoundaryLiftContract :
    EndpointFiberMappingCylinderPosBoundaryLiftContract.{u} :=
  endpointFiberMappingCylinderPosBoundaryLiftContract_of_dimThreeRelativeHomotopyLift
    (fun F hX hY hlocal n ↦ relativeHomotopyLift_ge_three F hX hY hlocal n)

/-- Unconditional `EndpointFiberRecognitionContract`: a functor `F : X ⟶ Y` between
quasicategories that is essentially surjective on objects and induces bicategorical equivalences
on all endpoint fibers `endpointFiber X x y ⟶ endpointFiber Y (F x) (F y)` is a bicategorical
equivalence. -/
theorem endpointFiberRecognitionContract :
    EndpointFiberRecognitionContract.{u} :=
  endpointFiberRecognitionContract_of_posBoundaryLifts
    endpointFiberMappingCylinderPosBoundaryLiftContract

end LeanLCAExactChallenge.Infinity
