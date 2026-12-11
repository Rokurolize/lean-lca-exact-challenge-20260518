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


end LeanLCAExactChallenge.Infinity
