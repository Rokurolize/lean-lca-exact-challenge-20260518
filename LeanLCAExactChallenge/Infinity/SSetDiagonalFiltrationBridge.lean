/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatIsofibrationTowerLimit
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGPathUnderSliceEquivalence
import LeanLCAExactChallenge.Infinity.QCatAcyclicIsofibrationFactorization

/-! # Bisimplicial horizontal skeletal filtration bridge for `W`-localizations

This file connects the horizontal skeletal filtration of a bisimplicial set's diagonal
(`QCatIsofibrationTowerLimit`) with the marked `W`-localization pushout and tower-limit machinery
(`SSetDiagonalLocalization`) and wires it into the metrizable DG path under-slice comparison
(`MetrizableDGPathUnderSliceEquivalence`).

1. **Section 1 (`HorizontalSkeletalFiltrationEquivalence`)**:
   - Canonical natural isomorphism `bisimplicialDiagIso : bisimplicialDiag X ≅ bisimplicialDiagonal X`.
   - Subcomplex union pushout lemma `isPushout_subcomplex_union` and `subcomplexStdSimplex_prod_isWLocalizationEquivalence`
     (products with any subcomplex `S ⊆ Δ[d]` preserve `W`-localization equivalences).
   - Partial horizontal latching filtration `horizLatchingPartial` proving
     `horizLatchingMap_isWLocalizationEquivalence` and `horizSkMap_isWLocalizationEquivalence`
     for every skeletal stage `n : ℕ`.
2. **Section 2 (`ColimitToTowerBridgeAndDGPathWiring`)**:
   - Packages `QCatIsofibrationTowerEquivHypothesis.{u}` and identifies
     `relativeInternalHomQCatOfMarking` on `bisimplicialDiagonal X` with `qcatTowerLimit` of the
     horizontal skeletal tower via `iSup_horizSk`.
   - Exports `bisimplicialDiagonalMap_isWLocalizationEquivalence_of_qcatTowerEquiv`,
     `dgPathSimpDiagonalIncl_isWLocalizationEquivalence_of_qcatTowerEquiv`, and
     `dgPathUnderSliceComparison_isWLocalizationEquivalence_of_qcatTowerEquiv`.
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

/-! ## Section 1: Horizontal skeletal filtration equivalences -/

section HorizontalSkeletalFiltrationEquivalence

/-- Canonical isomorphism between `bisimplicialDiag X` and `bisimplicialDiagonal X`. -/
def bisimplicialDiagIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    bisimplicialDiag X ≅ bisimplicialDiagonal X where
  hom :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ _ ↦ by
        dsimp [bisimplicialDiag, bisimplicialDiagonal]
        simp }
  inv :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ _ ↦ by
        dsimp [bisimplicialDiag, bisimplicialDiagonal]
        simp }
  hom_inv_id := by ext Δ x; rfl
  inv_hom_id := by ext Δ x; rfl

lemma bisimplicialDiagIso_natural {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) :
    bisimplicialDiagMap φ ≫ (bisimplicialDiagIso Y).hom =
      (bisimplicialDiagIso X).hom ≫ bisimplicialDiagonalMap φ := by
  ext Δ x; rfl

/-- Transport `IsBicategoricalEquivalence` on `relativeInternalHomPrecompQCatOfMarking` along
equalities of edge markings. -/
lemma isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
    {X Y : SSet.{u}} {WX₁ WX₂ : EdgeMarking X} {WY₁ WY₂ : EdgeMarking Y}
    (hX : WX₁ = WX₂) (hY : WY₁ = WY₂)
    (f : X ⟶ Y)
    (hf₁ : ∀ e : X _⦋1⦌, WX₁.marked e → WY₁.marked (f.app (op ⦋1⦌) e))
    (hf₂ : ∀ e : X _⦋1⦌, WX₂.marked e → WY₂.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (h : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX₁) (WY := WY₁) f hf₁ Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX₂) (WY := WY₂) f hf₂ Q) := by
  subst hX hY
  exact h

/-- Extensionality for `EdgeMarking`. -/
lemma diagonalFiltration_edgeMarking_ext {X : SSet.{u}} {W₁ W₂ : EdgeMarking X}
    (h : ∀ e : X _⦋1⦌, W₁.marked e ↔ W₂.marked e) : W₁ = W₂ := by
  cases W₁ with
  | mk m₁ _ =>
    cases W₂ with
    | mk m₂ _ =>
      have hm : m₁ = m₂ := funext fun e ↦ propext (h e)
      subst hm
      rfl

/-- Isomorphism between equal subcomplexes of a simplicial set. -/
def subcomplexIsoOfEq {Z : SSet.{u}} {U V : Z.Subcomplex} (h : U = V) :
    (U : SSet.{u}) ≅ (V : SSet.{u}) where
  hom := SSet.Subcomplex.homOfLE h.le
  inv := SSet.Subcomplex.homOfLE h.symm.le
  hom_inv_id := by ext Δ x; rfl
  inv_hom_id := by ext Δ x; rfl

/-- Transport `IsBicategoricalEquivalence` on `relativeInternalHomPrecompQCatOfMarking` along
conjugation `f' = eX.inv ≫ f ≫ eY.hom` by marked isomorphisms. -/
lemma isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj
    {X Y X' Y' : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    {WX' : EdgeMarking X'} {WY' : EdgeMarking Y'}
    (eX : X ≅ X') (eY : Y ≅ Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y')
    (hfac : f' = eX.inv ≫ f ≫ eY.hom)
    (heX_f : ∀ s : X _⦋1⦌, WX.marked s → WX'.marked (eX.hom.app (op ⦋1⦌) s))
    (heX_b : ∀ s : X' _⦋1⦌, WX'.marked s → WX.marked (eX.inv.app (op ⦋1⦌) s))
    (heY_f : ∀ s : Y _⦋1⦌, WY.marked s → WY'.marked (eY.hom.app (op ⦋1⦌) s))
    (heY_b : ∀ s : Y' _⦋1⦌, WY'.marked s → WY.marked (eY.inv.app (op ⦋1⦌) s))
    (hf : ∀ s : X _⦋1⦌, WX.marked s → WY.marked (f.app (op ⦋1⦌) s))
    (hf' : ∀ s : X' _⦋1⦌, WX'.marked s → WY'.marked (f'.app (op ⦋1⦌) s))
    (Q : SSet.QCat.{u})
    (h : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX') (WY := WY') f' hf' Q) := by
  have heXinv := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso eX.symm
    (WX := WX') (WY := WX) heX_b heX_f Q
  have heY := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso eY
    (WX := WY) (WY := WY') heY_f heY_b Q
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking (WX := WX') (WY := WY') f' hf' Q =
      relativeInternalHomPrecompQCatOfMarking (WX := WY) (WY := WY') eY.hom heY_f Q ≫
      relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q ≫
      relativeInternalHomPrecompQCatOfMarking (WX := WX') (WY := WX) eX.inv heX_b Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp,
      relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  rw [hcomp]
  exact heY.comp (h.comp heXinv)

/-- Any morphism between empty simplicial sets is an isomorphism and therefore induces a
bicategorical equivalence on `relativeInternalHomQCatOfMarking`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isEmpty
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (hX : ∀ Δ, IsEmpty (X.obj Δ)) (hY : ∀ Δ, IsEmpty (Y.obj Δ))
    (f : X ⟶ Y)
    (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q) := by
  let g : Y ⟶ X :=
    { app := fun Δ ↦ TypeCat.ofHom fun y ↦ (hY Δ).elim y
      naturality := fun {Δ₁ Δ₂} _ ↦ by
        apply ConcreteCategory.hom_ext; intro y; exact (hY Δ₁).elim y }
  let e : X ≅ Y :=
    { hom := f
      inv := g
      hom_inv_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        exact (hX Δ).elim x
      inv_hom_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
        exact (hY Δ).elim y }
  exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso e hf
    (fun s _ ↦ (hY (op ⦋1⦌)).elim s) Q

/-- The union of two subcomplexes `U, V : Z.Subcomplex` is the pushout of `U` and `V` along
`U ⊓ V` in `SSet.{u}`. -/
theorem isPushout_subcomplex_union {Z : SSet.{u}} (U V : Z.Subcomplex) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))
      (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V))
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V)) := by
  classical
  have hcomm : SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫
        SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V) =
      SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫
        SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V) := by
    ext Δ x; rfl
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦
      { app := fun Δ ↦ TypeCat.ofHom fun x ↦
          if hx : x.1 ∈ U.obj Δ then s.inl.app Δ ⟨x.1, hx⟩
          else s.inr.app Δ ⟨x.1, x.2.resolve_left hx⟩
        naturality := fun {Δ₁ Δ₂} θ ↦ by
          apply ConcreteCategory.hom_ext; intro x
          by_cases hx : x.1 ∈ U.obj Δ₁
          · have hx2 : Z.map θ x.1 ∈ U.obj Δ₂ := U.map θ hx
            change (if h : Z.map θ x.1 ∈ U.obj Δ₂ then s.inl.app Δ₂ ⟨Z.map θ x.1, h⟩ else _) =
              s.pt.map θ (if h : x.1 ∈ U.obj Δ₁ then s.inl.app Δ₁ ⟨x.1, h⟩ else _)
            simp only [hx, hx2, ↓reduceDIte]
            exact NatTrans.naturality_apply s.inl θ ⟨x.1, hx⟩
          · have hv : x.1 ∈ V.obj Δ₁ := x.2.resolve_left hx
            have hv2 : Z.map θ x.1 ∈ V.obj Δ₂ := V.map θ hv
            change (if h : Z.map θ x.1 ∈ U.obj Δ₂ then s.inl.app Δ₂ ⟨Z.map θ x.1, h⟩
                else s.inr.app Δ₂ ⟨Z.map θ x.1, _⟩) =
              s.pt.map θ (if h : x.1 ∈ U.obj Δ₁ then s.inl.app Δ₁ ⟨x.1, h⟩
                else s.inr.app Δ₁ ⟨x.1, _⟩)
            simp only [hx, ↓reduceDIte]
            by_cases hx2 : Z.map θ x.1 ∈ U.obj Δ₂
            · simp only [hx2, ↓reduceDIte]
              have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ₂)
                ⟨Z.map θ x.1, ⟨hx2, hv2⟩⟩
              exact hcond.trans (NatTrans.naturality_apply s.inr θ ⟨x.1, hv⟩)
            · simp only [hx2, ↓reduceDIte]
              exact NatTrans.naturality_apply s.inr θ ⟨x.1, hv⟩ })
    (fun s ↦ by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      change (if h : x.1 ∈ U.obj Δ then s.inl.app Δ ⟨x.1, h⟩ else _) = s.inl.app Δ x
      simp only [x.2, ↓reduceDIte]; rfl)
    (fun s ↦ by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      change (if h : x.1 ∈ U.obj Δ then s.inl.app Δ ⟨x.1, h⟩
          else s.inr.app Δ ⟨x.1, _⟩) = s.inr.app Δ x
      by_cases hx : x.1 ∈ U.obj Δ
      · simp only [hx, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) ⟨x.1, ⟨hx, x.2⟩⟩
      · simp only [hx, ↓reduceDIte]; rfl)
    (fun s m hml hmr ↦ by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      by_cases hx : x.1 ∈ U.obj Δ
      · change m.app Δ x = if h : x.1 ∈ U.obj Δ then s.inl.app Δ ⟨x.1, h⟩ else _
        simp only [hx, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hml Δ) ⟨x.1, hx⟩
      · change m.app Δ x = if h : x.1 ∈ U.obj Δ then s.inl.app Δ ⟨x.1, h⟩
            else s.inr.app Δ ⟨x.1, _⟩
        simp only [hx, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hmr Δ)
          ⟨x.1, x.2.resolve_left hx⟩)⟩⟩

/-- Tensoring on the right with `Z : SSet.{u}` preserves pushout squares (since `tensorRight Z`
is a left adjoint). -/
lemma isPushout_whiskerRight {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i' : B ⟶ D} {g' : C ⟶ D}
    (hpo : IsPushout f g i' g') (Z : SSet.{u}) :
    IsPushout (f ▷ Z) (g ▷ Z) (i' ▷ Z) (g' ▷ Z) :=
  hpo.map (MonoidalCategory.tensorRight Z)

/-- The image of a simplex `x : (Δ[d] : SSet.{u}).obj Δ` as a `Finset (Fin (d + 1))`. -/
def simplexVertexImage {d : ℕ} {Δ : SimplexCategoryᵒᵖ} (x : (Δ[d] : SSet.{u}).obj Δ) :
    Finset (Fin (d + 1)) :=
  Finset.univ.image (SSet.stdSimplex.asOrderHom x)

lemma simplexVertexImage_nonempty {d : ℕ} {Δ : SimplexCategoryᵒᵖ}
    (x : (Δ[d] : SSet.{u}).obj Δ) :
    (simplexVertexImage x).Nonempty :=
  ⟨SSet.stdSimplex.asOrderHom x 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

lemma simplexVertexImage_map_subset {d : ℕ} {Δ₁ Δ₂ : SimplexCategoryᵒᵖ}
    (θ : Δ₁ ⟶ Δ₂) (x : (Δ[d] : SSet.{u}).obj Δ₁) :
    simplexVertexImage ((Δ[d] : SSet.{u}).map θ x) ⊆ simplexVertexImage x := by
  intro j hj
  rcases Finset.mem_image.1 hj with ⟨i, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (θ.unop.toOrderHom i))

/-- The nondegenerate simplex of `Δ[d]` spanned by a nonempty `τ : Finset (Fin (d + 1))`. -/
def simplexOfFinset (d : ℕ) (τ : Finset (Fin (d + 1))) (hτ : τ.Nonempty) :
    (Δ[d] : SSet.{u}) _⦋τ.card - 1⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ((τ.orderEmbOfFin (Nat.sub_add_cancel hτ.card_pos).symm).toOrderHom))

lemma simplexVertexImage_simplexOfFinset (d : ℕ) (τ : Finset (Fin (d + 1))) (hτ : τ.Nonempty) :
    simplexVertexImage (simplexOfFinset.{u} d τ hτ) = τ := by
  ext j
  simp only [simplexVertexImage, Finset.mem_image, Finset.mem_univ, true_and, simplexOfFinset]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem τ (Nat.sub_add_cancel hτ.card_pos).symm i
  · intro hj
    have hrng : j ∈ Set.range (τ.orderEmbOfFin (Nat.sub_add_cancel hτ.card_pos).symm) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    rcases hrng with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

lemma simplexOfFinset_mem_of_mem {d : ℕ} (S : (Δ[d] : SSet.{u}).Subcomplex)
    {Δ : SimplexCategoryᵒᵖ} {x : (Δ[d] : SSet.{u}).obj Δ} (hx : x ∈ S.obj Δ) :
    simplexOfFinset.{u} d (simplexVertexImage x) (simplexVertexImage_nonempty x) ∈
      S.obj (op ⦋(simplexVertexImage x).card - 1⦌) := by
  classical
  let τ := simplexVertexImage x
  have hτ : τ.Nonempty := simplexVertexImage_nonempty x
  let emb : Fin (τ.card - 1 + 1) ↪o Fin (d + 1) :=
    τ.orderEmbOfFin (Nat.sub_add_cancel hτ.card_pos).symm
  -- For each `i : Fin (τ.card - 1 + 1)`, pick the least preimage of `emb i` under `asOrderHom x`.
  have hex : ∀ i : Fin (τ.card - 1 + 1),
      ∃ a : Fin (Δ.unop.len + 1), SSet.stdSimplex.asOrderHom x a = emb i := by
    intro i
    have hmem : emb i ∈ τ := Finset.orderEmbOfFin_mem τ _ i
    rcases Finset.mem_image.1 hmem with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  let f : Fin (τ.card - 1 + 1) →o Fin (Δ.unop.len + 1) :=
    { toFun := fun i ↦ (hex i).choose
      monotone' := fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · by_contra hnot
          have hgt : (hex j).choose < (hex i).choose := lt_of_not_ge hnot
          have hle : SSet.stdSimplex.asOrderHom x (hex j).choose ≤
              SSet.stdSimplex.asOrderHom x (hex i).choose :=
            (SSet.stdSimplex.asOrderHom x).monotone (le_of_lt hgt)
          rw [(hex j).choose_spec, (hex i).choose_spec] at hle
          exact not_lt_of_ge hle (emb.strictMono hlt) }
  let θ : ⦋τ.card - 1⦌ ⟶ Δ.unop := SimplexCategory.Hom.mk f
  have hmap : (Δ[d] : SSet.{u}).map θ.op x = simplexOfFinset.{u} d τ hτ := by
    apply SSet.stdSimplex.ext
    intro i
    change SSet.stdSimplex.asOrderHom x (hex i).choose = emb i
    exact (hex i).choose_spec
  rw [← hmap]
  exact S.map θ.op hx

/-- The finite set of nonempty vertex subsets `τ ⊆ Fin (d + 1)` whose nondegenerate simplex
lies in `S : (Δ[d] : SSet.{u}).Subcomplex`. -/
def subcomplexSimplexSubsets {d : ℕ} (S : (Δ[d] : SSet.{u}).Subcomplex) :
    Finset (Finset (Fin (d + 1))) := by
  classical
  exact Finset.univ.filter fun τ ↦
    ∃ (hτ : τ.Nonempty), simplexOfFinset.{u} d τ hτ ∈ S.obj (op ⦋τ.card - 1⦌)

/-- The subcomplex of `Δ[d]` consisting of simplices whose vertex image is contained in `τ`. -/
def subcomplexOfSubset (d : ℕ) (τ : Finset (Fin (d + 1))) : (Δ[d] : SSet.{u}).Subcomplex where
  obj _ := { x | simplexVertexImage x ⊆ τ }
  map _ _ hx := (simplexVertexImage_map_subset _ _).trans hx

/-- Isomorphism `Δ[k] ≅ subcomplexOfSubset d τ` whenever `τ.card = k + 1`. -/
def stdSimplexIsoSubcomplexOfSubset (d k : ℕ) (τ : Finset (Fin (d + 1))) (hk : τ.card = k + 1) :
    (Δ[k] : SSet.{u}) ≅ (subcomplexOfSubset.{u} d τ : SSet.{u}) := by
  let emb : Fin (k + 1) ↪o Fin (d + 1) := τ.orderEmbOfFin hk
  let incl : (Δ[k] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.Hom.mk emb.toOrderHom)
  have hrange : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (subcomplexOfSubset.{u} d τ : SSet.{u}).obj Δ)
      (i : Fin (Δ.unop.len + 1)),
      ∃ a : Fin (k + 1), emb a = SSet.stdSimplex.asOrderHom x.1 i := fun x i ↦ by
    have hmem : SSet.stdSimplex.asOrderHom x.1 i ∈ (τ : Set (Fin (d + 1))) :=
      x.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← Finset.range_orderEmbOfFin τ hk] at hmem
    exact hmem
  refine
    { hom :=
        { app := fun Δ ↦ TypeCat.ofHom fun y ↦
            ⟨incl.app Δ y, by
              intro j hj
              rcases Finset.mem_image.1 hj with ⟨i, _, rfl⟩
              exact Finset.orderEmbOfFin_mem τ hk (SSet.stdSimplex.asOrderHom y i)⟩
          naturality := fun {Δ₁ Δ₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro y
            apply Subtype.ext
            exact NatTrans.naturality_apply incl θ y }
      inv :=
        { app := fun Δ ↦ TypeCat.ofHom fun x ↦
            SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk
                { toFun := fun i ↦
                    (hrange x i).choose
                  monotone' := fun i j hij ↦ by
                    have hle : SSet.stdSimplex.asOrderHom x.1 i ≤
                        SSet.stdSimplex.asOrderHom x.1 j :=
                      (SSet.stdSimplex.asOrderHom x.1).monotone hij
                    have hi := (hrange x i).choose_spec
                    have hj := (hrange x j).choose_spec
                    exact emb.le_iff_le.1 (by rw [hi, hj]; exact hle) })
          naturality := fun {Δ₁ Δ₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x
            apply SSet.stdSimplex.ext; intro i
            apply emb.injective
            have h1 := (hrange ((subcomplexOfSubset.{u} d τ : SSet.{u}).map θ x) i).choose_spec
            have h2 := (hrange x (θ.unop.toOrderHom i)).choose_spec
            exact h1.trans h2.symm }
      hom_inv_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
        apply SSet.stdSimplex.ext; intro i
        apply emb.injective
        exact (hrange ⟨incl.app Δ y, fun j hj ↦ by
          rcases Finset.mem_image.1 hj with ⟨a, _, rfl⟩
          exact Finset.orderEmbOfFin_mem τ hk (SSet.stdSimplex.asOrderHom y a)⟩ i).choose_spec
      inv_hom_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
        exact (hrange x i).choose_spec }

/-- Taking the product with any subcomplex `S ⊆ Δ[d]` preserves `W`-localization equivalences. -/
theorem subcomplexStdSimplex_prod_isWLocalizationEquivalence
    (d : ℕ) (S : (Δ[d] : SSet.{u}).Subcomplex)
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (hfEq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WX (CartesianMonoidalCategory.snd (S : SSet.{u}) X))
        (WY := pullbackEdgeMarking WY (CartesianMonoidalCategory.snd (S : SSet.{u}) Y))
        (𝟙 (S : SSet.{u}) ⊗ₘ f)
        (fun _ he ↦ hf _ he) Q) := by
  classical
  suffices ∀ (N : ℕ) (S : (Δ[d] : SSet.{u}).Subcomplex),
      (subcomplexSimplexSubsets S).card ≤ N →
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WX (CartesianMonoidalCategory.snd (S : SSet.{u}) X))
          (WY := pullbackEdgeMarking WY (CartesianMonoidalCategory.snd (S : SSet.{u}) Y))
          (𝟙 (S : SSet.{u}) ⊗ₘ f)
          (fun _ he ↦ hf _ he) Q) from
    this (subcomplexSimplexSubsets S).card S le_rfl
  intro N
  induction N with
  | zero =>
    intro S hcard
    have hempty : ∀ Δ, IsEmpty ((S : SSet.{u}).obj Δ) := by
      intro Δ
      refine ⟨fun x ↦ ?_⟩
      have hmem : simplexVertexImage x.1 ∈ subcomplexSimplexSubsets S := by
        simp only [subcomplexSimplexSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨simplexVertexImage_nonempty x.1, simplexOfFinset_mem_of_mem S x.2⟩
      have hpos : 0 < (subcomplexSimplexSubsets S).card := Finset.card_pos.2 ⟨_, hmem⟩
      omega
    exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isEmpty
      (X := (S : SSet.{u}) ⊗ X) (Y := (S : SSet.{u}) ⊗ Y)
      (fun Δ ↦ ⟨fun p ↦ (hempty Δ).elim p.1⟩)
      (fun Δ ↦ ⟨fun p ↦ (hempty Δ).elim p.1⟩)
      (𝟙 (S : SSet.{u}) ⊗ₘ f) (fun _ he ↦ hf _ he) Q
  | succ N ih =>
    intro S hcard
    by_cases hne : (subcomplexSimplexSubsets S).Nonempty
    · obtain ⟨τ, hτmem, hτmax⟩ := Finset.exists_max_image (subcomplexSimplexSubsets S) Finset.card hne
      have hτinfo : ∃ (hτ : τ.Nonempty),
          simplexOfFinset.{u} d τ hτ ∈ S.obj (op ⦋τ.card - 1⦌) := by
        simpa [subcomplexSimplexSubsets] using hτmem
      obtain ⟨hτne, hτinS⟩ := hτinfo
      let k : ℕ := τ.card - 1
      have hk : τ.card = k + 1 := (Nat.sub_add_cancel hτne.card_pos).symm
      let C : (Δ[d] : SSet.{u}).Subcomplex := subcomplexOfSubset d τ
      have hCS : C ≤ S := by
        intro Δ x hx
        -- `x` has `simplexVertexImage x ⊆ τ`, so `asOrderHom x` factors through `τ.orderEmbOfFin hk`.
        let emb : Fin (k + 1) ↪o Fin (d + 1) := τ.orderEmbOfFin hk
        have hrange : ∀ i : Fin (Δ.unop.len + 1),
            ∃ a : Fin (k + 1), emb a = SSet.stdSimplex.asOrderHom x i := fun i ↦ by
          have hmem : SSet.stdSimplex.asOrderHom x i ∈ (τ : Set (Fin (d + 1))) :=
            hx (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rw [← Finset.range_orderEmbOfFin τ hk] at hmem
          exact hmem
        let θ : Δ.unop ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
          { toFun := fun i ↦ (hrange i).choose
            monotone' := fun i j hij ↦ emb.le_iff_le.1 (by
              rw [(hrange i).choose_spec, (hrange j).choose_spec]
              exact (SSet.stdSimplex.asOrderHom x).monotone hij) }
        have hmap : (Δ[d] : SSet.{u}).map θ.op (simplexOfFinset.{u} d τ hτne) = x := by
          apply SSet.stdSimplex.ext; intro i
          exact (hrange i).choose_spec
        rw [← hmap]
        exact S.map θ.op hτinS
      let S' : (Δ[d] : SSet.{u}).Subcomplex :=
        { obj := fun Δ ↦ { x | x ∈ S.obj Δ ∧ simplexVertexImage x ≠ τ }
          map := fun {Δ₁ Δ₂} θ x hx ↦ ⟨S.map θ hx.1, fun heq ↦ by
            have hsub : τ ⊆ simplexVertexImage x := by
              rw [← heq]; exact simplexVertexImage_map_subset θ x
            have hmemx : simplexVertexImage x ∈ subcomplexSimplexSubsets S := by
              simp only [subcomplexSimplexSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨simplexVertexImage_nonempty x, simplexOfFinset_mem_of_mem S hx.1⟩
            have hle : (simplexVertexImage x).card ≤ τ.card := hτmax _ hmemx
            exact hx.2 (Finset.eq_of_subset_of_card_le hsub hle).symm⟩ }
      have hS'S : S' ≤ S := fun _ _ hx ↦ hx.1
      have hsup : C ⊔ S' = S := by
        apply le_antisymm (sup_le hCS hS'S)
        intro Δ x hx
        by_cases hEq : simplexVertexImage x = τ
        · exact Or.inl (by change simplexVertexImage x ⊆ τ; rw [hEq])
        · exact Or.inr ⟨hx, hEq⟩
      have hS'card : (subcomplexSimplexSubsets S').card ≤ N := by
        have hss : subcomplexSimplexSubsets S' ⊆ (subcomplexSimplexSubsets S).erase τ := by
          intro σ hσ
          simp only [subcomplexSimplexSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          rcases hσ with ⟨hσne, hσin⟩
          refine Finset.mem_erase.2 ⟨?_, ?_⟩
          · intro heq
            exact hσin.2 (by rw [simplexVertexImage_simplexOfFinset, heq])
          · simp only [subcomplexSimplexSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hσne, hσin.1⟩
        have hlt : (subcomplexSimplexSubsets S').card ≤
            ((subcomplexSimplexSubsets S).erase τ).card := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem hτmem] at hlt
        omega
      have hBcard : (subcomplexSimplexSubsets (C ⊓ S')).card ≤ N := by
        have hss : subcomplexSimplexSubsets (C ⊓ S') ⊆ subcomplexSimplexSubsets S' := by
          intro σ hσ
          simp only [subcomplexSimplexSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rcases hσ with ⟨hσne, hσin⟩
          exact ⟨hσne, hσin.2⟩
        exact (Finset.card_le_card hss).trans hS'card
      have hEqS' := ih S' hS'card
      have hEqB := ih (C ⊓ S') hBcard
      have hEqC : IsBicategoricalEquivalence
          (relativeInternalHomPrecompQCatOfMarking
            (WX := pullbackEdgeMarking WX (CartesianMonoidalCategory.snd (C : SSet.{u}) X))
            (WY := pullbackEdgeMarking WY (CartesianMonoidalCategory.snd (C : SSet.{u}) Y))
            (𝟙 (C : SSet.{u}) ⊗ₘ f)
            (fun _ he ↦ hf _ he) Q) := by
        let eC : (Δ[k] : SSet.{u}) ≅ (C : SSet.{u}) := stdSimplexIsoSubcomplexOfSubset d k τ hk
        let eCX : (Δ[k] : SSet.{u}) ⊗ X ≅ (C : SSet.{u}) ⊗ X := eC ⊗ᵢ Iso.refl X
        let eCY : (Δ[k] : SSet.{u}) ⊗ Y ≅ (C : SSet.{u}) ⊗ Y := eC ⊗ᵢ Iso.refl Y
        have hprod := prodStdSimplexMap_isWLocalizationEquivalence k f hf Q hfEq
        have hfac : (𝟙 (C : SSet.{u}) ⊗ₘ f) = eCX.inv ≫ (𝟙 (Δ[k] : SSet.{u}) ⊗ₘ f) ≫ eCY.hom := by
          change (𝟙 (C : SSet.{u}) ⊗ₘ f) = (eC.inv ⊗ₘ 𝟙 X) ≫ (𝟙 (Δ[k] : SSet.{u}) ⊗ₘ f) ≫ (eC.hom ⊗ₘ 𝟙 Y)
          simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
          rw [MonoidalCategory.whisker_exchange, ← Category.assoc,
            ← MonoidalCategory.comp_whiskerRight, eC.inv_hom_id, MonoidalCategory.id_whiskerRight,
            Category.id_comp]
        exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eCX eCY
          (𝟙 (Δ[k] : SSet.{u}) ⊗ₘ f) (𝟙 (C : SSet.{u}) ⊗ₘ f) hfac
          (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
          (fun _ he ↦ hf _ he) (fun _ he ↦ hf _ he) Q hprod
      -- Pushout gluing on `C ⊔ S' = S` tensored with `X` and `Y`.
      have hpo := isPushout_subcomplex_union C S'
      have hpoX := isPushout_whiskerRight hpo X
      have hpoY := isPushout_whiskerRight hpo Y
      have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ S' ≤ C) ▷ X) := by
        rw [NatTrans.mono_iff_mono_app]; intro Δ; rw [mono_iff_injective]
        intro a b hab
        have hab' : (⟨a.1.1, a.1.2.1⟩, a.2) =
            ((⟨b.1.1, b.1.2.1⟩, b.2) : (C : SSet.{u}).obj Δ × X.obj Δ) := hab
        exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hab'))
          (congrArg (Prod.snd : (C : SSet.{u}).obj Δ × X.obj Δ → X.obj Δ) hab')
      have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ S' ≤ C) ▷ Y) := by
        rw [NatTrans.mono_iff_mono_app]; intro Δ; rw [mono_iff_injective]
        intro a b hab
        have hab' : (⟨a.1.1, a.1.2.1⟩, a.2) =
            ((⟨b.1.1, b.1.2.1⟩, b.2) : (C : SSet.{u}).obj Δ × Y.obj Δ) := hab
        exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hab'))
          (congrArg (Prod.snd : (C : SSet.{u}).obj Δ × Y.obj Δ → Y.obj Δ) hab')
      have hEqSup := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
        hpoX hpoY
        (pullbackEdgeMarking WX (CartesianMonoidalCategory.snd ((C ⊔ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) X))
        (pullbackEdgeMarking WY (CartesianMonoidalCategory.snd ((C ⊔ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) Y))
        (𝟙 ((C ⊓ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ₘ f)
        (𝟙 (C : SSet.{u}) ⊗ₘ f)
        (𝟙 (S' : SSet.{u}) ⊗ₘ f)
        (𝟙 ((C ⊔ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ₘ f)
        (by simp only [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.whisker_exchange _ _)
        (by simp only [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.whisker_exchange _ _)
        (by simp only [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.whisker_exchange _ _)
        (by simp only [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.whisker_exchange _ _)
        (fun _ he ↦ hf _ he) Q
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          rfl rfl _ _ _ Q hEqB)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          rfl rfl _ _ _ Q hEqC)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          rfl rfl _ _ _ Q hEqS')
      let eSup := subcomplexIsoOfEq hsup
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj
        (eSup ⊗ᵢ Iso.refl X) (eSup ⊗ᵢ Iso.refl Y)
        (𝟙 ((C ⊔ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ₘ f)
        (𝟙 (S : SSet.{u}) ⊗ₘ f)
        (by
          change (𝟙 (S : SSet.{u}) ⊗ₘ f) =
            (eSup.inv ⊗ₘ 𝟙 X) ≫ (𝟙 ((C ⊔ S' : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ₘ f) ≫ (eSup.hom ⊗ₘ 𝟙 Y)
          simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
          rw [MonoidalCategory.whisker_exchange, ← Category.assoc,
            ← MonoidalCategory.comp_whiskerRight, eSup.inv_hom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp])
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
        (fun _ he ↦ hf _ he) (fun _ he ↦ hf _ he) Q hEqSup
    · have hzero : (subcomplexSimplexSubsets S).card = 0 :=
        Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
      exact ih S (by omega)

/-- Any morphism `σ : ⦋m + 1⦌ ⟶ ⦋k⦌` in `SimplexCategory` that merges `i` and `i + 1` factors
through the degeneracy `SimplexCategory.σ i : ⦋m + 1⦌ ⟶ ⦋m⦌`. -/
lemma simplexCategory_fac_sigma_of_eq {m k : ℕ} (σ : ⦋m + 1⦌ ⟶ ⦋k⦌) (i : Fin (m + 1))
    (h : σ.toOrderHom i.castSucc = σ.toOrderHom i.succ) :
    SimplexCategory.σ i ≫ (SimplexCategory.δ i.succ ≫ σ) = σ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change σ.toOrderHom (i.succ.succAbove (i.predAbove j)) = σ.toOrderHom j
  by_cases hj : j ≤ i.castSucc
  · have hj_ne : j ≠ Fin.last (m + 1) := by
      intro heq
      have h1 : (j : ℕ) ≤ i.1 := hj
      have h2 : (j : ℕ) = m + 1 := congrArg Fin.val heq
      omega
    have hp : i.predAbove j = j.castPred hj_ne := Fin.predAbove_of_le_castSucc i j hj
    rw [hp]
    have hs : i.succ.succAbove (j.castPred hj_ne) = j := by
      rw [Fin.succAbove_of_castSucc_lt]
      · simp
      · exact lt_of_le_of_lt hj Fin.castSucc_lt_succ
    rw [hs]
  · have hlt : i.castSucc < j := lt_of_not_ge hj
    have hp : i.predAbove j = j.pred (Fin.ne_zero_of_lt hlt) :=
      Fin.predAbove_of_castSucc_lt i j hlt
    rw [hp]
    by_cases heq : j = i.succ
    · subst heq
      have hpred : i.succ.pred (Fin.ne_zero_of_lt hlt) = i := Fin.pred_succ i
      rw [hpred]
      have hs : i.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
      rw [hs, h]
    · have hgt : i.succ < j := lt_of_le_of_ne (show i.succ ≤ j from Nat.succ_le_of_lt hlt) (Ne.symm heq)
      have hs : i.succ.succAbove (j.pred (Fin.ne_zero_of_lt hlt)) = j := by
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.succ_pred j _
        · change i.1 + 1 ≤ j.1 - 1
          have hgt' : i.1 + 1 < j.1 := hgt
          omega
      rw [hs]

/-- Simplicial identity: `δ_{i+1} ≫ σ_i = 𝟙 ⦋m⦌`. -/
lemma simplexCategory_delta_succ_comp_sigma {m : ℕ} (i : Fin (m + 1)) :
    SimplexCategory.δ i.succ ≫ SimplexCategory.σ i = 𝟙 ⦋m⦌ :=
  SimplexCategory.δ_comp_σ_succ

/-- Simplicial identity: for `j < i` (`j : Fin (m + 1)`, `i : Fin (m + 2)`),
`σ_i ≫ σ_j = σ_{j.castSucc} ≫ σ_{i.pred _}`. -/
lemma simplexCategory_sigma_comp_sigma_of_lt {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    (hji : j.1 < i.1) :
    SimplexCategory.σ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ j.castSucc ≫ SimplexCategory.σ (i.pred (by intro h; simp [h] at hji)) := by
  have h := SimplexCategory.σ_comp_σ (i := j) (j := i.pred (by intro h; simp [h] at hji)) (by
    change j.1 ≤ i.1 - 1; omega)
  have hsucc : (i.pred (by intro h; simp [h] at hji)).succ = i := Fin.succ_pred i _
  rw [hsucc] at h
  exact h.symm

/-- Partial horizontal latching subcomplex `L_{n, r} X ⊆ X_n`: for `n = 0`, `⊥`; for `n = m + 1`,
the union of the images of `X(σ_i) : X_m ⟶ X_{m+1}` for `i < r`. -/
def horizLatchingPartial (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    (n : ℕ) → ℕ → (X.obj (op ⦋n⦌)).Subcomplex
  | 0, _ => ⊥
  | m + 1, r =>
    { obj := fun Δ ↦
        { y : (X.obj (op ⦋m + 1⦌)).obj Δ |
          ∃ (i : Fin (m + 1)), i.1 < r ∧
            ∃ (z : (X.obj (op ⦋m⦌)).obj Δ), y = (X.map (SimplexCategory.σ i).op).app Δ z }
      map := fun {Δ₁ Δ₂} g y hy ↦ by
        rcases hy with ⟨i, hi, z, rfl⟩
        exact ⟨i, hi, (X.obj (op ⦋m⦌)).map g z,
          (NatTrans.naturality_apply (X.map (SimplexCategory.σ i).op) g z).symm⟩ }

@[simp]
lemma horizLatchingPartial_zero (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    horizLatchingPartial X n 0 = ⊥ := by
  cases n with
  | zero => rfl
  | succ m =>
    ext Δ y
    simp only [horizLatchingPartial, Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, _⟩
    exact Nat.not_lt_zero i.1 hi

lemma horizLatchingPartial_eq_horizLatching (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    horizLatchingPartial X n n = horizLatching X n := by
  cases n with
  | zero =>
    ext Δ y
    simp only [horizLatchingPartial, horizLatching, Subfunctor.bot_obj, Set.mem_empty_iff_false,
      false_iff]
    rintro ⟨k, hk, _⟩
    exact Nat.not_lt_zero k hk
  | succ m =>
    apply le_antisymm
    · intro Δ y hy
      rcases hy with ⟨i, _, z, rfl⟩
      exact ⟨m, Nat.lt_succ_self m, SimplexCategory.σ i, z, rfl⟩
    · intro Δ y hy
      rcases hy with ⟨k, hk, σ, z, rfl⟩
      -- `σ : ⦋m + 1⦌ ⟶ ⦋k⦌` with `k < m + 1` is not injective, hence merges some adjacent pair.
      have hnotInj : ¬ Function.Injective σ.toOrderHom := by
        intro hinj
        have hle := Fintype.card_le_of_injective σ.toOrderHom hinj
        simp only [Fintype.card_fin] at hle
        omega
      have hex : ∃ i : Fin (m + 1), σ.toOrderHom i.castSucc = σ.toOrderHom i.succ := by
        by_contra hnone
        push Not at hnone
        apply hnotInj
        intro a b hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hstep : a.1 < m + 1 := lt_of_lt_of_le hlt (Nat.le_of_lt_succ b.2)
          let i : Fin (m + 1) := ⟨a.1, hstep⟩
          have h1 : σ.toOrderHom i.castSucc ≤ σ.toOrderHom i.succ :=
            σ.toOrderHom.monotone (le_of_lt Fin.castSucc_lt_succ)
          have h2 : σ.toOrderHom i.succ ≤ σ.toOrderHom b :=
            σ.toOrderHom.monotone (show i.succ ≤ b from Nat.succ_le_of_lt hlt)
          have ha : i.castSucc = a := Fin.ext rfl
          rw [ha, hab] at h1
          exact False.elim (hnone i (by rw [ha, hab]; exact le_antisymm h1 h2))
        · rfl
        · have hstep : b.1 < m + 1 := lt_of_lt_of_le hgt (Nat.le_of_lt_succ a.2)
          let i : Fin (m + 1) := ⟨b.1, hstep⟩
          have h1 : σ.toOrderHom i.castSucc ≤ σ.toOrderHom i.succ :=
            σ.toOrderHom.monotone (le_of_lt Fin.castSucc_lt_succ)
          have h2 : σ.toOrderHom i.succ ≤ σ.toOrderHom a :=
            σ.toOrderHom.monotone (show i.succ ≤ a from Nat.succ_le_of_lt hgt)
          have hb : i.castSucc = b := Fin.ext rfl
          rw [hb, ← hab] at h1
          exact False.elim (hnone i (by rw [hb, ← hab]; exact le_antisymm h1 h2))
      obtain ⟨i, hi⟩ := hex
      have hfac := simplexCategory_fac_sigma_of_eq σ i hi
      refine ⟨i, i.2, (X.map (SimplexCategory.δ i.succ ≫ σ).op).app Δ z, ?_⟩
      have hcomp : X.map σ.op = X.map (SimplexCategory.δ i.succ ≫ σ).op ≫
          X.map (SimplexCategory.σ i).op := by
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, hfac]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp Δ) z

/-- Functoriality of `horizLatchingPartial` on a morphism `φ : X ⟶ Y` of bisimplicial sets. -/
def horizLatchingPartialMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) (n r : ℕ) :
    (horizLatchingPartial X n r : SSet.{u}) ⟶ (horizLatchingPartial Y n r : SSet.{u}) :=
  SSet.Subcomplex.lift ((horizLatchingPartial X n r).ι ≫ φ.app (op ⦋n⦌)) (by
    cases n with
    | zero =>
      rintro Δ _ ⟨⟨_, hy⟩, rfl⟩
      exact False.elim hy
    | succ m =>
      rintro Δ _ ⟨⟨y, i, hi, z, rfl⟩, rfl⟩
      refine ⟨i, hi, (φ.app (op ⦋m⦌)).app Δ z, ?_⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z)

/-- Functoriality of `horizLatching` on a morphism `φ : X ⟶ Y` of bisimplicial sets. -/
def horizLatchingMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) (n : ℕ) :
    (horizLatching X n : SSet.{u}) ⟶ (horizLatching Y n : SSet.{u}) :=
  SSet.Subcomplex.lift ((horizLatching X n).ι ≫ φ.app (op ⦋n⦌)) (by
    rintro Δ _ ⟨⟨y, k, hk, σ, z, rfl⟩, rfl⟩
    refine ⟨k, hk, σ, (φ.app (op ⦋k⦌)).app Δ z, ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.op) Δ) z)

/-- The image of `X(σ_i) : X_m ⟶ X_{m+1}` as a subcomplex of `X_{m+1}`. -/
def horizDegeneracyImage (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {m : ℕ} (i : Fin (m + 1)) :
    (X.obj (op ⦋m + 1⦌)).Subcomplex where
  obj Δ := Set.range ((X.map (SimplexCategory.σ i).op).app Δ)
  map {Δ₁ Δ₂} g _ hy := by
    rcases hy with ⟨z, rfl⟩
    exact ⟨(X.obj (op ⦋m⦌)).map g z,
      NatTrans.naturality_apply (X.map (SimplexCategory.σ i).op) g z⟩

/-- Since `X(σ_i)` is split monic (retracted by `X(δ_{i+1})`), `X_m ≅ horizDegeneracyImage X i`. -/
def horizDegeneracyImageIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {m : ℕ} (i : Fin (m + 1)) :
    X.obj (op ⦋m⦌) ≅ (horizDegeneracyImage X i : SSet.{u}) where
  hom :=
    { app := fun Δ ↦ TypeCat.ofHom fun z ↦ ⟨(X.map (SimplexCategory.σ i).op).app Δ z, ⟨z, rfl⟩⟩
      naturality := fun {Δ₁ Δ₂} g ↦ by
        apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
        exact NatTrans.naturality_apply (X.map (SimplexCategory.σ i).op) g z }
  inv := (horizDegeneracyImage X i).ι ≫ X.map (SimplexCategory.δ i.succ).op
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro z
    change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z = z
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, simplexCategory_delta_succ_comp_sigma,
      op_id, CategoryTheory.Functor.map_id]; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
    apply Subtype.ext
    rcases y.2 with ⟨z, hz⟩
    change (X.map (SimplexCategory.σ i).op).app Δ
      ((X.map (SimplexCategory.δ i.succ).op).app Δ y.1) = y.1
    rw [← hz]
    have hret : (X.map (SimplexCategory.δ i.succ).op).app Δ
        ((X.map (SimplexCategory.σ i).op).app Δ z) = z := by
      change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z = z
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, simplexCategory_delta_succ_comp_sigma,
        op_id, CategoryTheory.Functor.map_id]; rfl
    rw [hret]

/-- Under `X(σ_i)`, the intersection `horizLatchingPartial X (m + 1) r ⊓ horizDegeneracyImage X i`
(for `i.1 = r`) corresponds to `horizLatchingPartial X m r`. -/
def horizLatchingPartialInfIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {m r : ℕ}
    (hr : r < m + 1) :
    (horizLatchingPartial X m r : SSet.{u}) ≅
      ((horizLatchingPartial X (m + 1) r ⊓ horizDegeneracyImage X ⟨r, hr⟩ :
        (X.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) := by
  let i : Fin (m + 1) := ⟨r, hr⟩
  have hmem_forw : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (X.obj (op ⦋m⦌)).obj Δ),
      z ∈ (horizLatchingPartial X m r).obj Δ →
      (X.map (SimplexCategory.σ i).op).app Δ z ∈
        (horizLatchingPartial X (m + 1) r ⊓ horizDegeneracyImage X i).obj Δ := by
    intro Δ z hz
    refine ⟨?_, ⟨z, rfl⟩⟩
    cases m with
    | zero => exact False.elim hz
    | succ m' =>
      rcases hz with ⟨j, hjr, w, rfl⟩
      have hji : j.1 < i.1 := hjr
      have hid := simplexCategory_sigma_comp_sigma_of_lt i j hji
      refine ⟨j.castSucc, hjr,
        (X.map (SimplexCategory.σ (i.pred (by intro h; simp [h] at hji))).op).app Δ w, ?_⟩
      change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.σ i).op).app Δ w =
        (X.map (SimplexCategory.σ (i.pred _)).op ≫ X.map (SimplexCategory.σ j.castSucc).op).app Δ w
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← op_comp, ← op_comp, hid]
  have hmem_back : ∀ (Δ : SimplexCategoryᵒᵖ) (y : (X.obj (op ⦋m + 1⦌)).obj Δ),
      y ∈ (horizLatchingPartial X (m + 1) r ⊓ horizDegeneracyImage X i).obj Δ →
      (X.map (SimplexCategory.δ i.succ).op).app Δ y ∈ (horizLatchingPartial X m r).obj Δ := by
    intro Δ y hy
    rcases hy.1 with ⟨j, hjr, w, rfl⟩
    have hjm : j.1 < m := by omega
    cases m with
    | zero => omega
    | succ m' =>
      let j' : Fin (m' + 1) := ⟨j.1, hjm⟩
      let τ : ⦋m' + 1⦌ ⟶ ⦋m' + 1⦌ := SimplexCategory.δ i.succ ≫ SimplexCategory.σ j
      have hmerge : τ.toOrderHom j'.castSucc = τ.toOrderHom j'.succ := by
        change j.predAbove (i.succ.succAbove j'.castSucc) =
          j.predAbove (i.succ.succAbove j'.succ)
        have h1 : i.succ.succAbove j'.castSucc = j.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · change j.1 < r + 1; omega
        have h2 : i.succ.succAbove j'.succ = j.succ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · change j.1 + 1 < r + 1; omega
        rw [h1, h2]
        simp [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      have hfac := simplexCategory_fac_sigma_of_eq τ j' hmerge
      refine ⟨j', hjr, (X.map (SimplexCategory.δ j'.succ ≫ τ).op).app Δ w, ?_⟩
      change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ w =
        (X.map (SimplexCategory.δ j'.succ ≫ τ).op ≫ X.map (SimplexCategory.σ j').op).app Δ w
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← op_comp, ← op_comp, hfac]
  exact
    { hom :=
        { app := fun Δ ↦ TypeCat.ofHom fun z ↦
            ⟨(X.map (SimplexCategory.σ i).op).app Δ z.1, hmem_forw Δ z.1 z.2⟩
          naturality := fun {Δ₁ Δ₂} g ↦ by
            apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
            exact NatTrans.naturality_apply (X.map (SimplexCategory.σ i).op) g z.1 }
      inv :=
        { app := fun Δ ↦ TypeCat.ofHom fun y ↦
            ⟨(X.map (SimplexCategory.δ i.succ).op).app Δ y.1, hmem_back Δ y.1 y.2⟩
          naturality := fun {Δ₁ Δ₂} g ↦ by
            apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
            exact NatTrans.naturality_apply (X.map (SimplexCategory.δ i.succ).op) g y.1 }
      hom_inv_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro z
        apply Subtype.ext
        change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z.1 = z.1
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, simplexCategory_delta_succ_comp_sigma,
          op_id, CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
        apply Subtype.ext
        rcases y.2.2 with ⟨z, hz⟩
        change (X.map (SimplexCategory.σ i).op).app Δ
          ((X.map (SimplexCategory.δ i.succ).op).app Δ y.1) = y.1
        rw [← hz]
        have hret : (X.map (SimplexCategory.δ i.succ).op).app Δ
            ((X.map (SimplexCategory.σ i).op).app Δ z) = z := by
          change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z = z
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, simplexCategory_delta_succ_comp_sigma,
            op_id, CategoryTheory.Functor.map_id]; rfl
        rw [hret] }

/-- If `φ : X ⟶ Y` is a morphism of bisimplicial sets over `(A, WA)` inducing levelwise
`W`-localization equivalences `X_n ⟶ Y_n`, then every partial latching map
`horizLatchingPartialMap φ n r` induces a `W`-localization equivalence for `r ≤ n`. -/
theorem horizLatchingPartialMap_isWLocalizationEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX)
    (Q : SSet.QCat.{u})
    (hlevel : ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
          (φ.app (op ⦋n⦌))
          (fun e he ↦ by
            change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [← NatTrans.comp_app, hpφ]; exact he) Q)) :
    ∀ (n r : ℕ), r ≤ n →
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA ((horizLatchingPartial X n r).ι ≫ pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA ((horizLatchingPartial Y n r).ι ≫ pY.app (op ⦋n⦌)))
          (horizLatchingPartialMap φ n r)
          (fun e he ↦ by
            change WA.marked
              (((horizLatchingPartialMap φ n r ≫ (horizLatchingPartial Y n r).ι) ≫
                pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [horizLatchingPartialMap, SSet.Subcomplex.lift_ι, Category.assoc,
              ← NatTrans.comp_app, hpφ]
            exact he) Q) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isEmpty
      (X := (horizLatchingPartial X 0 0 : SSet.{u}))
      (Y := (horizLatchingPartial Y 0 0 : SSet.{u}))
      (fun _ ↦ ⟨fun x ↦ False.elim x.2⟩) (fun _ ↦ ⟨fun y ↦ False.elim y.2⟩) _ _ Q
  | succ m ihm =>
    intro r
    induction r with
    | zero =>
      intro _
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isEmpty
        (X := (horizLatchingPartial X (m + 1) 0 : SSet.{u}))
        (Y := (horizLatchingPartial Y (m + 1) 0 : SSet.{u}))
        (fun _ ↦ ⟨fun x ↦ by rcases x.2 with ⟨i, hi, _⟩; exact Nat.not_lt_zero i.1 hi⟩)
        (fun _ ↦ ⟨fun y ↦ by rcases y.2 with ⟨i, hi, _⟩; exact Nat.not_lt_zero i.1 hi⟩)
        _ _ Q
    | succ r ihr =>
      intro hr
      have hrlt : r < m + 1 := hr
      have hrm : r ≤ m := Nat.le_of_lt_succ hr
      let i : Fin (m + 1) := ⟨r, hrlt⟩
      let UX := horizLatchingPartial X (m + 1) r
      let VX := horizDegeneracyImage X i
      let UY := horizLatchingPartial Y (m + 1) r
      let VY := horizDegeneracyImage Y i
      have hsupX : UX ⊔ VX = horizLatchingPartial X (m + 1) (r + 1) := by
        apply le_antisymm
        · refine sup_le (fun Δ y hy ↦ ?_) (fun Δ y hy ↦ ?_)
          · rcases hy with ⟨j, hj, z, rfl⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, z, rfl⟩
          · rcases hy with ⟨z, rfl⟩
            exact ⟨i, Nat.lt_succ_self r, z, rfl⟩
        · intro Δ y hy
          rcases hy with ⟨j, hj, z, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
          · exact Or.inl ⟨j, hlt, z, rfl⟩
          · have hji : j = i := Fin.ext heq
            subst hji
            exact Or.inr ⟨z, rfl⟩
      have hsupY : UY ⊔ VY = horizLatchingPartial Y (m + 1) (r + 1) := by
        apply le_antisymm
        · refine sup_le (fun Δ y hy ↦ ?_) (fun Δ y hy ↦ ?_)
          · rcases hy with ⟨j, hj, z, rfl⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, z, rfl⟩
          · rcases hy with ⟨z, rfl⟩
            exact ⟨i, Nat.lt_succ_self r, z, rfl⟩
        · intro Δ y hy
          rcases hy with ⟨j, hj, z, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
          · exact Or.inl ⟨j, hlt, z, rfl⟩
          · have hji : j = i := Fin.ext heq
            subst hji
            exact Or.inr ⟨z, rfl⟩
      -- Induced maps on `VX ⟶ VY` and `UX ⊓ VX ⟶ UY ⊓ VY`.
      let φV : (VX : SSet.{u}) ⟶ (VY : SSet.{u}) :=
        SSet.Subcomplex.lift (VX.ι ≫ φ.app (op ⦋m + 1⦌)) (by
          rintro Δ _ ⟨⟨y, z, rfl⟩, rfl⟩
          exact ⟨(φ.app (op ⦋m⦌)).app Δ z,
            (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z).symm⟩)
      let φUV : ((UX ⊓ VX : (X.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) ⟶
          ((UY ⊓ VY : (Y.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) :=
        SSet.Subcomplex.lift ((UX ⊓ VX).ι ≫ φ.app (op ⦋m + 1⦌)) (by
          rintro Δ _ ⟨⟨y, hyU, hyV⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rcases hyU with ⟨j, hj, z, rfl⟩
            exact ⟨j, hj, (φ.app (op ⦋m⦌)).app Δ z,
              ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ j).op) Δ) z⟩
          · rcases hyV with ⟨z, rfl⟩
            exact ⟨(φ.app (op ⦋m⦌)).app Δ z,
              (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z).symm⟩)
      -- Helper: `X(σ_i) ≫ pX_{m+1} = pX_m` and similarly for `Y`.
      have hpXσ : X.map (SimplexCategory.σ i).op ≫ pX.app (op ⦋m + 1⦌) = pX.app (op ⦋m⦌) := by
        simp [constBisimplicial]
      have hpYσ : Y.map (SimplexCategory.σ i).op ≫ pY.app (op ⦋m + 1⦌) = pY.app (op ⦋m⦌) := by
        simp [constBisimplicial]
      have hpXδ : X.map (SimplexCategory.δ i.succ).op ≫ pX.app (op ⦋m⦌) = pX.app (op ⦋m + 1⦌) := by
        simp [constBisimplicial]
      have hpYδ : Y.map (SimplexCategory.δ i.succ).op ≫ pY.app (op ⦋m⦌) = pY.app (op ⦋m + 1⦌) := by
        simp [constBisimplicial]
      -- `φV` is a `W`-localization equivalence via `horizDegeneracyImageIso` and `hlevel m`.
      have hEqV : IsBicategoricalEquivalence
          (relativeInternalHomPrecompQCatOfMarking
            (WX := pullbackEdgeMarking WA (VX.ι ≫ pX.app (op ⦋m + 1⦌)))
            (WY := pullbackEdgeMarking WA (VY.ι ≫ pY.app (op ⦋m + 1⦌)))
            φV (fun e he ↦ by
              change WA.marked (((φV ≫ VY.ι) ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
              rw [SSet.Subcomplex.lift_ι, Category.assoc, ← NatTrans.comp_app, hpφ]
              exact he) Q) := by
        let eX := horizDegeneracyImageIso X i
        let eY := horizDegeneracyImageIso Y i
        have hfac : φV = eX.inv ≫ φ.app (op ⦋m⦌) ≫ eY.hom := by
          apply (cancel_mono VY.ι).1
          rw [SSet.Subcomplex.lift_ι]
          apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
          rcases y.2 with ⟨z, hz⟩
          change (φ.app (op ⦋m + 1⦌)).app Δ y.1 =
            (Y.map (SimplexCategory.σ i).op).app Δ
              ((φ.app (op ⦋m⦌)).app Δ ((X.map (SimplexCategory.δ i.succ).op).app Δ y.1))
          rw [← hz]
          have hret : (X.map (SimplexCategory.δ i.succ).op).app Δ
              ((X.map (SimplexCategory.σ i).op).app Δ z) = z := by
            change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z = z
            rw [← CategoryTheory.Functor.map_comp, ← op_comp,
              simplexCategory_delta_succ_comp_sigma, op_id, CategoryTheory.Functor.map_id]; rfl
          rw [hret]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z
        exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eX eY
          (φ.app (op ⦋m⦌)) φV hfac
          (fun e he ↦ by
            change WA.marked ((X.map (SimplexCategory.σ i).op ≫ pX.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rw [hpXσ]; exact he)
          (fun e he ↦ by
            change WA.marked ((VX.ι ≫ X.map (SimplexCategory.δ i.succ).op ≫ pX.app (op ⦋m⦌)).app (op ⦋1⦌) e)
            rw [hpXδ]; exact he)
          (fun e he ↦ by
            change WA.marked ((Y.map (SimplexCategory.σ i).op ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rw [hpYσ]; exact he)
          (fun e he ↦ by
            change WA.marked ((VY.ι ≫ Y.map (SimplexCategory.δ i.succ).op ≫ pY.app (op ⦋m⦌)).app (op ⦋1⦌) e)
            rw [hpYδ]; exact he)
          _ _ Q (hlevel m)
      -- `φUV` is a `W`-localization equivalence via `horizLatchingPartialInfIso` and `ihm r hrm`.
      have hEqUV : IsBicategoricalEquivalence
          (relativeInternalHomPrecompQCatOfMarking
            (WX := pullbackEdgeMarking WA ((UX ⊓ VX).ι ≫ pX.app (op ⦋m + 1⦌)))
            (WY := pullbackEdgeMarking WA ((UY ⊓ VY).ι ≫ pY.app (op ⦋m + 1⦌)))
            φUV (fun e he ↦ by
              change WA.marked (((φUV ≫ (UY ⊓ VY).ι) ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
              rw [SSet.Subcomplex.lift_ι, Category.assoc, ← NatTrans.comp_app, hpφ]
              exact he) Q) := by
        let eX := horizLatchingPartialInfIso X hrlt
        let eY := horizLatchingPartialInfIso Y hrlt
        have hfac : φUV = eX.inv ≫ horizLatchingPartialMap φ m r ≫ eY.hom := by
          apply (cancel_mono (UY ⊓ VY).ι).1
          rw [SSet.Subcomplex.lift_ι]
          apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
          rcases y.2.2 with ⟨z, hz⟩
          change (φ.app (op ⦋m + 1⦌)).app Δ y.1 =
            (Y.map (SimplexCategory.σ i).op).app Δ
              ((φ.app (op ⦋m⦌)).app Δ ((X.map (SimplexCategory.δ i.succ).op).app Δ y.1))
          rw [← hz]
          have hret : (X.map (SimplexCategory.δ i.succ).op).app Δ
              ((X.map (SimplexCategory.σ i).op).app Δ z) = z := by
            change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op).app Δ z = z
            rw [← CategoryTheory.Functor.map_comp, ← op_comp,
              simplexCategory_delta_succ_comp_sigma, op_id, CategoryTheory.Functor.map_id]; rfl
          rw [hret]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z
        exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eX eY
          (horizLatchingPartialMap φ m r) φUV hfac
          (fun e he ↦ by
            change WA.marked (((horizLatchingPartial X m r).ι ≫ X.map (SimplexCategory.σ i).op ≫ pX.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rw [hpXσ]; exact he)
          (fun e he ↦ by
            change WA.marked (((UX ⊓ VX).ι ≫ X.map (SimplexCategory.δ i.succ).op ≫ pX.app (op ⦋m⦌)).app (op ⦋1⦌) e)
            rw [hpXδ]; exact he)
          (fun e he ↦ by
            change WA.marked (((horizLatchingPartial Y m r).ι ≫ Y.map (SimplexCategory.σ i).op ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rw [hpYσ]; exact he)
          (fun e he ↦ by
            change WA.marked (((UY ⊓ VY).ι ≫ Y.map (SimplexCategory.δ i.succ).op ≫ pY.app (op ⦋m⦌)).app (op ⦋1⦌) e)
            rw [hpYδ]; exact he)
          _ _ Q (ihm r hrm)
      -- Glue along the union pushout `UX ⊔ VX = horizLatchingPartial X (m + 1) (r + 1)`.
      have hpoX := isPushout_subcomplex_union UX VX
      have hpoY := isPushout_subcomplex_union UY VY
      have hEqU := ihr (Nat.le_of_lt hrlt)
      let φSup : ((UX ⊔ VX : (X.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) ⟶
          ((UY ⊔ VY : (Y.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) :=
        SSet.Subcomplex.lift ((UX ⊔ VX).ι ≫ φ.app (op ⦋m + 1⦌)) (by
          rintro Δ _ ⟨⟨y, hy⟩, rfl⟩
          rw [hsupX] at hy
          rw [hsupY]
          rcases hy with ⟨j, hj, z, rfl⟩
          exact ⟨j, hj, (φ.app (op ⦋m⦌)).app Δ z,
            ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ j).op) Δ) z⟩)
      have hEqSup := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
        hpoX hpoY
        (pullbackEdgeMarking WA ((UX ⊔ VX).ι ≫ pX.app (op ⦋m + 1⦌)))
        (pullbackEdgeMarking WA ((UY ⊔ VY).ι ≫ pY.app (op ⦋m + 1⦌)))
        φUV (horizLatchingPartialMap φ (m + 1) r) φV φSup
        (by ext Δ x; rfl) (by ext Δ x; rfl) (by ext Δ x; rfl) (by ext Δ x; rfl)
        (fun e he ↦ by
          change WA.marked (((φSup ≫ (UY ⊔ VY).ι) ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
          rw [SSet.Subcomplex.lift_ι, Category.assoc, ← NatTrans.comp_app, hpφ]
          exact he) Q
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          (by
            apply diagonalFiltration_edgeMarking_ext; intro e; change WA.marked (((UX ⊓ VX).ι ≫ pX.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e) ↔
              WA.marked (((SSet.Subcomplex.homOfLE (inf_le_left : UX ⊓ VX ≤ UX) ≫
                SSet.Subcomplex.homOfLE (le_sup_left : UX ≤ UX ⊔ VX)) ≫
                (UX ⊔ VX).ι ≫ pX.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rfl)
          (by
            apply diagonalFiltration_edgeMarking_ext; intro e; change WA.marked (((UY ⊓ VY).ι ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e) ↔
              WA.marked (((SSet.Subcomplex.homOfLE (inf_le_left : UY ⊓ VY ≤ UY) ≫
                SSet.Subcomplex.homOfLE (le_sup_left : UY ≤ UY ⊔ VY)) ≫
                (UY ⊔ VY).ι ≫ pY.app (op ⦋m + 1⦌)).app (op ⦋1⦌) e)
            rfl) _ _ _ Q hEqUV)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          rfl rfl _ _ _ Q hEqU)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
          rfl rfl _ _ _ Q hEqV)
      -- Transport along `hsupX` and `hsupY`.
      let eSupX : ((UX ⊔ VX : (X.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) ≅
          (horizLatchingPartial X (m + 1) (r + 1) : SSet.{u}) :=
        subcomplexIsoOfEq hsupX
      let eSupY : ((UY ⊔ VY : (Y.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) ≅
          (horizLatchingPartial Y (m + 1) (r + 1) : SSet.{u}) :=
        subcomplexIsoOfEq hsupY
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eSupX eSupY
        φSup (horizLatchingPartialMap φ (m + 1) (r + 1)) (by ext Δ x; rfl)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hEqSup

/-- Every horizontal latching map `horizLatchingMap φ n : L_n X ⟶ L_n Y` induces a
`W`-localization equivalence whenever `φ : X ⟶ Y` is a levelwise `W`-localization equivalence
over `(A, WA)`. -/
theorem horizLatchingMap_isWLocalizationEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX)
    (Q : SSet.QCat.{u})
    (hlevel : ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
          (φ.app (op ⦋n⦌))
          (fun e he ↦ by
            change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [← NatTrans.comp_app, hpφ]; exact he) Q))
    (n : ℕ) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
        (horizLatchingMap φ n)
        (fun e he ↦ by
          change WA.marked
            (((horizLatchingMap φ n ≫ (horizLatching Y n).ι) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [horizLatchingMap, SSet.Subcomplex.lift_ι, Category.assoc,
            ← NatTrans.comp_app, hpφ]
          exact he) Q) := by
  let eX := subcomplexIsoOfEq (horizLatchingPartial_eq_horizLatching X n)
  let eY := subcomplexIsoOfEq (horizLatchingPartial_eq_horizLatching Y n)
  have hfac : horizLatchingMap φ n = eX.inv ≫ horizLatchingPartialMap φ n n ≫ eY.hom := by
    ext Δ x; rfl
  have hpart := horizLatchingPartialMap_isWLocalizationEquivalence WA pX pY φ hpφ Q hlevel n n le_rfl
  have heXinv := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso eX.symm
    (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
    (WY := pullbackEdgeMarking WA ((horizLatchingPartial X n n).ι ≫ pX.app (op ⦋n⦌)))
    (fun _ h ↦ h) (fun _ h ↦ h) Q
  have heY := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso eY
    (WX := pullbackEdgeMarking WA ((horizLatchingPartial Y n n).ι ≫ pY.app (op ⦋n⦌)))
    (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
    (fun _ h ↦ h) (fun _ h ↦ h) Q
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
        (horizLatchingMap φ n)
        (fun e he ↦ by
          change WA.marked
            (((horizLatchingMap φ n ≫ (horizLatching Y n).ι) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [horizLatchingMap, SSet.Subcomplex.lift_ι, Category.assoc,
            ← NatTrans.comp_app, hpφ]
          exact he) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WA ((horizLatchingPartial Y n n).ι ≫ pY.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
        eY.hom (fun _ h ↦ h) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WA ((horizLatchingPartial X n n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatchingPartial Y n n).ι ≫ pY.app (op ⦋n⦌)))
        (horizLatchingPartialMap φ n n)
        (fun e he ↦ by
          change WA.marked
            (((horizLatchingPartialMap φ n n ≫ (horizLatchingPartial Y n n).ι) ≫
              pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [horizLatchingPartialMap, SSet.Subcomplex.lift_ι, Category.assoc,
            ← NatTrans.comp_app, hpφ]
          exact he) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatchingPartial X n n).ι ≫ pX.app (op ⦋n⦌)))
        eX.inv (fun _ h ↦ h) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp,
      relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  rw [hcomp]
  exact heY.comp (hpart.comp heXinv)

/-- The projection `bisimplicialDiag X ⟶ A` induced by `p : X ⟶ constBisimplicial A`. -/
def bisimplicialDiagProj (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (p : X ⟶ constBisimplicial A) :
    bisimplicialDiag X ⟶ A :=
  (bisimplicialDiagIso X).hom ≫ bisimplicialDiagonalProj X A p

/-- The edge marking on `bisimplicialDiag X` pulled back from `(A, WA)` along `p`. -/
def bisimplicialDiagMarking (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (p : X ⟶ constBisimplicial A) :
    EdgeMarking (bisimplicialDiag X) :=
  pullbackEdgeMarking WA (bisimplicialDiagProj X A p)

/-- Every horizontal skeletal stage `horizSkMap φ n : horizSk X n ⟶ horizSk Y n` induces a
`W`-localization equivalence whenever `φ : X ⟶ Y` is a levelwise `W`-localization equivalence
over `(A, WA)`. -/
theorem horizSkMap_isWLocalizationEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX)
    (Q : SSet.QCat.{u})
    (hlevel : ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
          (φ.app (op ⦋n⦌))
          (fun e he ↦ by
            change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [← NatTrans.comp_app, hpφ]; exact he) Q)) :
    ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n).ι)
          (WY := pullbackEdgeMarking (bisimplicialDiagMarking Y A WA pY) (horizSk Y n).ι)
          (horizSkMap φ n)
          (fun e he ↦ by
            change WA.marked
              (((horizSkMap φ n ≫ (horizSk Y n).ι) ≫ bisimplicialDiagProj Y A pY).app (op ⦋1⦌) e)
            rw [horizSkMap_comp_ι, Category.assoc]
            have hproj : bisimplicialDiagMap φ ≫ bisimplicialDiagProj Y A pY =
                bisimplicialDiagProj X A pX := by
              rw [← hpφ]; ext Δ x; rfl
            rw [hproj]
            exact he) Q) := by
  intro n
  induction n with
  | zero =>
    exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isEmpty
      (fun Δ ↦ ⟨fun x ↦ by rcases x.2 with ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk⟩)
      (fun Δ ↦ ⟨fun y ↦ by rcases y.2 with ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk⟩)
      _ _ Q
  | succ n ih =>
    -- Identify `horizAttachUnion X n` as the union of `∂Δ[n] ⊗ X_n` and `Δ[n] ⊗ L_n X`.
    let BX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex :=
      { obj := fun Δ ↦ { p | p.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj Δ }
        map := fun g _ hp ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map g hp }
    let LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex :=
      { obj := fun Δ ↦ { p | p.2 ∈ (horizLatching X n).obj Δ }
        map := fun g _ hp ↦ (horizLatching X n).map g hp }
    let BY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex :=
      { obj := fun Δ ↦ { p | p.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj Δ }
        map := fun g _ hp ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map g hp }
    let LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex :=
      { obj := fun Δ ↦ { p | p.2 ∈ (horizLatching Y n).obj Δ }
        map := fun g _ hp ↦ (horizLatching Y n).map g hp }
    have hsupX : BX ⊔ LX = horizAttachUnion X n := by ext Δ p; rfl
    have hsupY : BY ⊔ LY = horizAttachUnion Y n := by ext Δ p; rfl
    -- Projection compatibility: `horizAttachMap X n ≫ (horizSk X (n + 1)).ι ≫ proj = snd ≫ pX_n`.
    have hattachProjX : horizAttachMap X n ≫ (horizSk X (n + 1)).ι ≫ bisimplicialDiagProj X A pX =
        CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      have hnat := NatTrans.congr_app (pX.naturality (SSet.stdSimplex.objEquiv p.1).op) Δ
      exact ConcreteCategory.congr_hom hnat p.2
    have hattachProjY : horizAttachMap Y n ≫ (horizSk Y (n + 1)).ι ≫ bisimplicialDiagProj Y A pY =
        CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) := by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      have hnat := NatTrans.congr_app (pY.naturality (SSet.stdSimplex.objEquiv p.1).op) Δ
      exact ConcreteCategory.congr_hom hnat p.2
    -- Induced maps on `horizAttachUnion`, `BX`, `LX`, `BX ⊓ LX`.
    let φU : (horizAttachUnion X n : SSet.{u}) ⟶ (horizAttachUnion Y n : SSet.{u}) :=
      SSet.Subcomplex.lift ((horizAttachUnion X n).ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌))) (by
        rintro Δ _ ⟨⟨p, hp⟩, rfl⟩
        rcases hp with hp1 | hp2
        · exact Or.inl hp1
        · refine Or.inr ?_
          rcases hp2 with ⟨k, hk, σ, z, hz⟩
          refine ⟨k, hk, σ, (φ.app (op ⦋k⦌)).app Δ z, ?_⟩
          change (φ.app (op ⦋n⦌)).app Δ p.2 = _
          rw [hz]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.op) Δ) z)
    let φB : (BX : SSet.{u}) ⟶ (BY : SSet.{u}) :=
      SSet.Subcomplex.lift (BX.ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌))) (by
        rintro Δ _ ⟨⟨p, hp⟩, rfl⟩; exact hp)
    let φL : (LX : SSet.{u}) ⟶ (LY : SSet.{u}) :=
      SSet.Subcomplex.lift (LX.ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌))) (by
        rintro Δ _ ⟨⟨p, k, hk, σ, z, hz⟩, rfl⟩
        refine ⟨k, hk, σ, (φ.app (op ⦋k⦌)).app Δ z, ?_⟩
        change (φ.app (op ⦋n⦌)).app Δ p.2 = _
        rw [hz]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.op) Δ) z)
    let φBL : ((BX ⊓ LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) ⟶
        ((BY ⊓ LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
      SSet.Subcomplex.lift ((BX ⊓ LX).ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌))) (by
        rintro Δ _ ⟨⟨p, hp1, k, hk, σ, z, hz⟩, rfl⟩
        refine ⟨hp1, k, hk, σ, (φ.app (op ⦋k⦌)).app Δ z, ?_⟩
        change (φ.app (op ⦋n⦌)).app Δ p.2 = _
        rw [hz]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.op) Δ) z)
    -- `φB` is a `W`-localization equivalence via `∂Δ[n] ⊗ X_n ≅ BX` and `subcomplexStdSimplex_prod`.
    have hEqB : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (BX.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (BY.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)))
          φB (fun e he ↦ by
            change WA.marked ((φB ≫ BY.ι ≫ CartesianMonoidalCategory.snd _ _ ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            have h : φB ≫ BY.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) =
                BX.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
              rw [← hpφ]; ext Δ p; rfl
            rw [h]; exact he) Q) := by
      let eBX : (∂Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌) ≅ (BX : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      let eBY : (∂Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌) ≅ (BY : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      have hsub := subcomplexStdSimplex_prod_isWLocalizationEquivalence n
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (φ.app (op ⦋n⦌))
        (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
        (fun e he ↦ by
          change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [← NatTrans.comp_app, hpφ]; exact he) Q (hlevel n)
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eBX eBY
        (𝟙 (∂Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) φB (by ext Δ p; rfl)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hsub
    -- `φL` is a `W`-localization equivalence via `Δ[n] ⊗ L_n X ≅ LX` and `horizLatchingMap`.
    have hlat := horizLatchingMap_isWLocalizationEquivalence WA pX pY φ hpφ Q hlevel n
    have hEqL : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (LX.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (LY.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)))
          φL (fun e he ↦ by
            change WA.marked ((φL ≫ LY.ι ≫ CartesianMonoidalCategory.snd _ _ ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            have h : φL ≫ LY.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) =
                LX.ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
              rw [← hpφ]; ext Δ p; rfl
            rw [h]; exact he) Q) := by
      let eLX : (Δ[n] : SSet.{u}) ⊗ (horizLatching X n : SSet.{u}) ≅ (LX : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      let eLY : (Δ[n] : SSet.{u}) ⊗ (horizLatching Y n : SSet.{u}) ≅ (LY : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      have hprod := prodStdSimplexMap_isWLocalizationEquivalence n (horizLatchingMap φ n)
        (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
        (fun e he ↦ by
          change WA.marked
            (((horizLatchingMap φ n ≫ (horizLatching Y n).ι) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [horizLatchingMap, SSet.Subcomplex.lift_ι, Category.assoc,
            ← NatTrans.comp_app, hpφ]
          exact he) Q hlat
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eLX eLY
        (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ horizLatchingMap φ n) φL (by ext Δ p; rfl)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hprod
    -- `φBL` is a `W`-localization equivalence via `∂Δ[n] ⊗ L_n X ≅ BX ⊓ LX`.
    have hEqBL : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA ((BX ⊓ LX).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA ((BY ⊓ LY).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)))
          φBL (fun e he ↦ by
            change WA.marked ((φBL ≫ (BY ⊓ LY).ι ≫ CartesianMonoidalCategory.snd _ _ ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            have h : φBL ≫ (BY ⊓ LY).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) =
                (BX ⊓ LX).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
              rw [← hpφ]; ext Δ p; rfl
            rw [h]; exact he) Q) := by
      let eBLX : (∂Δ[n] : SSet.{u}) ⊗ (horizLatching X n : SSet.{u}) ≅
          ((BX ⊓ LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      let eBLY : (∂Δ[n] : SSet.{u}) ⊗ (horizLatching Y n : SSet.{u}) ≅
          ((BY ⊓ LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      have hsub := subcomplexStdSimplex_prod_isWLocalizationEquivalence n
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (horizLatchingMap φ n)
        (WX := pullbackEdgeMarking WA ((horizLatching X n).ι ≫ pX.app (op ⦋n⦌)))
        (WY := pullbackEdgeMarking WA ((horizLatching Y n).ι ≫ pY.app (op ⦋n⦌)))
        (fun e he ↦ by
          change WA.marked
            (((horizLatchingMap φ n ≫ (horizLatching Y n).ι) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          rw [horizLatchingMap, SSet.Subcomplex.lift_ι, Category.assoc,
            ← NatTrans.comp_app, hpφ]
          exact he) Q hlat
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eBLX eBLY
        (𝟙 (∂Δ[n] : SSet.{u}) ⊗ₘ horizLatchingMap φ n) φBL (by ext Δ p; rfl)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hsub
    -- Glue `BX ⊔ LX = horizAttachUnion X n`.
    have hEqU : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA ((horizAttachUnion X n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA ((horizAttachUnion Y n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)))
          φU (fun e he ↦ by
            change WA.marked ((φU ≫ (horizAttachUnion Y n).ι ≫ CartesianMonoidalCategory.snd _ _ ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            have h : φU ≫ (horizAttachUnion Y n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) =
                (horizAttachUnion X n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
              rw [← hpφ]; ext Δ p; rfl
            rw [h]; exact he) Q) := by
      have hpoUX := isPushout_subcomplex_union BX LX
      have hpoUY := isPushout_subcomplex_union BY LY
      let φSup : ((BX ⊔ LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) ⟶
          ((BY ⊔ LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
        (subcomplexIsoOfEq hsupX).hom ≫ φU ≫ (subcomplexIsoOfEq hsupY).inv
      have hEqSup := isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
        hpoUX hpoUY
        (pullbackEdgeMarking WA ((BX ⊔ LX).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)))
        (pullbackEdgeMarking WA ((BY ⊔ LY).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)))
        φBL φB φL φSup
        (by ext Δ p; rfl) (by ext Δ p; rfl) (by ext Δ p; rfl) (by ext Δ p; rfl)
        (fun e he ↦ by
          change WA.marked ((φSup ≫ (BY ⊔ LY).ι ≫ CartesianMonoidalCategory.snd _ _ ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
          have h : φSup ≫ (BY ⊔ LY).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌) =
              (BX ⊔ LX).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌) := by
            rw [← hpφ]; ext Δ p; rfl
          rw [h]; exact he) Q
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq' rfl rfl _ _ _ Q hEqBL)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq' rfl rfl _ _ _ Q hEqB)
        (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq' rfl rfl _ _ _ Q hEqL)
      let eUX := subcomplexIsoOfEq hsupX
      let eUY := subcomplexIsoOfEq hsupY
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eUX eUY
        φSup φU (by ext Δ p; rfl)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hEqSup
    -- Now glue along `horizSk_isPushout`!
    have hcell := prodStdSimplexMap_isWLocalizationEquivalence n (φ.app (op ⦋n⦌))
      (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
      (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
      (fun e he ↦ by
        change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
        rw [← NatTrans.comp_app, hpφ]; exact he) Q (hlevel n)
    have hAB : φU ≫ (horizAttachUnion Y n).ι =
        (horizAttachUnion X n).ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) :=
      SSet.Subcomplex.lift_ι _ _
    have hBD : (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) ≫ horizAttachMap Y n =
        horizAttachMap X n ≫ horizSkMap φ (n + 1) := by
      apply (cancel_mono (horizSk Y (n + 1)).ι).1
      rw [Category.assoc, Category.assoc, horizSkMap_comp_ι]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (φ.naturality (SSet.stdSimplex.objEquiv p.1).op) Δ) p.2).symm
    have hAC : φU ≫ horizAttachUnionMap Y n = horizAttachUnionMap X n ≫ horizSkMap φ n := by
      apply (cancel_mono (horizSk Y n).ι).1
      rw [Category.assoc, Category.assoc, horizSkMap_comp_ι]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (φ.naturality (SSet.stdSimplex.objEquiv p.1.1).op) Δ) p.1.2).symm
    have hCD : horizSkMap φ n ≫ SSet.Subcomplex.homOfLE ((horizSk Y).monotone (Nat.le_succ n)) =
        SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n)) ≫ horizSkMap φ (n + 1) :=
      (horizSkMap_compat φ n).symm
    exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
      (horizSk_isPushout X n) (horizSk_isPushout Y n)
      (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X (n + 1)).ι)
      (pullbackEdgeMarking (bisimplicialDiagMarking Y A WA pY) (horizSk Y (n + 1)).ι)
      φU (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) (horizSkMap φ n) (horizSkMap φ (n + 1))
      hAB hAC hBD hCD _ Q
      (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
        (by
          apply diagonalFiltration_edgeMarking_ext; intro e
          change WA.marked
              (((horizAttachUnion X n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)).app (op ⦋1⦌) e) ↔
            WA.marked
              ((((horizAttachUnion X n).ι ≫ horizAttachMap X n) ≫ (horizSk X (n + 1)).ι ≫ bisimplicialDiagProj X A pX).app (op ⦋1⦌) e)
          rw [Category.assoc, hattachProjX]; rfl)
        (by
          apply diagonalFiltration_edgeMarking_ext; intro e
          change WA.marked
              (((horizAttachUnion Y n).ι ≫ CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e) ↔
            WA.marked
              ((((horizAttachUnion Y n).ι ≫ horizAttachMap Y n) ≫ (horizSk Y (n + 1)).ι ≫ bisimplicialDiagProj Y A pY).app (op ⦋1⦌) e)
          rw [Category.assoc, hattachProjY]; rfl)
        _ _ _ Q hEqU)
      (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
        (by
          apply diagonalFiltration_edgeMarking_ext; intro e
          change WA.marked
              ((CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (X.obj (op ⦋n⦌)) ≫ pX.app (op ⦋n⦌)).app (op ⦋1⦌) e) ↔
            WA.marked
              ((horizAttachMap X n ≫ (horizSk X (n + 1)).ι ≫ bisimplicialDiagProj X A pX).app (op ⦋1⦌) e)
          rw [hattachProjX]; rfl)
        (by
          apply diagonalFiltration_edgeMarking_ext; intro e
          change WA.marked
              ((CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) (Y.obj (op ⦋n⦌)) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e) ↔
            WA.marked
              ((horizAttachMap Y n ≫ (horizSk Y (n + 1)).ι ≫ bisimplicialDiagProj Y A pY).app (op ⦋1⦌) e)
          rw [hattachProjY]; rfl)
        _ _ _ Q hcell)
      (isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
        rfl rfl _ _ _ Q ih)

end HorizontalSkeletalFiltrationEquivalence

/-! ## Section 2: Colimit-to-tower bridge and DG path under-slice wiring -/

section ColimitToTowerBridgeAndDGPathWiring

/-- Hypothesis that every levelwise bicategorical equivalence between sequential
`QCatIsofibration` towers in `SSet.QCat.{u}` induces a bicategorical equivalence on their
limit quasicategories `qcatTowerLimitMap`. -/
def QCatIsofibrationTowerEquivHypothesis : Prop :=
  ∀ (F G : ℕᵒᵖ ⥤ SSet.QCat.{u})
    (hF : ∀ n : ℕ, QCatIsofibration ((F.map (homOfLE (Nat.le_succ n)).op).hom))
    (hG : ∀ n : ℕ, QCatIsofibration ((G.map (homOfLE (Nat.le_succ n)).op).hom))
    (α : F ⟶ G),
    (∀ n : ℕ, IsBicategoricalEquivalence (α.app (op n))) →
    IsBicategoricalEquivalence (qcatTowerLimitMap α hF hG)

/-- The sequential tower `n ↦ Fun_W(horizSk X n, Q)` in `SSet.QCat.{u}` induced by the
horizontal skeletal filtration of `bisimplicialDiag X`. -/
def horizSkRelHomTower (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u}) :
    ℕᵒᵖ ⥤ SSet.QCat.{u} where
  obj j :=
    relativeInternalHomQCat
      (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j.unop).ι)
      Q.obj (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _)
  map {j₁ j₂} f :=
    relativeInternalHomPrecompQCatOfMarking
      (WX := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j₂.unop).ι)
      (WY := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j₁.unop).ι)
      (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop)))
      (fun _ h ↦ h) Q
  map_id j := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom (𝟙 j).unop)))
        (fun _ h ↦ h) Q ≫ (relativeInternalHom _ Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom _ Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.id_comp]
    have hid : SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom (𝟙 j).unop)) =
        𝟙 (horizSk X j.unop : SSet.{u}) := by ext Δ x; rfl
    rw [hid]
    simp [internalHomPrecomp]
  map_comp {j₁ j₂ j₃} f g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom (f ≫ g).unop)))
        (fun _ h ↦ h) Q ≫ (relativeInternalHom _ Q.obj).ι =
      (relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop)))
        (fun _ h ↦ h) Q ≫
      relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom g.unop)))
        (fun _ h ↦ h) Q) ≫ (relativeInternalHom _ Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp]
    rfl

/-- Every transition map in `horizSkRelHomTower` is a `QCatIsofibration`. -/
theorem horizSkRelHomTower_isofibration (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u}) (n : ℕ) :
    QCatIsofibration
      (((horizSkRelHomTower X A WA pX Q).map (homOfLE (Nat.le_succ n)).op).hom) :=
  qcatIsofibration_relativeInternalHomPrecomp_of_mono
    (SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n))) (fun _ h ↦ h) Q

private lemma horizSkMap_preservesMarking {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}}
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX) (n : ℕ) :
    ∀ e : (horizSk X n : SSet.{u}) _⦋1⦌,
      (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n).ι).marked e →
        (pullbackEdgeMarking (bisimplicialDiagMarking Y A WA pY) (horizSk Y n).ι).marked
          ((horizSkMap φ n).app (op ⦋1⦌) e) := by
  intro e he
  change WA.marked
    (((horizSkMap φ n ≫ (horizSk Y n).ι) ≫ bisimplicialDiagProj Y A pY).app (op ⦋1⦌) e)
  rw [horizSkMap_comp_ι, Category.assoc]
  have hproj : bisimplicialDiagMap φ ≫ bisimplicialDiagProj Y A pY =
      bisimplicialDiagProj X A pX := by
    rw [← hpφ]; ext Δ x; rfl
  rw [hproj]
  exact he

/-- Natural transformation of `horizSkRelHomTower`s induced by a morphism `φ : X ⟶ Y` over
`(A, WA)`. -/
def horizSkRelHomTowerMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX) (Q : SSet.QCat.{u}) :
    horizSkRelHomTower Y A WA pY Q ⟶ horizSkRelHomTower X A WA pX Q where
  app j :=
    relativeInternalHomPrecompQCatOfMarking
      (WX := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j.unop).ι)
      (WY := pullbackEdgeMarking (bisimplicialDiagMarking Y A WA pY) (horizSk Y j.unop).ι)
      (horizSkMap φ j.unop)
      (horizSkMap_preservesMarking WA pX pY φ hpφ j.unop) Q
  naturality {j₁ j₂} f := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
    change (relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk Y).monotone (leOfHom f.unop))) (fun _ h ↦ h) Q ≫
      relativeInternalHomPrecompOfMarking (horizSkMap φ j₂.unop)
        (horizSkMap_preservesMarking WA pX pY φ hpφ j₂.unop) Q) ≫
        (relativeInternalHom _ Q.obj).ι =
      (relativeInternalHomPrecompOfMarking (horizSkMap φ j₁.unop)
        (horizSkMap_preservesMarking WA pX pY φ hpφ j₁.unop) Q ≫
      relativeInternalHomPrecompOfMarking
        (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop))) (fun _ h ↦ h) Q) ≫
        (relativeInternalHom _ Q.obj).ι
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
      Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp]
    have hsq : horizSkMap φ j₂.unop ≫ SSet.Subcomplex.homOfLE ((horizSk Y).monotone (leOfHom f.unop)) =
        SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop)) ≫ horizSkMap φ j₁.unop := by
      apply (cancel_mono (horizSk Y j₁.unop).ι).1
      rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, horizSkMap_comp_ι,
        Category.assoc, horizSkMap_comp_ι, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
    rw [hsq]

private lemma mem_horizSk_len_succ (X : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (Δ : SimplexCategoryᵒᵖ) (x : (bisimplicialDiag X).obj Δ) :
    x ∈ (horizSk X (Δ.unop.len + 1)).obj Δ := by
  refine ⟨Δ.unop.len, Nat.lt_succ_self _, 𝟙 Δ.unop, x, ?_⟩
  rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- The cone `Fun_W(bisimplicialDiag X, Q) ⟶ horizSkRelHomTower X A WA pX Q` in `SSet.{u}`
is a limit cone (reflecting the colimit `⨆ n, horizSk X n = ⊤`). -/
def horizSkRelHomDiagCone (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u}) :
    Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory) where
  pt := (relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj : SSet.{u})
  π :=
    { app := fun j ↦
        relativeInternalHomPrecompOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j.unop).ι)
          (WY := bisimplicialDiagMarking X A WA pX)
          (horizSk X j.unop).ι (fun _ h ↦ h) Q
      naturality := fun {j₁ j₂} f ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Functor.comp_obj, Functor.comp_map]
        apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
        change relativeInternalHomPrecompOfMarking (horizSk X j₂.unop).ι (fun _ h ↦ h) Q ≫
            (relativeInternalHom _ Q.obj).ι =
          (relativeInternalHomPrecompOfMarking (horizSk X j₁.unop).ι (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking
              (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop)))
              (fun _ h ↦ h) Q) ≫
            (relativeInternalHom _ Q.obj).ι
        rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
          SSet.Subcomplex.homOfLE_ι] }

private lemma horizSkRelHomDiag_uncurry_compat (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory))
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    (SSet.Subcomplex.homOfLE ((horizSk X).monotone hle) ▷ s.pt) ≫
      MonoidalClosed.uncurry
        (s.π.app (op n₂) ≫
          (relativeInternalHom
            (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n₂).ι) Q.obj).ι) =
      MonoidalClosed.uncurry
        (s.π.app (op n₁) ≫
          (relativeInternalHom
            (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n₁).ι) Q.obj).ι) := by
  let W := bisimplicialDiagMarking X A WA pX
  let Wn : ∀ n : ℕ, EdgeMarking (horizSk X n : SSet.{u}) := fun n ↦
    pullbackEdgeMarking W (horizSk X n).ι
  rw [← MonoidalClosed.uncurry_pre_app]
  congr 1
  change (s.π.app (op n₂) ≫ (relativeInternalHom (Wn n₂) Q.obj).ι) ≫
      internalHomPrecomp (SSet.Subcomplex.homOfLE ((horizSk X).monotone hle)) Q.obj =
    s.π.app (op n₁) ≫ (relativeInternalHom (Wn n₁) Q.obj).ι
  rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι (WX := Wn n₁) (WY := Wn n₂)
    (SSet.Subcomplex.homOfLE ((horizSk X).monotone hle)) (fun _ h ↦ h) Q,
    ← Category.assoc]
  exact congrArg (· ≫ (relativeInternalHom (Wn n₁) Q.obj).ι) (s.w (homOfLE hle).op)

private lemma horizSkRelHomDiag_uncurry_indep (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory))
    {n₁ n₂ : ℕ} (Δ : SimplexCategoryᵒᵖ)
    (x : (bisimplicialDiag X).obj Δ) (t : s.pt.obj Δ)
    (hx₁ : x ∈ (horizSk X n₁).obj Δ) (hx₂ : x ∈ (horizSk X n₂).obj Δ) :
    (MonoidalClosed.uncurry
      (s.π.app (op n₁) ≫
        (relativeInternalHom
          (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n₁).ι) Q.obj).ι)).app Δ
      (⟨x, hx₁⟩, t) =
    (MonoidalClosed.uncurry
      (s.π.app (op n₂) ≫
        (relativeInternalHom
          (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n₂).ι) Q.obj).ι)).app Δ
      (⟨x, hx₂⟩, t) := by
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (horizSkRelHomDiag_uncurry_compat X A WA pX Q s (le_max_left n₁ n₂)) Δ)
    ((⟨x, hx₁⟩, t) : ((horizSk X n₁ : SSet.{u}) ⊗ s.pt).obj Δ)
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (horizSkRelHomDiag_uncurry_compat X A WA pX Q s (le_max_right n₁ n₂)) Δ)
    ((⟨x, hx₂⟩, t) : ((horizSk X n₂ : SSet.{u}) ⊗ s.pt).obj Δ)
  exact h1.symm.trans h2

private def horizSkRelHomDiag_uDiag (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory)) :
    bisimplicialDiag X ⊗ s.pt ⟶ Q.obj where
  app Δ := TypeCat.ofHom fun p ↦
    (MonoidalClosed.uncurry
      (s.π.app (op (Δ.unop.len + 1)) ≫
        (relativeInternalHom
          (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX)
            (horizSk X (Δ.unop.len + 1)).ι) Q.obj).ι)).app Δ
      (⟨p.1, mem_horizSk_len_succ X Δ p.1⟩, p.2)
  naturality {Δ₁ Δ₂} θ := by
    apply ConcreteCategory.hom_ext; intro p
    let M := max (Δ₁.unop.len + 1) (Δ₂.unop.len + 1)
    have hle1 : Δ₁.unop.len + 1 ≤ M := le_max_left (Δ₁.unop.len + 1) (Δ₂.unop.len + 1)
    have hx1M : p.1 ∈ (horizSk X M).obj Δ₁ :=
      (horizSk X).monotone hle1 Δ₁ (mem_horizSk_len_succ X Δ₁ p.1)
    have h1 := horizSkRelHomDiag_uncurry_indep X A WA pX Q s Δ₁ p.1 p.2
      (mem_horizSk_len_succ X Δ₁ p.1) hx1M
    have h2 := horizSkRelHomDiag_uncurry_indep X A WA pX Q s Δ₂
      ((bisimplicialDiag X).map θ p.1) (s.pt.map θ p.2)
      (mem_horizSk_len_succ X Δ₂ ((bisimplicialDiag X).map θ p.1))
      ((horizSk X M).map θ hx1M)
    let f₁ := s.π.app (op (Δ₁.unop.len + 1)) ≫
      (relativeInternalHom
        (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX)
          (horizSk X (Δ₁.unop.len + 1)).ι) Q.obj).ι
    let f₂ := s.π.app (op (Δ₂.unop.len + 1)) ≫
      (relativeInternalHom
        (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX)
          (horizSk X (Δ₂.unop.len + 1)).ι) Q.obj).ι
    change (MonoidalClosed.uncurry f₂).app Δ₂
        (⟨(bisimplicialDiag X).map θ p.1,
          mem_horizSk_len_succ X Δ₂ ((bisimplicialDiag X).map θ p.1)⟩, s.pt.map θ p.2) =
      Q.obj.map θ ((MonoidalClosed.uncurry f₁).app Δ₁
        (⟨p.1, mem_horizSk_len_succ X Δ₁ p.1⟩, p.2))
    rw [h1, h2]
    exact NatTrans.naturality_apply
      (MonoidalClosed.uncurry
        (s.π.app (op M) ≫
          (relativeInternalHom
            (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X M).ι) Q.obj).ι))
      θ ((⟨p.1, hx1M⟩, p.2) : ((horizSk X M : SSet.{u}) ⊗ s.pt).obj Δ₁)

private lemma horizSkRelHomDiag_uDiag_restr (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory)) (n : ℕ) :
    ((horizSk X n).ι ▷ s.pt) ≫ horizSkRelHomDiag_uDiag X A WA pX Q s =
      MonoidalClosed.uncurry
        (s.π.app (op n) ≫
          (relativeInternalHom
            (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n).ι) Q.obj).ι) := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
  exact horizSkRelHomDiag_uncurry_indep X A WA pX Q s Δ p.1.1 p.2
    (mem_horizSk_len_succ X Δ p.1.1) p.1.2

private lemma horizSkRelHomDiag_curry_pre (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory)) (n : ℕ) :
    MonoidalClosed.curry (horizSkRelHomDiag_uDiag X A WA pX Q s) ≫
        internalHomPrecomp (horizSk X n).ι Q.obj =
      s.π.app (op n) ≫
        (relativeInternalHom
          (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X n).ι) Q.obj).ι := by
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry
      (MonoidalClosed.curry (horizSkRelHomDiag_uDiag X A WA pX Q s) ≫
        (MonoidalClosed.pre (horizSk X n).ι).app Q.obj) = _
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
  exact horizSkRelHomDiag_uDiag_restr X A WA pX Q s n

private lemma horizSkRelHomDiagLift_mem (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory))
    (lAmb : s.pt ⟶ (ihom (bisimplicialDiag X)).obj Q.obj)
    (hpre : lAmb ≫ internalHomPrecomp (horizSk X 2).ι Q.obj =
      s.π.app (op 2) ≫
        (relativeInternalHom
          (pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X 2).ι) Q.obj).ι) :
    SSet.Subcomplex.range lAmb ≤ relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj := by
  let W := bisimplicialDiagMarking X A WA pX
  let W2 : EdgeMarking (horizSk X 2 : SSet.{u}) := pullbackEdgeMarking W (horizSk X 2).ι
  rintro Δ _ ⟨t, rfl⟩
  intro i e he
  have he2 : e ∈ (horizSk X 2).obj (op ⦋1⦌) := mem_horizSk_len_succ X (op ⦋1⦌) e
  let t0 : s.pt _⦋0⦌ := s.pt.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op t
  let v2 : (relativeInternalHom W2 Q.obj : SSet.{u}) _⦋0⦌ :=
    (s.π.app (op 2)).app (op ⦋0⦌) t0
  have hv2_mem : v2.1 ∈ (relativeInternalHom W2 Q.obj).obj (op ⦋0⦌) := v2.2
  rw [mem_relativeInternalHom_zero_iff] at hv2_mem
  have hinv2 := hv2_mem ⟨e, he2⟩ he
  have hnat : ((ihom (bisimplicialDiag X)).obj Q.obj).map
        (SimplexCategory.const ⦋0⦌ Δ.unop i).op (lAmb.app Δ t) =
      lAmb.app (op ⦋0⦌) t0 :=
    (NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ Δ.unop i).op t).symm
  have hpre2 := ConcreteCategory.congr_hom (NatTrans.congr_app hpre (op ⦋0⦌)) t0
  rw [NatTrans.comp_app, CategoryTheory.types_comp_apply,
    NatTrans.comp_app, CategoryTheory.types_comp_apply] at hpre2
  have hmap_eq : (horizSk X 2).ι ≫
      internalHomVertexMap (bisimplicialDiag X) Q.obj (lAmb.app (op ⦋0⦌) t0) =
      internalHomVertexMap (horizSk X 2 : SSet.{u}) Q.obj v2.1 := by
    rw [← internalHomVertexMap_precomp (horizSk X 2).ι (lAmb.app (op ⦋0⦌) t0)]
    exact congrArg (internalHomVertexMap (horizSk X 2 : SSet.{u}) Q.obj) hpre2
  rw [hnat]
  have hgoal : EdgeIsEquivalence
      ((SSet.Edge.mk' (⟨e, he2⟩ : (horizSk X 2 : SSet.{u}) _⦋1⦌)).map
        ((horizSk X 2).ι ≫
          internalHomVertexMap (bisimplicialDiag X) Q.obj (lAmb.app (op ⦋0⦌) t0))) := by
    rw [hmap_eq]; exact hinv2
  exact hgoal

private def horizSkRelHomDiagLift (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u})
    (s : Cone (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory)) :
    s.pt ⟶ (relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj : SSet.{u}) :=
  SSet.Subcomplex.lift (MonoidalClosed.curry (horizSkRelHomDiag_uDiag X A WA pX Q s))
    (horizSkRelHomDiagLift_mem X A WA pX Q s
      (MonoidalClosed.curry (horizSkRelHomDiag_uDiag X A WA pX Q s))
      (horizSkRelHomDiag_curry_pre X A WA pX Q s 2))

/-- Proof that `horizSkRelHomDiagCone` is a limit cone in `SSet.{u}`. -/
def horizSkRelHomDiagConeIsLimit (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u}) :
    IsLimit (horizSkRelHomDiagCone X A WA pX Q) where
  lift s := horizSkRelHomDiagLift X A WA pX Q s
  fac s j := by
    let W := bisimplicialDiagMarking X A WA pX
    let Wn : ∀ n : ℕ, EdgeMarking (horizSk X n : SSet.{u}) := fun n ↦
      pullbackEdgeMarking W (horizSk X n).ι
    apply (cancel_mono (relativeInternalHom (Wn j.unop) Q.obj).ι).1
    dsimp only [horizSkRelHomDiagCone, horizSkRelHomDiagLift]
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc]
    rw [SSet.Subcomplex.lift_ι]
    exact horizSkRelHomDiag_curry_pre X A WA pX Q s j.unop
  uniq s m hm := by
    let W := bisimplicialDiagMarking X A WA pX
    let Wn : ∀ n : ℕ, EdgeMarking (horizSk X n : SSet.{u}) := fun n ↦
      pullbackEdgeMarking W (horizSk X n).ι
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    dsimp only [horizSkRelHomDiagLift]
    rw [SSet.Subcomplex.lift_ι]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    let n := Δ.unop.len + 1
    have hmn := hm (op n)
    dsimp only [horizSkRelHomDiagCone] at hmn
    have hpre : (m ≫ (relativeInternalHom W Q.obj).ι) ≫
        internalHomPrecomp (horizSk X n).ι Q.obj =
        s.π.app (op n) ≫ (relativeInternalHom (Wn n) Q.obj).ι := by
      rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι (WX := Wn n) (WY := W)
        (horizSk X n).ι (fun _ h ↦ h) Q, ← Category.assoc, hmn]
    have huncurry : ((horizSk X n).ι ▷ s.pt) ≫
        MonoidalClosed.uncurry (m ≫ (relativeInternalHom W Q.obj).ι) =
        MonoidalClosed.uncurry (s.π.app (op n) ≫ (relativeInternalHom (Wn n) Q.obj).ι) := by
      rw [← MonoidalClosed.uncurry_pre_app]
      exact congrArg MonoidalClosed.uncurry hpre
    exact ConcreteCategory.congr_hom (NatTrans.congr_app huncurry Δ)
      ((⟨p.1, mem_horizSk_len_succ X Δ p.1⟩, p.2) : ((horizSk X n : SSet.{u}) ⊗ s.pt).obj Δ)

/-- Strict isomorphism in `SSet.QCat.{u}` identifying `Fun_W(bisimplicialDiagonal X, Q)` with
`qcatTowerLimit (horizSkRelHomTower X A WA pX Q) ...`. -/
def horizSkRelHomLimitIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (pX : X ⟶ constBisimplicial A) (Q : SSet.QCat.{u}) :
    relativeInternalHomQCat (bisimplicialDiagonalMarking X A WA pX) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ≅
    qcatTowerLimit (horizSkRelHomTower X A WA pX Q)
      (horizSkRelHomTower_isofibration X A WA pX Q) := by
  let eDiagSSet : (relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj : SSet.{u}) ≅
      (qcatTowerLimit (horizSkRelHomTower X A WA pX Q)
        (horizSkRelHomTower_isofibration X A WA pX Q)).obj :=
    IsLimit.conePointUniqueUpToIso (horizSkRelHomDiagConeIsLimit X A WA pX Q)
      (limit.isLimit (horizSkRelHomTower X A WA pX Q ⋙ ObjectProperty.ι SSet.Quasicategory))
  let eDiagQCat :
      relativeInternalHomQCat (bisimplicialDiagMarking X A WA pX) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ≅
      qcatTowerLimit (horizSkRelHomTower X A WA pX Q)
        (horizSkRelHomTower_isofibration X A WA pX Q) :=
    { hom := ObjectProperty.homMk eDiagSSet.hom
      inv := ObjectProperty.homMk eDiagSSet.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact eDiagSSet.hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact eDiagSSet.inv_hom_id }
  let eIso :
      relativeInternalHomQCat (bisimplicialDiagonalMarking X A WA pX) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ≅
      relativeInternalHomQCat (bisimplicialDiagMarking X A WA pX) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) :=
    { hom := relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking X A WA pX)
        (bisimplicialDiagIso X).hom (fun _ h ↦ h) Q
      inv := relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagMarking X A WA pX)
        (bisimplicialDiagIso X).inv (fun _ h ↦ h) Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom (bisimplicialDiagonalMarking X A WA pX) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
        rw [Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι
            (WX := bisimplicialDiagonalMarking X A WA pX)
            (WY := bisimplicialDiagMarking X A WA pX),
          ← Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι
            (WX := bisimplicialDiagMarking X A WA pX)
            (WY := bisimplicialDiagonalMarking X A WA pX),
          Category.assoc, internalHomPrecomp_comp, (bisimplicialDiagIso X).inv_hom_id]
        simp [internalHomPrecomp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
        rw [Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι
            (WX := bisimplicialDiagMarking X A WA pX)
            (WY := bisimplicialDiagonalMarking X A WA pX),
          ← Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι
            (WX := bisimplicialDiagonalMarking X A WA pX)
            (WY := bisimplicialDiagMarking X A WA pX),
          Category.assoc, internalHomPrecomp_comp, (bisimplicialDiagIso X).hom_inv_id]
        simp [internalHomPrecomp] }
  exact eIso ≪≫ eDiagQCat

lemma horizSkRelHomLimitIso_natural
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX) (Q : SSet.QCat.{u})
    (hφm : ∀ e : (bisimplicialDiagonal X) _⦋1⦌,
      (bisimplicialDiagonalMarking X A WA pX).marked e →
        (bisimplicialDiagonalMarking Y A WA pY).marked
          ((bisimplicialDiagonalMap φ).app (op ⦋1⦌) e)) :
    relativeInternalHomPrecompQCatOfMarking (bisimplicialDiagonalMap φ) hφm Q ≫
      (horizSkRelHomLimitIso X A WA pX Q).hom =
    (horizSkRelHomLimitIso Y A WA pY Q).hom ≫
      qcatTowerLimitMap (horizSkRelHomTowerMap WA pX pY φ hpφ Q)
        (horizSkRelHomTower_isofibration Y A WA pY Q)
        (horizSkRelHomTower_isofibration X A WA pX Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply limit.hom_ext
  intro j
  let WX_j := pullbackEdgeMarking (bisimplicialDiagMarking X A WA pX) (horizSk X j.unop).ι
  let WY_j := pullbackEdgeMarking (bisimplicialDiagMarking Y A WA pY) (horizSk Y j.unop).ι
  apply (cancel_mono (relativeInternalHom WX_j Q.obj).ι).1
  have hXπ : (IsLimit.conePointUniqueUpToIso (horizSkRelHomDiagConeIsLimit X A WA pX Q)
        (limit.isLimit _)).hom ≫ limit.π _ j =
      (horizSkRelHomDiagCone X A WA pX Q).π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp (horizSkRelHomDiagConeIsLimit X A WA pX Q)
      (limit.isLimit _) j
  have hYπ : (IsLimit.conePointUniqueUpToIso (horizSkRelHomDiagConeIsLimit Y A WA pY Q)
        (limit.isLimit _)).hom ≫ limit.π _ j =
      (horizSkRelHomDiagCone Y A WA pY Q).π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp (horizSkRelHomDiagConeIsLimit Y A WA pY Q)
      (limit.isLimit _) j
  have hLHS :
      ((relativeInternalHomPrecompQCatOfMarking (bisimplicialDiagonalMap φ) hφm Q ≫
        (horizSkRelHomLimitIso X A WA pX Q).hom).hom ≫ limit.π _ j) ≫
          (relativeInternalHom WX_j Q.obj).ι =
      (relativeInternalHom (bisimplicialDiagonalMarking Y A WA pY) Q.obj).ι ≫
        internalHomPrecomp (((horizSk X j.unop).ι ≫ (bisimplicialDiagIso X).hom) ≫
          bisimplicialDiagonalMap φ) Q.obj := by
    dsimp only [horizSkRelHomLimitIso, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk, relativeInternalHomPrecompQCatOfMarking, qcatTowerLimit]
    simp only [Category.assoc]
    rw [← Category.assoc _ (limit.π _ j), hXπ]
    dsimp only [horizSkRelHomDiagCone]
    rw [relativeInternalHomPrecompOfMarking_comp_ι (WX := WX_j)
        (WY := bisimplicialDiagMarking X A WA pX),
      ← Category.assoc _ (relativeInternalHom (bisimplicialDiagMarking X A WA pX) Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι
        (WX := bisimplicialDiagMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking X A WA pX),
      Category.assoc,
      ← Category.assoc _ (relativeInternalHom (bisimplicialDiagonalMarking X A WA pX) Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking Y A WA pY),
      Category.assoc, internalHomPrecomp_comp, internalHomPrecomp_comp, Category.assoc]
  have hRHS :
      (((horizSkRelHomLimitIso Y A WA pY Q).hom ≫
        qcatTowerLimitMap (horizSkRelHomTowerMap WA pX pY φ hpφ Q)
          (horizSkRelHomTower_isofibration Y A WA pY Q)
          (horizSkRelHomTower_isofibration X A WA pX Q)).hom ≫ limit.π _ j) ≫
          (relativeInternalHom WX_j Q.obj).ι =
      (relativeInternalHom (bisimplicialDiagonalMarking Y A WA pY) Q.obj).ι ≫
        internalHomPrecomp ((horizSkMap φ j.unop ≫ (horizSk Y j.unop).ι) ≫
          (bisimplicialDiagIso Y).hom) Q.obj := by
    dsimp only [horizSkRelHomLimitIso, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk, relativeInternalHomPrecompQCatOfMarking, qcatTowerLimit,
      qcatTowerLimitMap]
    simp only [Category.assoc]
    rw [← Category.assoc (limMap _), limMap_π, Category.assoc,
      ← Category.assoc _ (limit.π _ j), hYπ]
    dsimp only [horizSkRelHomDiagCone, horizSkRelHomTowerMap, Functor.whiskerRight_app,
      ObjectProperty.ι_map, relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι (WX := WX_j) (WY := WY_j),
      ← Category.assoc _ (relativeInternalHom WY_j Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι (WX := WY_j)
        (WY := bisimplicialDiagMarking Y A WA pY),
      Category.assoc,
      ← Category.assoc _ (relativeInternalHom (bisimplicialDiagMarking Y A WA pY) Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι
        (WX := bisimplicialDiagMarking Y A WA pY)
        (WY := bisimplicialDiagonalMarking Y A WA pY),
      Category.assoc, internalHomPrecomp_comp, internalHomPrecomp_comp, Category.assoc]
  rw [hLHS, hRHS]
  have hsq : ((horizSk X j.unop).ι ≫ (bisimplicialDiagIso X).hom) ≫ bisimplicialDiagonalMap φ =
      (horizSkMap φ j.unop ≫ (horizSk Y j.unop).ι) ≫ (bisimplicialDiagIso Y).hom := by
    rw [horizSkMap_comp_ι, Category.assoc, Category.assoc, bisimplicialDiagIso_natural]
  rw [hsq]

/-- Bisimplicial diagonal `W`-localization theorem conditional ONLY on
`QCatIsofibrationTowerEquivHypothesis.{u}`: any morphism `φ : X ⟶ Y` of bisimplicial sets over
`(A, WA)` that induces levelwise `W`-localization equivalences `X_n ⟶ Y_n` induces a
`W`-localization equivalence `bisimplicialDiagonalMap φ : diag(X) ⟶ diag(Y)`. -/
theorem bisimplicialDiagonalMap_isWLocalizationEquivalence_of_qcatTowerEquiv
    (hTowerEquiv : QCatIsofibrationTowerEquivHypothesis.{u})
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX) (Q : SSet.QCat.{u})
    (hlevel : ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
          (φ.app (op ⦋n⦌))
          (fun e he ↦ by
            change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [← NatTrans.comp_app, hpφ]; exact he) Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking Y A WA pY)
        (bisimplicialDiagonalMap φ)
        (fun e he ↦ by
          change WA.marked
            ((bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalMap pY =
              bisimplicialDiagonalMap pX := by
            rw [← hpφ]; ext Δ x; rfl
          rw [hmap]; exact he) Q) := by
  let hφm : ∀ e : (bisimplicialDiagonal X) _⦋1⦌,
      (bisimplicialDiagonalMarking X A WA pX).marked e →
        (bisimplicialDiagonalMarking Y A WA pY).marked
          ((bisimplicialDiagonalMap φ).app (op ⦋1⦌) e) := fun e he ↦ by
    change WA.marked
      ((bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
    dsimp only [bisimplicialDiagonalProj]
    rw [← Category.assoc]
    have hmap : bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalMap pY =
        bisimplicialDiagonalMap pX := by
      rw [← hpφ]; ext Δ x; rfl
    rw [hmap]; exact he
  refine bisimplicialDiagonalMap_isWLocalizationEquivalence_of_towerLimit WA pX pY φ hpφ Q
    (fun n ↦ (horizSk X n : SSet.{u}))
    (fun n ↦ (horizSk Y n : SSet.{u}))
    (fun n ↦ (horizSk X n).ι ≫ (bisimplicialDiagIso X).hom)
    (fun n ↦ (horizSk Y n).ι ≫ (bisimplicialDiagIso Y).hom)
    (fun n ↦ SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n)))
    (fun n ↦ SSet.Subcomplex.homOfLE ((horizSk Y).monotone (Nat.le_succ n)))
    (fun n ↦ by rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι])
    (fun n ↦ by rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι])
    (fun n ↦ horizSkMap φ n)
    (fun n ↦ by
      rw [← Category.assoc, horizSkMap_comp_ι, Category.assoc, Category.assoc,
        bisimplicialDiagIso_natural])
    (fun n ↦ isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq'
      rfl rfl _ _ _ Q (horizSkMap_isWLocalizationEquivalence WA pX pY φ hpφ Q hlevel n))
    (fun _ _ _ ↦ ?_)
  have hLimEq : IsBicategoricalEquivalence
      (qcatTowerLimitMap (horizSkRelHomTowerMap WA pX pY φ hpφ Q)
        (horizSkRelHomTower_isofibration Y A WA pY Q)
        (horizSkRelHomTower_isofibration X A WA pX Q)) :=
    hTowerEquiv _ _ _ _ _ (horizSkMap_isWLocalizationEquivalence WA pX pY φ hpφ Q hlevel)
  have hfac :
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking Y A WA pY)
        (bisimplicialDiagonalMap φ) hφm Q =
      (horizSkRelHomLimitIso Y A WA pY Q).hom ≫
      qcatTowerLimitMap (horizSkRelHomTowerMap WA pX pY φ hpφ Q)
        (horizSkRelHomTower_isofibration Y A WA pY Q)
        (horizSkRelHomTower_isofibration X A WA pX Q) ≫
      (horizSkRelHomLimitIso X A WA pX Q).inv := by
    rw [← Category.assoc, ← horizSkRelHomLimitIso_natural WA pX pY φ hpφ Q hφm,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  exact (isBicategoricalEquivalence_of_strictIso (horizSkRelHomLimitIso Y A WA pY Q)).comp
    (hLimEq.comp (isBicategoricalEquivalence_of_strictIso (horizSkRelHomLimitIso X A WA pX Q).symm))

/-! ### Wiring to the metrizable DG path under-slice comparison -/

section DGPathWiring

open MetrizableBoundedComplexes

private def dgPathStructuredArrowMap {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂)
    (K : ComplexCategory) :
    StructuredArrow K (dgPathSimp.obj Δ₁) ⥤ StructuredArrow K (dgPathSimp.obj Δ₂) where
  obj X := StructuredArrow.mk (X.hom ≫ (dgPathSimp.map θ).app X.right)
  map {X Y} u := StructuredArrow.homMk u.right (by
    dsimp only [StructuredArrow.mk]
    rw [Category.assoc, ← (dgPathSimp.map θ).naturality u.right, ← Category.assoc,
      StructuredArrow.w u])
  map_id X := by apply StructuredArrow.hom_ext; rfl
  map_comp u v := by apply StructuredArrow.hom_ext; rfl

/-- The bisimplicial set `Δ ↦ nerve (StructuredArrow K (dgPathSimp.obj Δ))`. -/
def dgPathUnderSliceBisimp (K : ComplexCategory) : SimplexCategoryᵒᵖ ⥤ SSet.{1} where
  obj Δ := CategoryTheory.nerve (StructuredArrow K (dgPathSimp.obj Δ))
  map {Δ₁ Δ₂} θ := CategoryTheory.nerveMap (dgPathStructuredArrowMap θ K)
  map_id Δ := by
    have h : dgPathStructuredArrowMap (𝟙 Δ) K = 𝟭 _ := by
      apply CategoryTheory.Functor.ext
      · intro X Y f; apply StructuredArrow.hom_ext; simp [dgPathStructuredArrowMap]
      · intro X
        rcases X with ⟨⟨⟩, r, h⟩
        dsimp [dgPathStructuredArrowMap, StructuredArrow.mk]
        simp
    rw [h]; ext Δ' σ; rfl
  map_comp {Δ₁ Δ₂ Δ₃} θ₁ θ₂ := by
    have h : dgPathStructuredArrowMap (θ₁ ≫ θ₂) K =
        dgPathStructuredArrowMap θ₁ K ⋙ dgPathStructuredArrowMap θ₂ K := by
      apply CategoryTheory.Functor.ext
      · intro X Y f; apply StructuredArrow.hom_ext; simp [dgPathStructuredArrowMap]
      · intro X
        dsimp only [dgPathStructuredArrowMap, Functor.comp_obj, StructuredArrow.mk]
        congr 1
        rw [dgPathSimp.map_comp, NatTrans.comp_app, Category.assoc]
    rw [h]; ext Δ' σ; rfl

/-- Projection `dgPathUnderSliceBisimp K ⟶ constBisimplicial (nerve ComplexCategory)`. -/
def dgPathUnderSliceBisimpProj (K : ComplexCategory) :
    dgPathUnderSliceBisimp K ⟶ constBisimplicial (CategoryTheory.nerve ComplexCategory) where
  app Δ := CategoryTheory.nerveMap (StructuredArrow.proj K (dgPathSimp.obj Δ))
  naturality {Δ₁ Δ₂} θ := by
    ext Δ' σ; rfl

/-- Inclusion `constBisimplicial (nerve (Under K)) ⟶ dgPathUnderSliceBisimp K` given levelwise by
`nerveMap (dgPathStructuredArrowIncl Δ K)`. -/
def dgPathUnderSliceBisimpIncl (K : ComplexCategory) :
    constBisimplicial (CategoryTheory.nerve (Under K)) ⟶ dgPathUnderSliceBisimp K where
  app Δ := CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ K)
  naturality {Δ₁ Δ₂} θ := by
    have h : dgPathStructuredArrowIncl Δ₂ K =
        dgPathStructuredArrowIncl Δ₁ K ⋙ dgPathStructuredArrowMap θ K := by
      apply CategoryTheory.Functor.ext
      · intro X Y f; apply StructuredArrow.hom_ext
        simp [dgPathStructuredArrowIncl, dgPathStructuredArrowMap]
      · intro X
        dsimp [dgPathStructuredArrowIncl, dgPathStructuredArrowMap, StructuredArrow.mk]
        congr 1
        rw [Category.assoc, dgPathSimpAug_natural_simplex]
    change 𝟙 (CategoryTheory.nerve (Under K)) ≫
        CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ₂ K) =
      CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ₁ K) ≫
        CategoryTheory.nerveMap (dgPathStructuredArrowMap θ K)
    rw [Category.id_comp, h]
    ext Δ' σ; rfl

lemma dgPathUnderSliceBisimpIncl_comp_proj (K : ComplexCategory) :
    dgPathUnderSliceBisimpIncl K ≫ dgPathUnderSliceBisimpProj K =
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map
        (CategoryTheory.nerveMap (Under.forget K)) := by
  apply NatTrans.ext; funext Δ; ext Δ' σ; rfl

private lemma structuredArrow_eq_mk {C D : Type*} [Category C] [Category D]
    {X : D} {T : C ⥤ D} (A : StructuredArrow X T) {f : X ⟶ T.obj A.right}
    (hf : f = A.hom) : StructuredArrow.mk f = A := by
  subst hf
  cases A with
  | mk left right hom =>
    cases left
    rfl

private lemma structuredArrow_eqToHom_right {C D : Type*} [Category C] [Category D]
    {X : D} {T : C ⥤ D} {A B : StructuredArrow X T} (h : A = B) :
    (eqToHom h).right = eqToHom (congrArg StructuredArrow.right h) := by
  subst h; rfl

/-- Canonical isomorphism `bisimplicialDiagonal (dgPathUnderSliceBisimp K) ≅ dgPathSimpDiagonal K`. -/
def dgPathSimpDiagonalIsoBisimp (K : ComplexCategory) :
    bisimplicialDiagonal (dgPathUnderSliceBisimp K) ≅ dgPathSimpDiagonal K where
  hom :=
    { app := fun Δ ↦ TypeCat.ofHom fun σ ↦
        { nerveSimplex :=
            (CategoryTheory.nerveMap (StructuredArrow.proj K (dgPathSimp.obj Δ))).app Δ σ
          pathArrow := (σ.obj ⟨0, Nat.zero_lt_succ _⟩).hom }
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        refine DGPathDiagonalSimplex.ext ?_ ?_
        · rfl
        · change ((σ.obj (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)).hom ≫
              (dgPathSimp.map θ).app (σ.obj (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)).right) ≫
              eqToHom rfl =
            (σ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
              (dgPathSimp.map θ).app (σ.obj ⟨0, Nat.zero_lt_succ _⟩).right ≫
              (dgPathSimp.obj Δ₂).map
                ((σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))).right)
          simp only [eqToHom_refl, Category.comp_id]
          rw [← (dgPathSimp.map θ).naturality, ← Category.assoc]
          congr 1
          exact (StructuredArrow.w
            (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))).symm }
  inv :=
    { app := fun Δ ↦ TypeCat.ofHom fun x ↦
        { obj := fun i ↦
            StructuredArrow.mk
              (x.pathArrow ≫
                (dgPathSimp.obj Δ).map (x.nerveSimplex.map (homOfLE (Fin.zero_le i))))
          map := fun {i j} hij ↦
            StructuredArrow.homMk (x.nerveSimplex.map hij) (by
              dsimp only [StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self]
              rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
                ← x.nerveSimplex.map_comp]; rfl)
          map_id := fun i ↦ by
            apply StructuredArrow.hom_ext; exact x.nerveSimplex.map_id i
          map_comp := fun {i j k} hij hjk ↦ by
            apply StructuredArrow.hom_ext; exact x.nerveSimplex.map_comp hij hjk }
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
        · change StructuredArrow.mk
              ((x.pathArrow ≫
                (dgPathSimp.map θ).app (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) ≫
                (dgPathSimp.obj Δ₂).map
                  (x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))) ≫
                (dgPathSimp.obj Δ₂).map
                  (x.nerveSimplex.map (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i))))) =
            StructuredArrow.mk
              ((x.pathArrow ≫
                (dgPathSimp.obj Δ₁).map
                  (x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom i))))) ≫
                (dgPathSimp.map θ).app (x.nerveSimplex.obj (θ.unop.toOrderHom i)))
          congr 1
          simp only [Category.assoc]
          rw [← CategoryTheory.Functor.map_comp (dgPathSimp.obj Δ₂),
            ← x.nerveSimplex.map_comp,
            ← (dgPathSimp.map θ).naturality]
          rfl
        · apply StructuredArrow.hom_ext
          simp only [StructuredArrow.comp_right, structuredArrow_eqToHom_right,
            eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · exact structuredArrow_eq_mk (σ.obj i)
        (StructuredArrow.w (σ.map (homOfLE (Fin.zero_le i))))
    · apply StructuredArrow.hom_ext
      simp only [StructuredArrow.comp_right, structuredArrow_eqToHom_right,
        eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · apply CategoryTheory.Functor.ext
      · intro i j hij; rfl
      · intro i; rfl
    · simp only [eqToHom_refl, Category.comp_id]
      change x.pathArrow ≫ (dgPathSimp.obj Δ).map (x.nerveSimplex.map (𝟙 _)) = x.pathArrow
      rw [x.nerveSimplex.map_id, (dgPathSimp.obj Δ).map_id, Category.comp_id]

/-- Conditional on `QCatIsofibrationTowerEquivHypothesis.{1}`, the canonical inclusion
`dgPathSimpDiagonalIncl K : nerve (Under K) ⟶ dgPathSimpDiagonal K` induces a bicategorical
equivalence on `W_K`-inverting functors into any quasicategory `Q : SSet.QCat.{1}`. -/
theorem dgPathSimpDiagonalIncl_isWLocalizationEquivalence_of_qcatTowerEquiv
    (hTowerEquiv : QCatIsofibrationTowerEquivHypothesis.{1})
    (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := underCategoryEdgeMarking K)
        (WY := dgPathSimpDiagonalMarking K)
        (dgPathSimpDiagonalIncl K)
        (dgPathSimpDiagonalIncl_preservesMarking K) Q) := by
  let pConst : constBisimplicial (CategoryTheory.nerve (Under K)) ⟶
      constBisimplicial (CategoryTheory.nerve ComplexCategory) :=
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map
      (CategoryTheory.nerveMap (Under.forget K))
  have hdiag := bisimplicialDiagonalMap_isWLocalizationEquivalence_of_qcatTowerEquiv
    hTowerEquiv chainHomotopyEquivalenceEdgeMarking
    pConst (dgPathUnderSliceBisimpProj K) (dgPathUnderSliceBisimpIncl K)
    (dgPathUnderSliceBisimpIncl_comp_proj K) Q
    (fun n ↦ dgPathStructuredArrowIncl_isWLocalizationEquivalence (op ⦋n⦌) K Q)
  let eX : bisimplicialDiagonal (constBisimplicial (CategoryTheory.nerve (Under K))) ≅
      CategoryTheory.nerve (Under K) :=
    bisimplicialDiagonalConstIso (CategoryTheory.nerve (Under K))
  let eY : bisimplicialDiagonal (dgPathUnderSliceBisimp K) ≅ dgPathSimpDiagonal K :=
    dgPathSimpDiagonalIsoBisimp K
  have hfac : dgPathSimpDiagonalIncl K =
      eX.inv ≫ bisimplicialDiagonalMap (dgPathUnderSliceBisimpIncl K) ≫ eY.hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro σ
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · rfl
    · rfl
  exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso_conj eX eY
    (bisimplicialDiagonalMap (dgPathUnderSliceBisimpIncl K))
    (dgPathSimpDiagonalIncl K) hfac
    (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) _ _ Q hdiag

/-- Master wiring theorem: conditional on `QCatIsofibrationTowerEquivHypothesis.{1}`, given
the ordinary under-slice comparison `ι` and fiberwise comparison `Φ`, the metrizable DG path
under-slice comparison `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence. -/
theorem dgPathUnderSliceComparison_isWLocalizationEquivalence_of_qcatTowerEquiv
    (hTowerEquiv : QCatIsofibrationTowerEquivHypothesis.{1})
    (K : ComplexCategory) (Q : SSet.QCat.{1})
    (ι : dgOrdinaryUnderSlice K ⟶ CategoryTheory.nerve (Under K))
    (hιm : ∀ e : (dgOrdinaryUnderSlice K) _⦋1⦌,
      (dgOrdinaryUnderSliceMarking K).marked e →
        (underCategoryEdgeMarking K).marked (ι.app (op ⦋1⦌) e))
    (Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K)
    (hΦm : ∀ e : (dgPathSimpDiagonal K) _⦋1⦌,
      (dgPathSimpDiagonalMarking K).marked e →
        (dgPathUnderSlicePullbackMarking K).marked (Φ.app (op ⦋1⦌) e))
    (hfac : dgPathUnderSliceComparison K = ι ≫ dgPathSimpDiagonalIncl K ≫ Φ)
    (hι_eq : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking ι hιm Q))
    (hΦ_eq : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking Φ hΦm Q)) :
    IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q) :=
  dgPathUnderSliceComparison_isWLocalizationEquivalence_of_diagonalBridge K Q
    ι hιm Φ hΦm hfac hι_eq
    (dgPathSimpDiagonalIncl_isWLocalizationEquivalence_of_qcatTowerEquiv hTowerEquiv K Q)
    hΦ_eq

end DGPathWiring

end ColimitToTowerBridgeAndDGPathWiring

/-! ## Section 3: Unconditional tower equivalence and under-slice bridge -/

section UnconditionalTowerEquivAndUnderSliceBridge

/-! ### Step 1: Inner fibration + `∂Δ[0]`-lift + bicategorical equivalence ⇒ trivial fibration -/

private lemma exists_factor_thru_δ' {Δ : SimplexCategory} {n : ℕ} (j : Fin (n + 2))
    (f : Δ ⟶ ⦋n + 1⦌) (hj : j ∉ Set.range f.toOrderHom) :
    ∃ g : Δ ⟶ ⦋n⦌, g ≫ SimplexCategory.δ j = f := by
  have hne : ∀ a : Fin (Δ.len + 1), f.toOrderHom a ≠ j := fun a h ↦ hj ⟨a, h⟩
  let gFun : Fin (Δ.len + 1) → Fin (n + 1) := fun a ↦
    if h : (f.toOrderHom a).val < j.val then ⟨(f.toOrderHom a).val, by omega⟩
    else ⟨(f.toOrderHom a).val - 1, by
      have hlt : (f.toOrderHom a).val < n + 2 := (f.toOrderHom a).isLt
      have hne' : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
      omega⟩
  have hgMono : Monotone gFun := by
    intro a b hab
    have hfab : (f.toOrderHom a).val ≤ (f.toOrderHom b).val := f.toOrderHom.monotone hab
    have hnea : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
    have hneb : (f.toOrderHom b).val ≠ j.val := fun heq ↦ hne b (Fin.ext heq)
    change (gFun a).val ≤ (gFun b).val
    dsimp only [gFun]
    split_ifs <;> simp only [] <;> omega
  refine ⟨SimplexCategory.Hom.mk ⟨gFun, hgMono⟩, ?_⟩
  ext a
  have hnea : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
  change (j.succAbove (gFun a)).val = (f.toOrderHom a).val
  dsimp only [gFun, Fin.succAbove]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h3; omega
  · simp only [Fin.val_succ]; omega

private lemma horn_hom_ext_ι' {X : SSet.{u}} {n : ℕ} {i : Fin (n + 2)}
    {f g : (Λ[n + 1, i] : SSet.{u}) ⟶ X}
    (h : ∀ (j : Fin (n + 2)) (hj : j ≠ i), SSet.horn.ι i j hj ≫ f = SSet.horn.ι i j hj ≫ g) :
    f = g := by
  apply SSet.horn.hom_ext
  intro j hj
  have h1 := congrArg SSet.yonedaEquiv (h j hj)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h1
  exact h1

private def hornDesc' {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (faces : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X))
    (hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 2)) (h₁ : j₁ ≠ i)
      (j₂ : Fin (n + 2)) (h₂ : j₂ ≠ i) (g₁ g₂ : Δ.unop ⟶ ⦋n⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂)) :
    (Λ[n + 1, i] : SSet.{u}) ⟶ X where
  app Δ := TypeCat.ofHom fun x ↦ by
    have hex : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j = SSet.stdSimplex.objEquiv x.1 := by
      have hmem : x.1 ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌) :=
        x.2
      obtain ⟨j, hj_ne, hj_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 hmem
      obtain ⟨g, hg⟩ := exists_factor_thru_δ' j (SSet.stdSimplex.objEquiv x.1) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    exact (faces hex.choose hex.choose_spec.choose).app Δ
      (SSet.stdSimplex.objEquiv.symm hex.choose_spec.choose_spec.choose)
  naturality {Δ₁ Δ₂} α := by
    apply ConcreteCategory.hom_ext; intro x
    dsimp only [TypeCat.ofHom]
    have hex1 : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ₁.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j = SSet.stdSimplex.objEquiv x.1 := by
      obtain ⟨j, hj_ne, hj_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
      obtain ⟨g, hg⟩ := exists_factor_thru_δ' j (SSet.stdSimplex.objEquiv x.1) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    let j₁ := hex1.choose
    have hj₁ : j₁ ≠ i := hex1.choose_spec.choose
    let g₁ := hex1.choose_spec.choose_spec.choose
    have hg₁ : g₁ ≫ SimplexCategory.δ j₁ = SSet.stdSimplex.objEquiv x.1 :=
      hex1.choose_spec.choose_spec.choose_spec
    have hex2 : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ₂.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j =
          SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1) := by
      obtain ⟨j, hj_ne, hj_range⟩ :=
        (SSet.mem_horn_iff_notMem_range (((Λ[n + 1, i] : SSet.{u}).map α x).1) i).1
          (((Λ[n + 1, i] : SSet.{u}).map α x).2)
      obtain ⟨g, hg⟩ := exists_factor_thru_δ' j
        (SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1)) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    let j₂ := hex2.choose
    have hj₂ : j₂ ≠ i := hex2.choose_spec.choose
    let g₂ := hex2.choose_spec.choose_spec.choose
    have hg₂ : g₂ ≫ SimplexCategory.δ j₂ =
        SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1) :=
      hex2.choose_spec.choose_spec.choose_spec
    have hcomp_eq : g₂ ≫ SimplexCategory.δ j₂ = (α.unop ≫ g₁) ≫ SimplexCategory.δ j₁ := by
      rw [Category.assoc, hg₁, hg₂]
      rfl
    have h1 := hcompat Δ₂ j₂ hj₂ j₁ hj₁ g₂ (α.unop ≫ g₁) hcomp_eq
    have h2 : (faces j₁ hj₁).app Δ₂ (SSet.stdSimplex.objEquiv.symm (α.unop ≫ g₁)) =
        X.map α ((faces j₁ hj₁).app Δ₁ (SSet.stdSimplex.objEquiv.symm g₁)) :=
      NatTrans.naturality_apply (faces j₁ hj₁) α (SSet.stdSimplex.objEquiv.symm g₁)
    exact h1.trans h2

private lemma horn_ι_comp_hornDesc' {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (faces : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X))
    (hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 2)) (h₁ : j₁ ≠ i)
      (j₂ : Fin (n + 2)) (h₂ : j₂ ≠ i) (g₁ g₂ : Δ.unop ⟶ ⦋n⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂))
    (j : Fin (n + 2)) (hj : j ≠ i) :
    SSet.horn.ι i j hj ≫ hornDesc' i faces hcompat = faces j hj := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
  change (hornDesc' i faces hcompat).app Δ ((SSet.horn.ι i j hj).app Δ y) = (faces j hj).app Δ y
  dsimp only [hornDesc', TypeCat.ofHom]
  have hval : SSet.stdSimplex.objEquiv ((SSet.horn.ι i j hj).app Δ y).1 =
      SSet.stdSimplex.objEquiv y ≫ SimplexCategory.δ j := by
    exact congrArg (fun φ ↦ SSet.stdSimplex.objEquiv (φ.app Δ y)) (SSet.horn.ι_ι i j hj)
  set x := (SSet.horn.ι i j hj).app Δ y
  have hex : ∃ (j' : Fin (n + 2)) (_ : j' ≠ i) (g' : Δ.unop ⟶ ⦋n⦌),
      g' ≫ SimplexCategory.δ j' = SSet.stdSimplex.objEquiv x.1 := by
    obtain ⟨j', hj'_ne, hj'_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
    obtain ⟨g', hg'⟩ := exists_factor_thru_δ' j' (SSet.stdSimplex.objEquiv x.1) hj'_range
    exact ⟨j', hj'_ne, g', hg'⟩
  have h1 := hcompat Δ hex.choose hex.choose_spec.choose j hj
    hex.choose_spec.choose_spec.choose (SSet.stdSimplex.objEquiv y)
    (hex.choose_spec.choose_spec.choose_spec.trans hval)
  change (faces hex.choose hex.choose_spec.choose).app Δ
      (SSet.stdSimplex.objEquiv.symm hex.choose_spec.choose_spec.choose) =
    (faces j hj).app Δ y
  simpa only [Equiv.symm_apply_apply] using h1

private lemma fin_succAbove_val' {k : ℕ} (j : Fin (k + 1)) (x : Fin k) :
    (j.succAbove x).val = if x.val < j.val then x.val else x.val + 1 := by
  by_cases h : x.val < j.val
  · simp [h, Fin.succAbove_of_castSucc_lt j x h]
  · simp [h, Fin.succAbove_of_le_castSucc j x (Nat.le_of_not_lt h)]

private lemma fin_predAbove_val' {k : ℕ} (i : Fin (k + 1)) (y : Fin (k + 2)) :
    (i.predAbove y).val = if y.val ≤ i.val then y.val else y.val - 1 := by
  dsimp only [Fin.predAbove]
  split_ifs with h1 h2
  · exfalso; change i.val < y.val at h1; omega
  · rfl
  · rfl
  · exfalso; change ¬ i.val < y.val at h1; omega

private def prismShuffle' (m : ℕ) (i : Fin (m + 1)) :
    (Δ[m + 1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let f1 : ⦋m + 1⦌ ⟶ ⦋m⦌ := SimplexCategory.σ i
  let f2 : ⦋m + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun a ↦ if a.val ≤ i.val then 0 else 1, by
        intro a b hab
        change (if a.val ≤ i.val then (0 : Fin 2) else 1) ≤
          (if b.val ≤ i.val then (0 : Fin 2) else 1)
        split_ifs <;> simp_all; omega⟩
  CartesianMonoidalCategory.lift (SSet.stdSimplex.map f1) (SSet.stdSimplex.map f2)

private def prismSlice' (m r : ℕ) :
    (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let f2 : ⦋m⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun a ↦ if a.val < r then 0 else 1, by
        intro a b hab
        change (if a.val < r then (0 : Fin 2) else 1) ≤
          (if b.val < r then (0 : Fin 2) else 1)
        split_ifs <;> simp_all; omega⟩
  CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map f2)

private lemma prismSlice'_zero_eq (m : ℕ) :
    prismSlice'.{u} m 0 =
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1)) := by
  dsimp only [prismSlice']; congr 2

private lemma prismSlice'_succ_eq (m : ℕ) :
    prismSlice'.{u} m (m + 1) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0)) := by
  dsimp only [prismSlice']; congr 2; ext a
  change (if a.val < m + 1 then (0 : Fin 2) else 1).val = (0 : Fin 2).val
  have hlt : a.val < m + 1 := a.isLt
  simp [hlt]

private lemma δ_castSucc_comp_prismShuffle' (m : ℕ) (i : Fin (m + 1)) :
    SSet.stdSimplex.δ i.castSucc ≫ prismShuffle'.{u} m i = prismSlice'.{u} m i.val := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [prismShuffle', prismSlice', Category.assoc, CartesianMonoidalCategory.lift_fst]
    change SSet.stdSimplex.map (SimplexCategory.δ i.castSucc) ≫ SSet.stdSimplex.map (SimplexCategory.σ i) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_self,
      CategoryTheory.Functor.map_id]
  · simp only [prismShuffle', prismSlice', Category.assoc, CartesianMonoidalCategory.lift_snd]
    change SSet.stdSimplex.map (SimplexCategory.δ i.castSucc) ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    rw [← CategoryTheory.Functor.map_comp]; congr 1; ext a
    change (if (i.castSucc.succAbove a).val ≤ i.val then (0 : Fin 2) else 1).val =
      (if a.val < i.val then (0 : Fin 2) else 1).val
    rw [fin_succAbove_val', Fin.val_castSucc]; split_ifs <;> omega

private lemma δ_succ_comp_prismShuffle' (m : ℕ) (i : Fin (m + 1)) :
    SSet.stdSimplex.δ i.succ ≫ prismShuffle'.{u} m i = prismSlice'.{u} m (i.val + 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [prismShuffle', prismSlice', Category.assoc, CartesianMonoidalCategory.lift_fst]
    change SSet.stdSimplex.map (SimplexCategory.δ i.succ) ≫ SSet.stdSimplex.map (SimplexCategory.σ i) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_succ,
      CategoryTheory.Functor.map_id]
  · simp only [prismShuffle', prismSlice', Category.assoc, CartesianMonoidalCategory.lift_snd]
    change SSet.stdSimplex.map (SimplexCategory.δ i.succ) ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    rw [← CategoryTheory.Functor.map_comp]; congr 1; ext a
    change (if (i.succ.succAbove a).val ≤ i.val then (0 : Fin 2) else 1).val =
      (if a.val < i.val + 1 then (0 : Fin 2) else 1).val
    rw [fin_succAbove_val', Fin.val_succ]; split_ifs <;> omega

private lemma δ_comp_σ_mem_boundary' {m : ℕ} (i : Fin (m + 1)) (j : Fin (m + 2))
    (hj1 : j ≠ i.castSucc) (hj2 : j ≠ i.succ) (Δ : SimplexCategoryᵒᵖ) (g : Δ.unop ⟶ ⦋m⦌) :
    SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ j ≫ SimplexCategory.σ i) ∈
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj Δ := by
  rw [SSet.mem_boundary_iff_notMem_range]
  by_cases hlt : j.val < i.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    have hv : (i.predAbove (j.succAbove (g.toOrderHom a))).val = j.val :=
      congrArg Fin.val ha
    rw [fin_predAbove_val', fin_succAbove_val'] at hv; split_ifs at hv <;> omega
  · have hgt : i.val + 1 < j.val := by
      have h1 : j.val ≠ i.val := fun h ↦ hj1 (Fin.ext h)
      have h2 : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
      omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    have hv : (i.predAbove (j.succAbove (g.toOrderHom a))).val = j.val - 1 :=
      congrArg Fin.val ha
    rw [fin_predAbove_val', fin_succAbove_val'] at hv; split_ifs at hv <;> omega

private lemma innerPrismStep_lift'
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    {n : ℕ} (i : Fin (n + 2)) (hi0 : 0 < i.val)
    (fX : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ E)
    (K' : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hKbd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj Δ)
      (hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
      (t : (Δ[1] : SSet.{u}).obj Δ),
      K'.app Δ (x, t) = (fX ≫ p).app Δ ⟨x, hx⟩)
    (f_next : (Δ[n + 1] : SSet.{u}) ⟶ E)
    (hf_bd : (SSet.boundary.{u} (n + 1)).ι ≫ f_next = fX)
    (hf_p : f_next ≫ p = prismSlice'.{u} (n + 1) (i.val + 1) ≫ K') :
    ∃ f_curr : (Δ[n + 1] : SSet.{u}) ⟶ E,
      (SSet.boundary.{u} (n + 1)).ι ≫ f_curr = fX ∧
      f_curr ≫ p = prismSlice'.{u} (n + 1) i.val ≫ K' := by
  let bdFactor : ∀ (j : Fin (n + 3)), j ≠ i.castSucc → j ≠ i.succ →
      ((Δ[n + 1] : SSet.{u}) ⟶ (SSet.boundary.{u} (n + 1) : SSet.{u})) := fun j hj1 hj2 ↦
    SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.δ j ≫ SimplexCategory.σ i)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact δ_comp_σ_mem_boundary' i j hj1 hj2 Δ (SSet.stdSimplex.objEquiv x))
  let faces : ∀ j : Fin (n + 3), j ≠ i.castSucc → ((Δ[n + 1] : SSet.{u}) ⟶ E) := fun j hj1 ↦
    if hj2 : j = i.succ then f_next else bdFactor j hj1 hj2 ≫ fX
  have hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 3)) (h₁ : j₁ ≠ i.castSucc)
      (j₂ : Fin (n + 3)) (h₂ : j₂ ≠ i.castSucc) (g₁ g₂ : Δ.unop ⟶ ⦋n + 1⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂) := by
    have hnext_eq : ∀ (Δ : SimplexCategoryᵒᵖ) (j' : Fin (n + 3))
        (hj'1 : j' ≠ i.castSucc) (hj'2 : j' ≠ i.succ)
        (g g' : Δ.unop ⟶ ⦋n + 1⦌),
        g ≫ SimplexCategory.δ i.succ = g' ≫ SimplexCategory.δ j' →
        f_next.app Δ (SSet.stdSimplex.objEquiv.symm g) =
          (bdFactor j' hj'1 hj'2 ≫ fX).app Δ (SSet.stdSimplex.objEquiv.symm g') := by
      intro Δ j' hj'1 hj'2 g g' hgg
      have hg_eq : g = g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i := by
        calc g = g ≫ (SimplexCategory.δ i.succ ≫ SimplexCategory.σ i) := by
              rw [SimplexCategory.δ_comp_σ_succ, Category.comp_id]
          _ = (g ≫ SimplexCategory.δ i.succ) ≫ SimplexCategory.σ i := by rw [Category.assoc]
          _ = (g' ≫ SimplexCategory.δ j') ≫ SimplexCategory.σ i := by rw [hgg]
          _ = g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i := by rw [Category.assoc]
      have hmem : SSet.stdSimplex.objEquiv.symm g ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ := by
        rw [hg_eq]; exact δ_comp_σ_mem_boundary' i j' hj'1 hj'2 Δ g'
      have hf := ConcreteCategory.congr_hom (NatTrans.congr_app hf_bd Δ)
        ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩
      change f_next.app Δ (SSet.stdSimplex.objEquiv.symm g) =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩ at hf
      rw [hf]
      change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩ =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i), _⟩
      congr 1; apply Subtype.ext; exact congrArg SSet.stdSimplex.objEquiv.symm hg_eq
    intro Δ j₁ h₁ j₂ h₂ g₁ g₂ hgg
    dsimp only [faces]
    by_cases hj₁2 : j₁ = i.succ <;> by_cases hj₂2 : j₂ = i.succ
    · subst hj₁2; subst hj₂2; simp only [↓reduceDIte]
      rw [(cancel_mono (SimplexCategory.δ i.succ)).1 hgg]
    · subst hj₁2; simp only [↓reduceDIte, hj₂2]; exact hnext_eq Δ j₂ h₂ hj₂2 g₁ g₂ hgg
    · subst hj₂2; simp only [↓reduceDIte, hj₁2]; exact (hnext_eq Δ j₁ h₁ hj₁2 g₂ g₁ hgg.symm).symm
    · simp only [hj₁2, hj₂2, ↓reduceDIte]
      have hσ : g₁ ≫ SimplexCategory.δ j₁ ≫ SimplexCategory.σ i =
          g₂ ≫ SimplexCategory.δ j₂ ≫ SimplexCategory.σ i := by
        rw [← Category.assoc, ← Category.assoc, hgg]
      change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g₁ ≫ SimplexCategory.δ j₁ ≫ SimplexCategory.σ i), _⟩ =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g₂ ≫ SimplexCategory.δ j₂ ≫ SimplexCategory.σ i), _⟩
      congr 1; apply Subtype.ext; exact congrArg SSet.stdSimplex.objEquiv.symm hσ
  let hornMap : (Λ[n + 2, i.castSucc] : SSet.{u}) ⟶ E := hornDesc' i.castSucc faces hcompat
  have hhorn_face : ∀ (j : Fin (n + 3)) (hj : j ≠ i.castSucc),
      SSet.horn.ι i.castSucc j hj ≫ hornMap = faces j hj :=
    horn_ι_comp_hornDesc' i.castSucc faces hcompat
  have hsq : CommSq hornMap (SSet.horn (n + 2) i.castSucc).ι p (prismShuffle'.{u} (n + 1) i ≫ K') := by
    constructor; apply horn_hom_ext_ι'; intro j hj
    rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι, hhorn_face j hj]
    dsimp only [faces]
    by_cases hj2 : j = i.succ
    · subst hj2; simp only [↓reduceDIte]
      rw [hf_p, ← δ_succ_comp_prismShuffle' (n + 1) i, Category.assoc]
    · simp only [hj2, ↓reduceDIte]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      have hmem := δ_comp_σ_mem_boundary' i j hj hj2 Δ (SSet.stdSimplex.objEquiv x)
      exact (hKbd Δ
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ i))
        hmem (((SSet.stdSimplex.δ j ≫ prismShuffle'.{u} (n + 1) i).app Δ x).2)).symm
  have hinner : HasLiftingProperty (SSet.horn (n + 2) i.castSucc).ι p :=
    (SSet.innerFibration_iff p).1 inferInstance _
      (SSet.horn_ι_mem_innerHornInclusions
        (by change (0 : Fin (n + 3)).val < i.castSucc.val; simpa using hi0)
        (by change i.castSucc.val < (Fin.last (n + 2)).val; simp [i.isLt]))
  let L : (Δ[n + 2] : SSet.{u}) ⟶ E := hsq.lift
  have hL_face : ∀ (j : Fin (n + 3)) (hj : j ≠ i.castSucc),
      SSet.stdSimplex.δ j ≫ L = faces j hj := by
    intro j hj
    rw [← SSet.horn.ι_ι i.castSucc j hj, Category.assoc, hsq.fac_left, hhorn_face j hj]
  refine ⟨SSet.stdSimplex.δ i.castSucc ≫ L, ?_, ?_⟩
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    obtain ⟨g, hg⟩ := exists_factor_thru_δ' r (SSet.stdSimplex.objEquiv x.1) hr
    have hgx : SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r) = x.1 := by
      rw [hg, Equiv.symm_apply_apply]
    change (SSet.stdSimplex.δ i.castSucc ≫ L).app Δ x.1 = fX.app Δ x
    rw [← hgx]
    by_cases hri : r = i
    · subst hri
      have hδ : g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.castSucc =
          g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.succ := by
        congr 1; exact (SimplexCategory.δ_comp_δ (le_refl r)).symm
      have h1 : (SSet.stdSimplex.δ r.castSucc ≫ L).app Δ
            (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r)) =
          (SSet.stdSimplex.δ r.succ ≫ L).app Δ
            (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r)) := by
        change L.app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.castSucc)) =
          L.app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.succ))
        rw [hδ]
      rw [h1, hL_face r.succ (by intro h; have := congrArg Fin.val h; simp at this)]
      dsimp only [faces]; simp only [↓reduceDIte]; rw [hgx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf_bd Δ) x
    · by_cases hrlt : r < i
      · let iPred : Fin (n + 2) := ⟨i.val - 1, by omega⟩
        have hiPred_succ : iPred.succ = i.castSucc := by apply Fin.ext; simp [iPred]; omega
        have hδ : SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc =
            SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc := by
          rw [← hiPred_succ]
          exact SimplexCategory.δ_comp_δ (i := r) (j := iPred)
            (by change r.val ≤ i.val - 1; have : r.val < i.val := hrlt; omega)
        have hr_ne1 : r.castSucc ≠ i.castSucc := fun h ↦ hri (Fin.castSucc_injective _ h)
        have hr_ne2 : r.castSucc ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this
          have : r.val < i.val := hrlt; omega
        change L.app Δ (SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc)) = fX.app Δ x
        rw [hδ]
        change (SSet.stdSimplex.δ r.castSucc ≫ L).app Δ
          (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ iPred)) = fX.app Δ x
        rw [hL_face r.castSucc hr_ne1]; dsimp only [faces]; simp only [hr_ne2, ↓reduceDIte]
        have hback : g ≫ SimplexCategory.δ iPred ≫
            SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i = g ≫ SimplexCategory.δ r := by
          calc g ≫ SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i
              = g ≫ (SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc) ≫ SimplexCategory.σ i := by
                simp only [Category.assoc]
            _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc) ≫ SimplexCategory.σ i := by
                rw [← hδ]
            _ = g ≫ SimplexCategory.δ r := by
                rw [Category.assoc, SimplexCategory.δ_comp_σ_self, Category.comp_id]
        change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i), _⟩ =
          fX.app Δ x
        congr 1; apply Subtype.ext
        exact (congrArg SSet.stdSimplex.objEquiv.symm hback).trans hgx
      · have hrgt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) (Ne.symm hri)
        have hδ : SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc =
            SimplexCategory.δ i ≫ SimplexCategory.δ r.succ :=
          (SimplexCategory.δ_comp_δ (le_of_lt hrgt)).symm
        have hr_ne1 : r.succ ≠ i.castSucc := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at this
          have : i.val < r.val := hrgt; omega
        have hr_ne2 : r.succ ≠ i.succ := fun h ↦ hri (Fin.succ_injective _ h)
        change L.app Δ (SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc)) = fX.app Δ x
        rw [hδ]
        change (SSet.stdSimplex.δ r.succ ≫ L).app Δ
          (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ i)) = fX.app Δ x
        rw [hL_face r.succ hr_ne1]; dsimp only [faces]; simp only [hr_ne2, ↓reduceDIte]
        have hback : g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i =
            g ≫ SimplexCategory.δ r := by
          calc g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i
              = g ≫ (SimplexCategory.δ i ≫ SimplexCategory.δ r.succ) ≫ SimplexCategory.σ i := by
                simp only [Category.assoc]
            _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc) ≫ SimplexCategory.σ i := by
                rw [← hδ]
            _ = g ≫ SimplexCategory.δ r := by
                rw [Category.assoc, SimplexCategory.δ_comp_σ_self, Category.comp_id]
        change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i), _⟩ =
          fX.app Δ x
        congr 1; apply Subtype.ext
        exact (congrArg SSet.stdSimplex.objEquiv.symm hback).trans hgx
  · rw [Category.assoc, hsq.fac_right, ← Category.assoc, δ_castSucc_comp_prismShuffle' (n + 1) i]

/-- Any inner fibration `p : E ⟶ B` between quasicategories that is surjective on vertices
(`HasLiftingProperty (∂Δ[0]).ι p.hom`) and a bicategorical equivalence has the right lifting
property against all monomorphisms in `SSet.{u}`. -/
theorem monomorphisms_rlp_of_innerFibration_and_boundaryZero_and_isBicategoricalEquivalence
    {E B : SSet.QCat.{u}} (p : E ⟶ B)
    (hp_inner : SSet.InnerFibration p.hom)
    (hp0 : HasLiftingProperty (SSet.boundary.{u} 0).ι p.hom)
    (hp_eq : IsBicategoricalEquivalence p) :
    (monomorphisms SSet.{u}).rlp p.hom := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.InnerFibration p.hom := hp_inner
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  cases m with
  | zero => exact hp0
  | succ n =>
    constructor
    intro fX g₀ sq
    obtain ⟨lX, K, hlX, hK0, hK1, hKbd⟩ :=
      relativeHomotopyLift_of_isBicategoricalEquivalence p hp_eq (n + 1) fX g₀ sq.w
    let K' : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj :=
      (β_ (Δ[n + 1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry K
    have hK'_slice_top : prismSlice'.{u} (n + 1) (n + 2) ≫ K' = lX ≫ p.hom := by
      rw [prismSlice'_succ_eq, ← hK0]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      dsimp only [K', internalHomEdgeEval₀, internalHomEvaluationAtVertex]
      change (MonoidalClosed.uncurry K).app Δ
          ((SSet.stdSimplex.map (SimplexCategory.const ⦋n + 1⦌ ⦋1⦌ 0)).app Δ x, x) =
        (MonoidalClosed.uncurry K).app Δ
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit, x)
      congr 1
    have hK'_slice_bot : prismSlice'.{u} (n + 1) 0 ≫ K' = g₀ := by
      rw [prismSlice'_zero_eq, ← hK1]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      dsimp only [K', internalHomEdgeEval₁, internalHomEvaluationAtVertex]
      change (MonoidalClosed.uncurry K).app Δ
          ((SSet.stdSimplex.map (SimplexCategory.const ⦋n + 1⦌ ⦋1⦌ 1)).app Δ x, x) =
        (MonoidalClosed.uncurry K).app Δ
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit, x)
      congr 1
    have hK'_bd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj Δ)
        (hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
        (t : (Δ[1] : SSet.{u}).obj Δ),
        K'.app Δ (x, t) = (fX ≫ p.hom).app Δ ⟨x, hx⟩ := by
      intro Δ x hx t
      have h1 := congrArg MonoidalClosed.uncurry hKbd
      rw [MonoidalClosed.uncurry_natural_left] at h1
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h1 Δ)
        ((t, ⟨x, hx⟩) : ((Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} (n + 1) : SSet.{u})).obj Δ)
      change (MonoidalClosed.uncurry K).app Δ (t, x) =
        (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ p.hom))).app
          Δ (t, ⟨x, hx⟩) at hpt
      rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry] at hpt
      exact hpt
    have hdesc : ∀ k : ℕ, k ≤ n + 1 →
        ∃ f : (Δ[n + 1] : SSet.{u}) ⟶ E.obj,
          (SSet.boundary.{u} (n + 1)).ι ≫ f = fX ∧
          f ≫ p.hom = prismSlice'.{u} (n + 1) (n + 2 - k) ≫ K' := by
      intro k hk
      induction k with
      | zero => exact ⟨lX, hlX, hK'_slice_top.symm⟩
      | succ k ih =>
        obtain ⟨f_next, hf_bd, hf_p⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin (n + 2) := ⟨n + 1 - k, by omega⟩
        have hidx_pos : 0 < idx.val := by change 0 < n + 1 - k; omega
        have hidx_succ : idx.val + 1 = n + 2 - k := by change (n + 1 - k) + 1 = n + 2 - k; omega
        have hidx_val : idx.val = n + 2 - (k + 1) := by change n + 1 - k = n + 2 - (k + 1); omega
        rw [← hidx_succ] at hf_p
        obtain ⟨f_curr, hfc_bd, hfc_p⟩ :=
          innerPrismStep_lift' p.hom idx hidx_pos fX K' hK'_bd f_next hf_bd hf_p
        rw [hidx_val] at hfc_p
        exact ⟨f_curr, hfc_bd, hfc_p⟩
    obtain ⟨f₁, hf₁_bd, hf₁_p⟩ := hdesc (n + 1) (le_refl (n + 1))
    have hsub1 : n + 2 - (n + 1) = 1 := by omega
    rw [hsub1] at hf₁_p
    let v : (Δ[n + 2] : SSet.{u}) ⟶ B.obj := prismShuffle'.{u} (n + 1) (0 : Fin (n + 2)) ≫ K'
    have hv_comm : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ v =
        (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f₁ ≫ p.hom := by
      apply horn_hom_ext_ι'; intro j hj
      rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι]
      by_cases hj1 : j = 1
      · subst hj1
        have hδ1 := δ_succ_comp_prismShuffle'.{u} (n + 1) (0 : Fin (n + 2))
        change (SSet.stdSimplex.δ (0 : Fin (n + 2)).succ ≫ prismShuffle'.{u} (n + 1) 0) ≫ K' =
          (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2)).succ) ≫
            SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2)))) ≫ f₁ ≫ p.hom
        rw [hδ1, ← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_succ,
          CategoryTheory.Functor.map_id, Category.id_comp]
        exact hf₁_p.symm
      · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        have hmem := δ_comp_σ_mem_boundary' (0 : Fin (n + 2)) j hj hj1 Δ (SSet.stdSimplex.objEquiv x)
        have h1 := hK'_bd Δ
          (SSet.stdSimplex.objEquiv.symm
            (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2))))
          hmem (((SSet.stdSimplex.δ j ≫ prismShuffle'.{u} (n + 1) 0).app Δ x).2)
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hf₁_bd Δ)
          ⟨SSet.stdSimplex.objEquiv.symm
            (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2))),
            hmem⟩
        exact h1.trans (congrArg (p.hom.app Δ) h2).symm
    obtain ⟨vLift, hvLift_horn, hvLift_p⟩ := degenerateLeftOuterHorn_lift p.hom n f₁ v hv_comm
    refine ⟨⟨{ l := SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ vLift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
      obtain ⟨g, hg⟩ := exists_factor_thru_δ' r (SSet.stdSimplex.objEquiv x.1) hr
      have hgx : SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r) = x.1 := by
        rw [hg, Equiv.symm_apply_apply]
      change (SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ vLift).app Δ x.1 = fX.app Δ x
      rw [← hgx]
      have hδ0r : SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3)) =
          SimplexCategory.δ (0 : Fin (n + 2)) ≫ SimplexCategory.δ r.succ :=
        (SimplexCategory.δ_comp_δ (Fin.zero_le r)).symm
      have hvLift_face : SSet.stdSimplex.δ r.succ ≫ vLift =
          SSet.stdSimplex.δ r.succ ≫ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f₁ := by
        have h := congrArg (SSet.horn.ι (0 : Fin (n + 3)) r.succ (Fin.succ_ne_zero r) ≫ ·) hvLift_horn
        simpa only [← Category.assoc, SSet.horn.ι_ι] using h
      change vLift.app Δ (SSet.stdSimplex.objEquiv.symm
        (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3)))) = fX.app Δ x
      rw [hδ0r]
      change (SSet.stdSimplex.δ r.succ ≫ vLift).app Δ
        (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ (0 : Fin (n + 2)))) = fX.app Δ x
      rw [hvLift_face]
      have hback : g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
          SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2)) = g ≫ SimplexCategory.δ r := by
        calc g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
              SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2))
            = g ≫ (SimplexCategory.δ (0 : Fin (n + 2)) ≫ SimplexCategory.δ r.succ) ≫
                SimplexCategory.σ (0 : Fin (n + 2)) := by simp only [Category.assoc]
          _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3))) ≫
                SimplexCategory.σ (0 : Fin (n + 2)) := by rw [← hδ0r]
          _ = g ≫ SimplexCategory.δ r := by
                rw [Category.assoc]
                change g ≫ SimplexCategory.δ r ≫
                  (SimplexCategory.δ (0 : Fin (n + 2)).castSucc ≫ SimplexCategory.σ (0 : Fin (n + 2))) = _
                rw [SimplexCategory.δ_comp_σ_self, Category.comp_id]
      change f₁.app Δ (SSet.stdSimplex.objEquiv.symm
        (g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
          SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2)))) = fX.app Δ x
      rw [hback, hgx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf₁_bd Δ) x
    · rw [Category.assoc, hvLift_p]
      change (SSet.stdSimplex.δ (0 : Fin (n + 2)).castSucc ≫ prismShuffle'.{u} (n + 1) 0) ≫ K' = g₀
      rw [δ_castSucc_comp_prismShuffle' (n + 1) (0 : Fin (n + 2))]
      exact hK'_slice_bot

/-! ### Step 2: Pullback-hom of a `QCatIsofibration` against `Δ[0] ↪ J` and any mono -/

/-- Canonical isomorphism `(ihom Δ[0]).obj Q ≅ Q`. -/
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

private lemma ihomDelta0Iso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{u})).map f ≫ (ihomDelta0Iso Y).hom = (ihomDelta0Iso X).hom ≫ f := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
  dsimp only [ihomDelta0Iso, internalHomEvaluationAtVertex]
  change (MonoidalClosed.uncurry ((ihom (Δ[0] : SSet.{u})).map f)).app Δ
      (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
    f.app Δ ((MonoidalClosed.uncurry (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X))).app Δ
      (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g))
  have h := MonoidalClosed.uncurry_natural_right (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X)) f
  rw [Category.id_comp] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) _

private lemma pre_equivIntervalZero_comp_ihomDelta0Iso (Q : SSet.{u}) :
    (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q ≫ (ihomDelta0Iso Q).hom =
      equivalenceIntervalEval₀ Q := by
  dsimp only [equivalenceIntervalEval₀, equivEdgeEval₀]
  rw [← Category.assoc,
    equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q]
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
  dsimp only [ihomDelta0Iso, internalHomEvaluationAtVertex, internalHomEdgeEval₀]
  change (MonoidalClosed.uncurry
      (𝟙 _ ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q)).app Δ
      (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
    (MonoidalClosed.uncurry
      (𝟙 _ ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q)).app Δ
      (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit, g)
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app]
  change (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
      (equivalenceIntervalZeroInclusion.{u}.app Δ
        (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
          (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit), g) =
    (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
      (equivalenceIntervalInclusion.{u}.app Δ
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit), g)
  congr 2

private lemma quasicategory_of_innerFibration_to_qcat {E B : SSet.{u}}
    [SSet.Quasicategory B] (p : E ⟶ B) [SSet.InnerFibration p] :
    SSet.Quasicategory E := by
  refine ⟨fun n i σ hi₀ hin ↦ ?_⟩
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi₀ hin (σ ≫ p)
  have hsq : CommSq σ Λ[n + 2, i].ι p g := ⟨hg⟩
  have : HasLiftingProperty Λ[n + 2, i].ι p :=
    ‹SSet.InnerFibration p›.1 _ (SSet.innerHornInclusions.intro i hi₀ hin)
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

private lemma pre_equivIntervalZero_mem_monomorphisms_rlp (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have h1 : (monomorphisms SSet.{u}).rlp (equivalenceIntervalEval₀ Q.obj) :=
    equivalenceIntervalEval₀_mem_monomorphisms_rlp Q.obj
  have h2 : (monomorphisms SSet.{u}).rlp (ihomDelta0Iso Q.obj).inv :=
    fun _ _ _ _ ↦ inferInstance
  have heq : (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q.obj =
      equivalenceIntervalEval₀ Q.obj ≫ (ihomDelta0Iso Q.obj).inv := by
    rw [← pre_equivIntervalZero_comp_ihomDelta0Iso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  exact fun _ _ i hi ↦ by
    have := h1 i hi
    have := h2 i hi
    infer_instance

/-- For any `QCatIsofibration q : X.obj ⟶ Y.obj`, the pullback-hom against
`equivalenceIntervalZeroInclusion : Δ[0] ↪ J` is a trivial fibration (`(monomorphisms SSet).rlp`). -/
theorem qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp
    {X Y : SSet.QCat.{u}} (q : X.obj ⟶ Y.obj) (hq : QCatIsofibration q) :
    (monomorphisms SSet.{u}).rlp
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
        equivalenceIntervalZeroInclusion.{u} q).π := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.InnerFibration q := hq.innerFibration
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    equivalenceIntervalZeroInclusion.{u} q
  have hinner : SSet.InnerFibration sq.π := SSet.innerFibration_pullbackObjObjπ sq
  have hpreY_rlp : (monomorphisms SSet.{u}).rlp
      ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Y.obj) :=
    pre_equivIntervalZero_mem_monomorphisms_rlp Y
  have hpreX_rlp : (monomorphisms SSet.{u}).rlp
      ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app X.obj) :=
    pre_equivIntervalZero_mem_monomorphisms_rlp X
  have hpb_fst_rlp : (monomorphisms SSet.{u}).rlp sq.fst := by
    intro A B i hi
    have : HasLiftingProperty i
        ((MonoidalClosed.internalHom.map equivalenceIntervalZeroInclusion.{u}.op).app Y.obj) :=
      hpreY_rlp i hi
    exact sq.isPullback.flip.hasLiftingProperty i
  have hpt_qcat : SSet.Quasicategory sq.pt := by
    have : SSet.Quasicategory ((MonoidalClosed.internalHom.obj (op (Δ[0] : SSet.{u}))).obj X.obj) :=
      inferInstanceAs (SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj X.obj))
    have hfst_inner : SSet.InnerFibration sq.fst :=
      ⟨fun _ _ _ h ↦ hpb_fst_rlp _ (SSet.innerHornInclusions_le_monomorphisms _ h)⟩
    exact quasicategory_of_innerFibration_to_qcat sq.fst
  let domQ : SSet.QCat.{u} := ⟨(ihom J).obj X.obj, inferInstance⟩
  let codQ : SSet.QCat.{u} := ⟨sq.pt, hpt_qcat⟩
  let baseQ : SSet.QCat.{u} := ⟨(ihom (Δ[0] : SSet.{u})).obj X.obj, inferInstance⟩
  have hp0 : HasLiftingProperty (SSet.boundary.{u} 0).ι sq.π := by
    constructor
    intro u v _
    let x₀ : (Δ[0] : SSet.{u}) ⟶ X.obj := v ≫ sq.fst ≫ (ihomDelta0Iso X.obj).hom
    let vJ : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj Y.obj := v ≫ sq.snd
    let toD0 : J ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from J
    let gY : J ⟶ Y.obj := CartesianMonoidalCategory.lift (𝟙 J) toD0 ≫ MonoidalClosed.uncurry vJ
    have hcomm : equivalenceIntervalZeroInclusion.{u} ≫ gY = x₀ ≫ q := by
      have hright : x₀ ≫ q =
          vJ ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Y.obj ≫
            (ihomDelta0Iso Y.obj).hom := by
        dsimp only [x₀, vJ]
        rw [Category.assoc, Category.assoc, ← ihomDelta0Iso_hom_naturality q, ← Category.assoc,
          ← Category.assoc, Category.assoc v sq.fst]
        change (v ≫ (sq.fst ≫ (MonoidalClosed.internalHom.obj (op (Δ[0] : SSet.{u}))).map q)) ≫
            (ihomDelta0Iso Y.obj).hom = _
        rw [sq.isPullback.w, ← Category.assoc v, Category.assoc]
        rfl
      rw [hright]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro t
      dsimp only [gY, ihomDelta0Iso, internalHomEvaluationAtVertex]
      change (MonoidalClosed.uncurry vJ).app Δ
          (equivalenceIntervalZeroInclusion.{u}.app Δ t,
            toD0.app Δ (equivalenceIntervalZeroInclusion.{u}.app Δ t)) =
        (MonoidalClosed.uncurry
          (vJ ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Y.obj)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, t)
      rw [MonoidalClosed.uncurry_pre_app]
      change (MonoidalClosed.uncurry vJ).app Δ
          (equivalenceIntervalZeroInclusion.{u}.app Δ t,
            toD0.app Δ (equivalenceIntervalZeroInclusion.{u}.app Δ t)) =
        (MonoidalClosed.uncurry vJ).app Δ
          (equivalenceIntervalZeroInclusion.{u}.app Δ
            (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
              (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit), t)
      exact congrArg ((MonoidalClosed.uncurry vJ).app Δ) <| Prod.ext
        (congrArg (equivalenceIntervalZeroInclusion.{u}.app Δ)
          (SSet.stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
        (SSet.stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} q := hq.liftEquivInterval
    have hsq_lift : CommSq x₀ equivalenceIntervalZeroInclusion.{u} q gY := ⟨hcomm.symm⟩
    let lJ : J ⟶ X.obj := hsq_lift.lift
    let l : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj X.obj :=
      MonoidalClosed.curry (CartesianMonoidalCategory.fst J (Δ[0] : SSet.{u}) ≫ lJ)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      exfalso
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
      exact hj ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
    · apply sq.isPullback.hom_ext
      · rw [Category.assoc, sq.π_fst]
        apply MonoidalClosed.uncurry_injective
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
        rcases p with ⟨t₁, t₂⟩
        have ht12 : t₁ = t₂ := by
          apply SSet.stdSimplex.ext; intro i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change (MonoidalClosed.uncurry (l ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app X.obj)).app Δ (t₁, t₂) =
          (MonoidalClosed.uncurry (v ≫ sq.fst)).app Δ (t₁, t₂)
        rw [MonoidalClosed.uncurry_pre_app]
        dsimp only [l]
        rw [MonoidalClosed.uncurry_curry]
        change (equivalenceIntervalZeroInclusion.{u} ≫ lJ).app Δ t₁ =
          (MonoidalClosed.uncurry (v ≫ sq.fst)).app Δ (t₁, t₂)
        rw [hsq_lift.fac_left]
        dsimp only [x₀, ihomDelta0Iso, internalHomEvaluationAtVertex]
        change (MonoidalClosed.uncurry (v ≫ sq.fst)).app Δ
            (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
              (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, t₁) =
          (MonoidalClosed.uncurry (v ≫ sq.fst)).app Δ (t₁, t₂)
        congr 1; apply Prod.ext
        · apply SSet.stdSimplex.ext; intro i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        · exact ht12
      · rw [Category.assoc, sq.π_snd]
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry (l ≫ (ihom J).map q) = MonoidalClosed.uncurry (v ≫ sq.snd)
        dsimp only [l, vJ]
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
          hsq_lift.fac_right]
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
        rcases p with ⟨x, t⟩
        change (MonoidalClosed.uncurry (v ≫ sq.snd)).app Δ (x, toD0.app Δ x) =
          (MonoidalClosed.uncurry (v ≫ sq.snd)).app Δ (x, t)
        congr 1; apply Prod.ext
        · rfl
        · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have heq : IsBicategoricalEquivalence (ObjectProperty.homMk sq.π : domQ ⟶ codQ) := by
    have hcomp :
        (ObjectProperty.homMk sq.π : domQ ⟶ codQ) ≫
        (ObjectProperty.homMk sq.fst : codQ ⟶ baseQ) =
        ObjectProperty.homMk ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app X.obj) := by
      apply ObjectProperty.hom_ext
      exact sq.π_fst
    exact IsBicategoricalEquivalence.of_comp_right
      (monoRLP_isBicategoricalEquivalence _ hpb_fst_rlp)
      (by rw [hcomp]; exact monoRLP_isBicategoricalEquivalence _ hpreX_rlp)
  exact monomorphisms_rlp_of_innerFibration_and_boundaryZero_and_isBicategoricalEquivalence
    (ObjectProperty.homMk sq.π : domQ ⟶ codQ) hinner hp0 heq

/-- For any monomorphism `j : K ⟶ L` and any `QCatIsofibration q : X.obj ⟶ Y.obj`, the
pullback-hom `X^L ⟶ X^K ×_{Y^K} Y^L` is a `QCatIsofibration`. -/
theorem qcatIsofibration_pullbackObjObjπ_of_mono
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j]
    {X Y : SSet.QCat.{u}} (q : X.obj ⟶ Y.obj) (hq : QCatIsofibration q) :
    QCatIsofibration
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j q).π := by
  have : SSet.InnerFibration q := hq.innerFibration
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j q
  refine ⟨SSet.innerFibration_pullbackObjObjπ sq₁₃, ?_⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j
    equivalenceIntervalZeroInclusion.{u}
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    equivalenceIntervalZeroInclusion.{u} q
  rw [MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂.flipTensor sq₁₃']
  exact qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp q hq j
    (monomorphisms.infer_property j)

/-- Transported version of `qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp`:
for any `QCatIsofibration q : X.obj ⟶ Y.obj`, the pullback comparison map
`X^J ⟶ pullback q (equivalenceIntervalEval₀ Y.obj)` is in `(monomorphisms SSet).rlp`. -/
theorem qcatIsofibration_equivPathPullback_mem_monomorphisms_rlp
    {X Y : SSet.QCat.{u}} (q : X.obj ⟶ Y.obj) (hq : QCatIsofibration q) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift (equivalenceIntervalEval₀ X.obj)
        ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).map q)
        (by
          rw [← pre_equivIntervalZero_comp_ihomDelta0Iso, ← pre_equivIntervalZero_comp_ihomDelta0Iso,
            Category.assoc, ← ihomDelta0Iso_hom_naturality q, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ (ihomDelta0Iso Y.obj).hom)
            ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).naturality q).symm) :
        (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj X.obj ⟶
          pullback q (equivalenceIntervalEval₀ Y.obj)) := by
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    equivalenceIntervalZeroInclusion.{u} q
  let e : sq.pt ≅ pullback q (equivalenceIntervalEval₀ Y.obj) :=
    { hom := pullback.lift
        (sq.fst ≫ (ihomDelta0Iso X.obj).hom)
        sq.snd
        (by
          rw [Category.assoc, ← ihomDelta0Iso_hom_naturality q, ← Category.assoc]
          change (sq.fst ≫ (MonoidalClosed.internalHom.obj (op (Δ[0] : SSet.{u}))).map q) ≫
              (ihomDelta0Iso Y.obj).hom = _
          rw [sq.isPullback.w, Category.assoc]
          exact congrArg (sq.snd ≫ ·) (pre_equivIntervalZero_comp_ihomDelta0Iso Y.obj))
      inv := sq.isPullback.lift
        (pullback.fst q (equivalenceIntervalEval₀ Y.obj) ≫ (ihomDelta0Iso X.obj).inv)
        (pullback.snd q (equivalenceIntervalEval₀ Y.obj))
        (by
          change pullback.fst q (equivalenceIntervalEval₀ Y.obj) ≫
              (ihomDelta0Iso X.obj).inv ≫ (ihom (Δ[0] : SSet.{u})).map q =
            pullback.snd q (equivalenceIntervalEval₀ Y.obj) ≫
              (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Y.obj
          have hnat : (ihomDelta0Iso X.obj).inv ≫ (ihom (Δ[0] : SSet.{u})).map q =
              q ≫ (ihomDelta0Iso Y.obj).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, ← ihomDelta0Iso_hom_naturality q,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [hnat, ← Category.assoc, pullback.condition, Category.assoc]
          rw [← pre_equivIntervalZero_comp_ihomDelta0Iso, Category.assoc, Iso.hom_inv_id,
            Category.comp_id])
      hom_inv_id := by
        apply sq.isPullback.hom_ext
        · rw [Category.assoc, sq.isPullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, sq.isPullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq.isPullback.lift_fst,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, sq.isPullback.lift_snd, Category.id_comp] }
  have hfac :
      sq.π ≫ e.hom =
      pullback.lift (equivalenceIntervalEval₀ X.obj) ((ihom J).map q)
        (by
          rw [← pre_equivIntervalZero_comp_ihomDelta0Iso, ← pre_equivIntervalZero_comp_ihomDelta0Iso,
            Category.assoc, ← ihomDelta0Iso_hom_naturality q, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ (ihomDelta0Iso Y.obj).hom)
            ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).naturality q).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq.π_fst, pullback.lift_fst]
      exact pre_equivIntervalZero_comp_ihomDelta0Iso X.obj
    · rw [Category.assoc, pullback.lift_snd, sq.π_snd, pullback.lift_snd]; rfl
  rw [← hfac]
  have h1 := qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp q hq
  intro A B i hi
  have := h1 i hi
  have : HasLiftingProperty i e.hom := by
    constructor; intro f g sq'
    refine ⟨⟨{ l := g ≫ e.inv, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, ← sq'.w, Category.assoc, e.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  infer_instance

/-- Every simplex in `∂Δ[1]` is constant, equal to its value at `0`. -/
private lemma boundary1_const_eq' {Δ : SimplexCategoryᵒᵖ}
    (x : (SSet.boundary.{u} 1 : SSet.{u}).obj Δ) (i : Fin (Δ.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv x.1).toOrderHom i =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  have hne_i : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ≠ j := fun h ↦ hj ⟨i, h⟩
  have hne_0 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 ≠ j := fun h ↦ hj ⟨0, h⟩
  rcases h2 j with rfl | rfl <;>
    rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) with hi | hi <;>
    rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) with h0 | h0 <;>
    simp_all

/-- Canonical isomorphism `(ihom ∂Δ[1]).obj Q ≅ Q ⊗ Q`. -/
private def ihomBoundary1Iso' (Q : SSet.{u}) :
    (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q ≅ Q ⊗ Q where
  hom :=
    CartesianMonoidalCategory.lift
      ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q ≫ (ihomDelta0Iso Q).hom)
      ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q ≫ (ihomDelta0Iso Q).hom)
  inv :=
    MonoidalClosed.curry
      { app := fun Δ ↦ TypeCat.ofHom fun p ↦
          if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
        naturality := fun Δ₁ Δ₂ f ↦ by
          apply ConcreteCategory.hom_ext; intro p
          have hconst :
              (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
              (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
            change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
              (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
            exact boundary1_const_eq' p.1 (f.unop.toOrderHom 0)
          change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
              Q.map f p.2.1 else Q.map f p.2.2) =
            Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
          rw [hconst]; split_ifs <;> rfl }
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rcases p with ⟨x, g⟩
    change (if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then
        ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q ≫
          (ihomDelta0Iso Q).hom).app Δ g
      else
        ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q ≫
          (ihomDelta0Iso Q).hom).app Δ g) =
      (MonoidalClosed.uncurry (𝟙 ((ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q))).app Δ (x, g)
    split_ifs with hx0
    · have hx : x = (SSet.boundary.ι (n := 0) (1 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit) := by
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
        change (SSet.stdSimplex.objEquiv x.1).toOrderHom i = _
        rw [boundary1_const_eq' x i, hx0]; rfl
      conv_rhs => rw [hx]
      rfl
    · have hx : x = (SSet.boundary.ι (n := 0) (0 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit) := by
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
        change (SSet.stdSimplex.objEquiv x.1).toOrderHom i = _
        rw [boundary1_const_eq' x i]
        have hx1 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 1 := by
          have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
          rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) with h | h
          · exact absurd h hx0
          · exact h
        rw [hx1]; rfl
      conv_rhs => rw [hx]
      rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      let φ : (SSet.boundary.{u} 1 : SSet.{u}) ⊗ (Q ⊗ Q) ⟶ Q :=
        { app := fun Δ ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun Δ₁ Δ₂ f ↦ by
            apply ConcreteCategory.hom_ext; intro p
            have hconst :
                (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
              change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
              exact boundary1_const_eq' p.1 (f.unop.toOrderHom 0)
            change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
                Q.map f p.2.1 else Q.map f p.2.2) =
              Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
            rw [hconst]; split_ifs <;> rfl }
      have hpre : MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q =
          MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (1 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change (MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q) ≫
        (ihomDelta0Iso Q).hom = _
      rw [hpre]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      change (MonoidalClosed.uncurry
          (MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (1 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ))).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, p) = p.1
      rw [MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      let φ : (SSet.boundary.{u} 1 : SSet.{u}) ⊗ (Q ⊗ Q) ⟶ Q :=
        { app := fun Δ ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun Δ₁ Δ₂ f ↦ by
            apply ConcreteCategory.hom_ext; intro p
            have hconst :
                (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
              change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
              exact boundary1_const_eq' p.1 (f.unop.toOrderHom 0)
            change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
                Q.map f p.2.1 else Q.map f p.2.2) =
              Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
            rw [hconst]; split_ifs <;> rfl }
      have hpre : MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q =
          MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (0 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change (MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q) ≫
        (ihomDelta0Iso Q).hom = _
      rw [hpre]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      change (MonoidalClosed.uncurry
          (MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (0 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ))).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, p) = p.2
      rw [MonoidalClosed.uncurry_curry]
      rfl

private lemma ihomBoundary1Iso'_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (SSet.boundary.{u} 1 : SSet.{u})).map f ≫ (ihomBoundary1Iso' Y).hom =
      (ihomBoundary1Iso' X).hom ≫ (f ⊗ₘ f) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [ihomBoundary1Iso', Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.tensorHom_fst]
    rw [← Category.assoc _ _ f, CartesianMonoidalCategory.lift_fst, Category.assoc,
      ← ihomDelta0Iso_hom_naturality f, ← Category.assoc,
      (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).naturality f, Category.assoc]
  · simp only [ihomBoundary1Iso', Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.tensorHom_snd]
    rw [← Category.assoc _ _ f, CartesianMonoidalCategory.lift_snd, Category.assoc,
      ← ihomDelta0Iso_hom_naturality f, ← Category.assoc,
      (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).naturality f, Category.assoc]

private lemma pre_equivIntervalBoundary1_comp_ihomBoundary1Iso' (Q : SSet.{u}) :
    (MonoidalClosed.pre
        ((SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u})).app Q ≫
        (ihomBoundary1Iso' Q).hom =
      CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ Q) (equivalenceIntervalEval₁ Q) := by
  let j : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
    (SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u}
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [ihomBoundary1Iso']
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    rw [← pre_equivIntervalZero_comp_ihomDelta0Iso]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
    dsimp only [ihomDelta0Iso, internalHomEvaluationAtVertex]
    change (MonoidalClosed.uncurry
        ((MonoidalClosed.pre j).app Q ≫
          (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q)).app Δ
        (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
          (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
      (MonoidalClosed.uncurry
        ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q)).app Δ
        (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
          (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g)
    rw [MonoidalClosed.uncurry_pre_app,
      ← Category.id_comp ((MonoidalClosed.pre j).app Q),
      MonoidalClosed.uncurry_pre_app,
      ← Category.id_comp ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Q),
      MonoidalClosed.uncurry_pre_app]
    change (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
        (j.app Δ ((SSet.boundary.ι (n := 0) (1 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit)), g) =
      (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
        (equivalenceIntervalZeroInclusion.{u}.app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit), g)
    congr 2
  · dsimp only [ihomBoundary1Iso']
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    dsimp only [equivalenceIntervalEval₁]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
    dsimp only [ihomDelta0Iso, internalHomEvaluationAtVertex]
    change (MonoidalClosed.uncurry
        ((MonoidalClosed.pre j).app Q ≫
          (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q)).app Δ
        (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
          (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
      (MonoidalClosed.uncurry
        ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q)).app Δ
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit, g)
    rw [MonoidalClosed.uncurry_pre_app,
      ← Category.id_comp ((MonoidalClosed.pre j).app Q),
      MonoidalClosed.uncurry_pre_app,
      ← Category.id_comp ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q),
      MonoidalClosed.uncurry_pre_app]
    change (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
        (j.app Δ ((SSet.boundary.ι (n := 0) (0 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit)), g) =
      (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q))).app Δ
        (equivalenceIntervalInclusion.{u}.app Δ
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit), g)
    congr 2

/-- For any `QCatIsofibration q : X.obj ⟶ Y.obj`, the endpoint-pair pullback-hom
`X^J ⟶ pullback (q ⊗ₘ q) (evPair Y.obj)` is a `QCatIsofibration`. -/
theorem qcatIsofibration_equivPathEvalPairPullback
    {X Y : SSet.QCat.{u}} (q : X.obj ⟶ Y.obj) (hq : QCatIsofibration q) :
    QCatIsofibration
      (pullback.lift
        (CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ X.obj)
          (equivalenceIntervalEval₁ X.obj))
        ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).map q)
        (by
          rw [← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
            ← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
            Category.assoc, ← ihomBoundary1Iso'_hom_naturality q,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ (ihomBoundary1Iso' Y.obj).hom)
            ((MonoidalClosed.pre
              ((SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u})).naturality q).symm) :
        (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj X.obj ⟶
          pullback (q ⊗ₘ q)
            (CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ Y.obj)
              (equivalenceIntervalEval₁ Y.obj))) := by
  let j : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
    (SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u}
  have : Mono j := mono_comp _ _
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j q
  let evY := CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ Y.obj)
    (equivalenceIntervalEval₁ Y.obj)
  let e : sq.pt ≅ pullback (q ⊗ₘ q) evY :=
    { hom := pullback.lift
        (sq.fst ≫ (ihomBoundary1Iso' X.obj).hom)
        sq.snd
        (by
          rw [Category.assoc, ← ihomBoundary1Iso'_hom_naturality q, ← Category.assoc]
          change (sq.fst ≫ (MonoidalClosed.internalHom.obj (op (SSet.boundary.{u} 1 : SSet.{u}))).map q) ≫
              (ihomBoundary1Iso' Y.obj).hom = _
          rw [sq.isPullback.w, Category.assoc]
          exact congrArg (sq.snd ≫ ·) (pre_equivIntervalBoundary1_comp_ihomBoundary1Iso' Y.obj))
      inv := sq.isPullback.lift
        (pullback.fst (q ⊗ₘ q) evY ≫ (ihomBoundary1Iso' X.obj).inv)
        (pullback.snd (q ⊗ₘ q) evY)
        (by
          change pullback.fst (q ⊗ₘ q) evY ≫
              (ihomBoundary1Iso' X.obj).inv ≫ (ihom (SSet.boundary.{u} 1 : SSet.{u})).map q =
            pullback.snd (q ⊗ₘ q) evY ≫ (MonoidalClosed.pre j).app Y.obj
          have hnat : (ihomBoundary1Iso' X.obj).inv ≫
              (ihom (SSet.boundary.{u} 1 : SSet.{u})).map q =
              (q ⊗ₘ q) ≫ (ihomBoundary1Iso' Y.obj).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, ← ihomBoundary1Iso'_hom_naturality q,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [hnat, ← Category.assoc, pullback.condition, Category.assoc]
          congr 1
          dsimp only [evY]
          rw [← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso', Category.assoc,
            Iso.hom_inv_id, Category.comp_id])
      hom_inv_id := by
        apply sq.isPullback.hom_ext
        · rw [Category.assoc, sq.isPullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, sq.isPullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq.isPullback.lift_fst,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, sq.isPullback.lift_snd, Category.id_comp] }
  have hfac :
      sq.π ≫ e.hom =
      pullback.lift
        (CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ X.obj)
          (equivalenceIntervalEval₁ X.obj))
        ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).map q)
        (by
          dsimp only [evY]
          rw [← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
            ← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
            Category.assoc, ← ihomBoundary1Iso'_hom_naturality q,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ (ihomBoundary1Iso' Y.obj).hom)
            ((MonoidalClosed.pre j).naturality q).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq.π_fst, pullback.lift_fst]
      exact pre_equivIntervalBoundary1_comp_ihomBoundary1Iso' X.obj
    · rw [Category.assoc, pullback.lift_snd, sq.π_snd, pullback.lift_snd]; rfl
  rw [← hfac]
  exact qcatIsofibration_comp
    (qcatIsofibration_pullbackObjObjπ_of_mono j q hq)
    (qcatIsofibration_of_iso e)

/-! ### Step 3: Unconditional `QCatIsofibrationTowerEquivHypothesis` and `W`-localization bridge -/

/-- **Unconditional Tower-Equivalence Theorem for `QCatIsofibration` Towers**:
A levelwise bicategorical equivalence `α : F ⟶ G` between `QCatIsofibration` towers in
`SSet.QCat.{u}` induces a bicategorical equivalence on `qcatTowerLimit`. -/
theorem qcatIsofibrationTowerEquivHypothesis : QCatIsofibrationTowerEquivHypothesis.{u} := by
  intro F G hF hG α hα
  let F' : ℕᵒᵖ ⥤ SSet.{u} := F ⋙ ObjectProperty.ι SSet.Quasicategory
  let G' : ℕᵒᵖ ⥤ SSet.{u} := G ⋙ ObjectProperty.ι SSet.Quasicategory
  let α' : F' ⟶ G' := CategoryTheory.Functor.whiskerRight α (ObjectProperty.ι SSet.Quasicategory)
  let E' : ℕᵒᵖ ⥤ SSet.{u} := qcatEquivPathSpaceDiagram α'
  have hE'_qcat : ∀ j : ℕᵒᵖ, SSet.Quasicategory (E'.obj j) := fun j ↦ by
    have : SSet.Quasicategory (F'.obj j) := (F.obj j).property
    have : SSet.Quasicategory (G'.obj j) := (G.obj j).property
    exact qcatEquivPathSpace_quasicategory (α'.app j)
  let E : ℕᵒᵖ ⥤ SSet.QCat.{u} :=
    { obj := fun j ↦ ⟨E'.obj j, hE'_qcat j⟩
      map := fun u ↦ ObjectProperty.homMk (E'.map u)
      map_id := fun j ↦ by apply ObjectProperty.hom_ext; exact E'.map_id j
      map_comp := fun u v ↦ by apply ObjectProperty.hom_ext; exact E'.map_comp u v }
  let fstNT : E ⟶ F :=
    { app := fun j ↦ ObjectProperty.homMk ((qcatEquivPathSpaceDiagramFst α').app j)
      naturality := fun _ _ u ↦ by
        apply ObjectProperty.hom_ext
        exact (qcatEquivPathSpaceDiagramFst α').naturality u }
  let projNT : E ⟶ G :=
    { app := fun j ↦ ObjectProperty.homMk ((qcatEquivPathSpaceDiagramProj α').app j)
      naturality := fun _ _ u ↦ by
        apply ObjectProperty.hom_ext
        exact (qcatEquivPathSpaceDiagramProj α').naturality u }
  let secNT : F ⟶ E :=
    { app := fun j ↦ ObjectProperty.homMk ((qcatEquivPathSpaceDiagramSec α').app j)
      naturality := fun _ _ u ↦ by
        apply ObjectProperty.hom_ext
        exact (qcatEquivPathSpaceDiagramSec α').naturality u }
  -- Step A: Every pullback comparison map for `fstNT : E ⟶ F` is in `(monomorphisms SSet).rlp`.
  have hfst_step : ∀ n : ℕ,
      (monomorphisms SSet.{u}).rlp
        (pullback.lift ((E.map (homOfLE (Nat.le_succ n)).op).hom) ((fstNT.app (op (n + 1))).hom)
          ((CategoryTheory.Functor.whiskerRight fstNT
            (ObjectProperty.ι SSet.Quasicategory)).naturality (homOfLE (Nat.le_succ n)).op)) := by
    intro n
    let p_n : (F.obj (op (n + 1))).obj ⟶ (F.obj (op n)).obj :=
      (F.map (homOfLE (Nat.le_succ n)).op).hom
    let q_n : (G.obj (op (n + 1))).obj ⟶ (G.obj (op n)).obj :=
      (G.map (homOfLE (Nat.le_succ n)).op).hom
    let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
    let stepMap := pullback.lift ((E.map (homOfLE (Nat.le_succ n)).op).hom)
      ((fstNT.app (op (n + 1))).hom)
      ((CategoryTheory.Functor.whiskerRight fstNT
        (ObjectProperty.ι SSet.Quasicategory)).naturality (homOfLE (Nat.le_succ n)).op)
    have hqn_w : equivalenceIntervalEval₀ (G.obj (op (n + 1))).obj ≫ q_n =
        (ihom J).map q_n ≫ equivalenceIntervalEval₀ (G.obj (op n)).obj := by
        rw [← pre_equivIntervalZero_comp_ihomDelta0Iso, ← pre_equivIntervalZero_comp_ihomDelta0Iso,
          Category.assoc, ← ihomDelta0Iso_hom_naturality q_n, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ (ihomDelta0Iso (G.obj (op n)).obj).hom)
          ((MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).naturality q_n).symm
    let qnPb : (ihom J).obj (G.obj (op (n + 1))).obj ⟶
        pullback q_n (equivalenceIntervalEval₀ (G.obj (op n)).obj) :=
      pullback.lift (equivalenceIntervalEval₀ (G.obj (op (n + 1))).obj) ((ihom J).map q_n) hqn_w
    have hqnPb_rlp : (monomorphisms SSet.{u}).rlp qnPb :=
      qcatIsofibration_equivPathPullback_mem_monomorphisms_rlp q_n (hG n)
    have hbot_w :
        (pullback.snd ((CategoryTheory.Functor.whiskerRight fstNT
          (ObjectProperty.ι SSet.Quasicategory)).app (op n))
          ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ≫
          α'.app (op (n + 1))) ≫ q_n =
        (pullback.fst ((CategoryTheory.Functor.whiskerRight fstNT
          (ObjectProperty.ι SSet.Quasicategory)).app (op n))
          ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ≫
          qcatEquivPathSpacePath (α'.app (op n))) ≫
          equivalenceIntervalEval₀ (G.obj (op n)).obj := by
      have hnat : α'.app (op (n + 1)) ≫ q_n = p_n ≫ α'.app (op n) :=
        (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
      have hpb_cond : pullback.snd ((CategoryTheory.Functor.whiskerRight fstNT
          (ObjectProperty.ι SSet.Quasicategory)).app (op n))
          ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ≫ p_n =
        pullback.fst ((CategoryTheory.Functor.whiskerRight fstNT
          (ObjectProperty.ι SSet.Quasicategory)).app (op n))
          ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ≫
          qcatEquivPathSpaceFst (α'.app (op n)) :=
        pullback.condition.symm
      rw [Category.assoc, hnat, ← Category.assoc, hpb_cond, Category.assoc]
      exact congrArg (pullback.fst _ _ ≫ ·) pullback.condition
    let botMap :
        pullback ((CategoryTheory.Functor.whiskerRight fstNT
          (ObjectProperty.ι SSet.Quasicategory)).app (op n))
          ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ⟶
        pullback q_n (equivalenceIntervalEval₀ (G.obj (op n)).obj) :=
      pullback.lift
        (pullback.snd _ _ ≫ α'.app (op (n + 1)))
        (pullback.fst _ _ ≫ qcatEquivPathSpacePath (α'.app (op n)))
        hbot_w
    have hpb : IsPullback stepMap (qcatEquivPathSpacePath (α'.app (op (n + 1)))) botMap qnPb := by
      have hs_w : ∀ s : PullbackCone botMap qnPb,
          (s.fst ≫ pullback.snd _ _) ≫ α'.app (op (n + 1)) =
          s.snd ≫ equivalenceIntervalEval₀ (G'.obj (op (n + 1))) := fun s ↦ by
        have hbot : botMap ≫ pullback.fst _ _ =
            pullback.snd ((CategoryTheory.Functor.whiskerRight fstNT
              (ObjectProperty.ι SSet.Quasicategory)).app (op n))
              ((F ⋙ ObjectProperty.ι SSet.Quasicategory).map (homOfLE (Nat.le_succ n)).op) ≫
              α'.app (op (n + 1)) :=
          pullback.lift_fst _ _ _
        have hqn : qnPb ≫ pullback.fst _ _ = equivalenceIntervalEval₀ (G.obj (op (n + 1))).obj :=
          pullback.lift_fst _ _ _
        have h1 := congrArg (· ≫ pullback.fst _ _) s.condition
        rw [Category.assoc, hbot, Category.assoc, hqn] at h1
        rw [Category.assoc]
        exact h1
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift
        (s.fst ≫ pullback.snd _ _) s.snd (hs_w s)) ?_ ?_ ?_⟩⟩
      · apply pullback.hom_ext
        · dsimp only [stepMap, botMap, qnPb]
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd,
            Category.assoc, pullback.lift_fst]
          exact pullback.condition
        · dsimp only [stepMap, botMap, qnPb]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_fst,
            Category.assoc, pullback.lift_snd]
          exact qcatEquivPathSpaceMap_comp_path _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
      · intro s
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          apply pullback.hom_ext
          · have hE_fst :
                (E.map (homOfLE (Nat.le_succ n)).op).hom ≫
                  pullback.fst (α'.app (op n)) (equivalenceIntervalEval₀ (G'.obj (op n))) =
                pullback.fst (α'.app (op (n + 1))) (equivalenceIntervalEval₀ (G'.obj (op (n + 1)))) ≫
                  F'.map (homOfLE (Nat.le_succ n)).op :=
              qcatEquivPathSpaceMap_comp_fst _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
            rw [Category.assoc, hE_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
            exact congrArg (s.fst ≫ ·) pullback.condition.symm
          · have hE_path :
                (E.map (homOfLE (Nat.le_succ n)).op).hom ≫
                  pullback.snd (α'.app (op n)) (equivalenceIntervalEval₀ (G'.obj (op n))) =
                pullback.snd (α'.app (op (n + 1))) (equivalenceIntervalEval₀ (G'.obj (op (n + 1)))) ≫
                  (ihom J).map (G'.map (homOfLE (Nat.le_succ n)).op) :=
              qcatEquivPathSpaceMap_comp_path _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
            rw [Category.assoc, hE_path, ← Category.assoc, pullback.lift_snd]
            have h2 := congrArg (· ≫ pullback.snd _ _) s.condition
            simp only [botMap, qnPb, Category.assoc, pullback.lift_snd] at h2
            exact h2.symm
        · rw [Category.assoc, pullback.lift_snd]
          exact pullback.lift_fst _ _ _
      · intro s
        exact pullback.lift_snd _ _ _
      · intro s m hm1 hm2
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          have h1 := congrArg (· ≫ pullback.snd _ _) hm1
          dsimp only [stepMap] at h1
          rw [Category.assoc, pullback.lift_snd] at h1
          exact h1
        · rw [pullback.lift_snd]; exact hm2
    intro A B i hi
    have : HasLiftingProperty i qnPb := hqnPb_rlp i hi
    exact hpb.flip.hasLiftingProperty i
  -- Step B: `E` is a `QCatIsofibration` tower.
  have hE : ∀ n : ℕ, QCatIsofibration ((E.map (homOfLE (Nat.le_succ n)).op).hom) := by
    intro n
    let stepMap := pullback.lift ((E.map (homOfLE (Nat.le_succ n)).op).hom)
      ((fstNT.app (op (n + 1))).hom)
      ((CategoryTheory.Functor.whiskerRight fstNT
        (ObjectProperty.ι SSet.Quasicategory)).naturality (homOfLE (Nat.le_succ n)).op)
    have hstep_iso : QCatIsofibration stepMap :=
      ⟨⟨fun _ _ _ h ↦ hfst_step n _ (SSet.innerHornInclusions_le_monomorphisms _ h)⟩,
        hfst_step n equivalenceIntervalZeroInclusion.{u}
          (monomorphisms.infer_property equivalenceIntervalZeroInclusion.{u})⟩
    have hpb_iso : QCatIsofibration
        (pullback.fst (qcatEquivPathSpaceFst (α'.app (op n)))
          ((F.map (homOfLE (Nat.le_succ n)).op).hom)) :=
      qcatIsofibration_pullback_fst (qcatEquivPathSpaceFst (α'.app (op n)))
        ((F.map (homOfLE (Nat.le_succ n)).op).hom) (hF n)
    have hfac : stepMap ≫
        pullback.fst (qcatEquivPathSpaceFst (α'.app (op n)))
          ((F.map (homOfLE (Nat.le_succ n)).op).hom) =
        (E.map (homOfLE (Nat.le_succ n)).op).hom := pullback.lift_fst _ _ _
    rw [← hfac]
    exact qcatIsofibration_comp hstep_iso hpb_iso
  -- Step C: Every pullback comparison map for `projNT : E ⟶ G` is in `(monomorphisms SSet).rlp`.
  have hproj_step : ∀ n : ℕ,
      (monomorphisms SSet.{u}).rlp
        (pullback.lift ((E.map (homOfLE (Nat.le_succ n)).op).hom) ((projNT.app (op (n + 1))).hom)
          ((CategoryTheory.Functor.whiskerRight projNT
            (ObjectProperty.ι SSet.Quasicategory)).naturality (homOfLE (Nat.le_succ n)).op)) := by
    intro n
    let p_n : (F.obj (op (n + 1))).obj ⟶ (F.obj (op n)).obj :=
      (F.map (homOfLE (Nat.le_succ n)).op).hom
    let q_n : (G.obj (op (n + 1))).obj ⟶ (G.obj (op n)).obj :=
      (G.map (homOfLE (Nat.le_succ n)).op).hom
    let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
    let P_n : SSet.{u} := pullback (qcatEquivPathSpaceProj (α'.app (op n))) q_n
    let stepMap : E'.obj (op (n + 1)) ⟶ P_n :=
      pullback.lift ((E.map (homOfLE (Nat.le_succ n)).op).hom) ((projNT.app (op (n + 1))).hom)
        ((CategoryTheory.Functor.whiskerRight projNT
          (ObjectProperty.ι SSet.Quasicategory)).naturality (homOfLE (Nat.le_succ n)).op)
    -- Intermediate object `M_n := F_{n+1} ×_{F_n} P_n`.
    let toFn : P_n ⟶ (F.obj (op n)).obj :=
      pullback.fst _ _ ≫ qcatEquivPathSpaceFst (α'.app (op n))
    let M_n : SSet.{u} := pullback p_n toFn
    let map1 : E'.obj (op (n + 1)) ⟶ M_n :=
      pullback.lift (qcatEquivPathSpaceFst (α'.app (op (n + 1)))) stepMap (by
        dsimp only [toFn, stepMap]
        rw [← Category.assoc, pullback.lift_fst]
        exact (qcatEquivPathSpaceMap_comp_fst p_n q_n
          (α'.naturality (homOfLE (Nat.le_succ n)).op).symm).symm)
    have hfac : map1 ≫ pullback.snd p_n toFn = stepMap := pullback.lift_snd _ _ _
    -- `map2 := pullback.snd p_n toFn` is a pullback of `p_n`, hence a `QCatIsofibration`.
    have hmap2_iso : QCatIsofibration (pullback.snd p_n toFn) :=
      qcatIsofibration_pullback_snd p_n toFn (hF n)
    -- `map1` is a pullback of `qcatIsofibration_equivPathEvalPairPullback q_n (hG n)`.
    let evY := CartesianMonoidalCategory.lift
      (equivalenceIntervalEval₀ (G.obj (op n)).obj)
      (equivalenceIntervalEval₁ (G.obj (op n)).obj)
    let evX := CartesianMonoidalCategory.lift
      (equivalenceIntervalEval₀ (G.obj (op (n + 1))).obj)
      (equivalenceIntervalEval₁ (G.obj (op (n + 1))).obj)
    let pairPbMap : (ihom J).obj (G.obj (op (n + 1))).obj ⟶ pullback (q_n ⊗ₘ q_n) evY :=
      pullback.lift evX ((ihom J).map q_n)
      (by
        dsimp only [evX, evY]
        rw [← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
          ← pre_equivIntervalBoundary1_comp_ihomBoundary1Iso',
          Category.assoc, ← ihomBoundary1Iso'_hom_naturality q_n,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ (ihomBoundary1Iso' (G.obj (op n)).obj).hom)
          ((MonoidalClosed.pre
            ((SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u})).naturality q_n).symm)
    have hbot_w :
        CartesianMonoidalCategory.lift
          (pullback.fst p_n toFn ≫ α'.app (op (n + 1)))
          (pullback.snd p_n toFn ≫ pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n) ≫
          (q_n ⊗ₘ q_n) =
        (pullback.snd p_n toFn ≫
          pullback.fst (qcatEquivPathSpaceProj (α'.app (op n))) q_n ≫
          qcatEquivPathSpacePath (α'.app (op n))) ≫ evY := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [evY, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.lift_fst]
        have hlf :
            CartesianMonoidalCategory.lift
              (pullback.fst p_n toFn ≫ α'.app (op (n + 1)))
              (pullback.snd p_n toFn ≫ pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n) ≫
              CartesianMonoidalCategory.fst (G'.obj (op (n + 1))) (G.obj (op (n + 1))).obj =
            pullback.fst p_n toFn ≫ α'.app (op (n + 1)) :=
          CartesianMonoidalCategory.lift_fst _ _
        rw [← Category.assoc _ _ q_n, hlf, Category.assoc]
        have hnat : α'.app (op (n + 1)) ≫ q_n = p_n ≫ α'.app (op n) :=
          (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
        rw [hnat, ← Category.assoc, pullback.condition]
        dsimp only [toFn]
        rw [Category.assoc, Category.assoc]
        exact congrArg (pullback.snd p_n toFn ≫ ·)
          (congrArg (pullback.fst _ _ ≫ ·) (pullback.condition (f := α'.app (op n))
            (g := equivalenceIntervalEval₀ (G.obj (op n)).obj)))
      · simp only [evY, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc _ _ q_n, CartesianMonoidalCategory.lift_snd, Category.assoc]
        exact congrArg (pullback.snd p_n toFn ≫ ·)
          (pullback.condition (f := qcatEquivPathSpaceProj (α'.app (op n))) (g := q_n)).symm
    let botMap : M_n ⟶ pullback (q_n ⊗ₘ q_n) evY :=
      pullback.lift
        (CartesianMonoidalCategory.lift
          (pullback.fst p_n toFn ≫ α'.app (op (n + 1)))
          (pullback.snd p_n toFn ≫ pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n))
        (pullback.snd p_n toFn ≫
          pullback.fst (qcatEquivPathSpaceProj (α'.app (op n))) q_n ≫
          qcatEquivPathSpacePath (α'.app (op n)))
        hbot_w
    have hpb1 : IsPullback map1 (qcatEquivPathSpacePath (α'.app (op (n + 1)))) botMap pairPbMap := by
      have hs_w : ∀ s : PullbackCone botMap pairPbMap,
          (s.fst ≫ pullback.fst p_n toFn) ≫ α'.app (op (n + 1)) =
          s.snd ≫ equivalenceIntervalEval₀ (G'.obj (op (n + 1))) := fun s ↦ by
        have hbot : botMap ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
            pullback.fst p_n toFn ≫ α'.app (op (n + 1)) := by
          dsimp only [botMap]
          rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_fst]
        have hpair : pairPbMap ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
            equivalenceIntervalEval₀ (G.obj (op (n + 1))).obj := by
          dsimp only [pairPbMap, evX]
          rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_fst]
        have h1 := congrArg (· ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _) s.condition
        rw [Category.assoc, hbot, Category.assoc, hpair] at h1
        rw [Category.assoc]
        exact h1
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift
        (s.fst ≫ pullback.fst p_n toFn) s.snd (hs_w s)) ?_ ?_ ?_⟩⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [evX, Category.assoc, CartesianMonoidalCategory.lift_fst]
            rw [← Category.assoc map1, pullback.lift_fst]
            exact pullback.condition
          · simp only [evX, Category.assoc, CartesianMonoidalCategory.lift_snd]
            rw [← Category.assoc map1, pullback.lift_snd]
            exact pullback.lift_snd _ _ _
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
            ← Category.assoc map1, pullback.lift_snd, ← Category.assoc stepMap,
            pullback.lift_fst]
          exact qcatEquivPathSpaceMap_comp_path _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
      · intro s
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            apply pullback.hom_ext
            · have hE_fst :
                  (E.map (homOfLE (Nat.le_succ n)).op).hom ≫
                    pullback.fst (α'.app (op n)) (equivalenceIntervalEval₀ (G'.obj (op n))) =
                  pullback.fst (α'.app (op (n + 1))) (equivalenceIntervalEval₀ (G'.obj (op (n + 1)))) ≫
                    F'.map (homOfLE (Nat.le_succ n)).op :=
                qcatEquivPathSpaceMap_comp_fst _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
              rw [Category.assoc, hE_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
                Category.assoc]
              exact congrArg (s.fst ≫ ·) (pullback.condition (f := p_n) (g := toFn))
            · have hE_path :
                  (E.map (homOfLE (Nat.le_succ n)).op).hom ≫
                    pullback.snd (α'.app (op n)) (equivalenceIntervalEval₀ (G'.obj (op n))) =
                  pullback.snd (α'.app (op (n + 1))) (equivalenceIntervalEval₀ (G'.obj (op (n + 1)))) ≫
                    (ihom J).map (G'.map (homOfLE (Nat.le_succ n)).op) :=
                qcatEquivPathSpaceMap_comp_path _ _ (α'.naturality (homOfLE (Nat.le_succ n)).op).symm
              rw [Category.assoc, hE_path, ← Category.assoc, pullback.lift_snd]
              have h2 := congrArg (· ≫ pullback.snd _ _) s.condition
              simp only [botMap, pairPbMap, Category.assoc, pullback.lift_snd] at h2
              exact h2.symm
          · rw [Category.assoc, pullback.lift_snd]
            change (pullback.lift _ s.snd _ ≫ qcatEquivPathSpacePath (α'.app (op (n + 1)))) ≫
                equivalenceIntervalEval₁ (G.obj (op (n + 1))).obj = _
            rw [pullback.lift_snd]
            have hbot : botMap ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
                pullback.snd p_n toFn ≫
                  pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n := by
              dsimp only [botMap]
              rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]
            have hpair : pairPbMap ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
                equivalenceIntervalEval₁ (G.obj (op (n + 1))).obj := by
              dsimp only [pairPbMap, evX]
              rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]
            have h3 := congrArg (· ≫ pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _) s.condition
            rw [Category.assoc, hbot, Category.assoc, hpair] at h3
            rw [Category.assoc]
            exact h3.symm
      · intro s; exact pullback.lift_snd _ _ _
      · intro s m hm1 hm2
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          have h1 := congrArg (· ≫ pullback.fst p_n toFn) hm1
          simpa only [map1, Category.assoc, pullback.lift_fst] using h1
        · rw [pullback.lift_snd]; exact hm2
    have hmap1_iso : QCatIsofibration map1 :=
      qcatIsofibration_of_isPullback hpb1
        (qcatIsofibration_equivPathEvalPairPullback q_n (hG n))
    have hstep_iso : QCatIsofibration stepMap := by
      rw [← hfac]; exact qcatIsofibration_comp hmap1_iso hmap2_iso
    -- Show `P_n` is a quasicategory and `stepMap` is a bicategorical equivalence by 2-out-of-3.
    have hproj_n_rlp : (monomorphisms SSet.{u}).rlp (qcatEquivPathSpaceProj (α'.app (op n))) :=
      qcatEquivPathSpaceDiagramProj_app_mem_monomorphisms_rlp α'
        (fun j ↦ (F.obj j).property) (fun j ↦ (G.obj j).property) (fun j ↦ hα j.unop) (op n)
    have hproj_n1_rlp :
        (monomorphisms SSet.{u}).rlp (qcatEquivPathSpaceProj (α'.app (op (n + 1)))) :=
      qcatEquivPathSpaceDiagramProj_app_mem_monomorphisms_rlp α'
        (fun j ↦ (F.obj j).property) (fun j ↦ (G.obj j).property) (fun j ↦ hα j.unop) (op (n + 1))
    have hpbsnd_rlp : (monomorphisms SSet.{u}).rlp
        (pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n) := by
      intro A B i hi
      have : HasLiftingProperty i (qcatEquivPathSpaceProj (α'.app (op n))) := hproj_n_rlp i hi
      exact (IsPullback.of_hasPullback (qcatEquivPathSpaceProj (α'.app (op n))) q_n).hasLiftingProperty i
    have hPn_qcat : SSet.Quasicategory P_n := by
      have : SSet.Quasicategory (G.obj (op (n + 1))).obj := (G.obj (op (n + 1))).property
      have : SSet.InnerFibration (pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n) :=
        ⟨fun _ _ _ h ↦ hpbsnd_rlp _ (SSet.innerHornInclusions_le_monomorphisms _ h)⟩
      exact quasicategory_of_innerFibration_to_qcat
        (pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n)
    let PnQ : SSet.QCat.{u} := ⟨P_n, hPn_qcat⟩
    have hstep_eq :
        IsBicategoricalEquivalence
          (ObjectProperty.homMk stepMap : E.obj (op (n + 1)) ⟶ PnQ) := by
      let gPn : PnQ ⟶ G.obj (op (n + 1)) :=
        ObjectProperty.homMk (pullback.snd (qcatEquivPathSpaceProj (α'.app (op n))) q_n)
      have hcomp : (ObjectProperty.homMk stepMap : E.obj (op (n + 1)) ⟶ PnQ) ≫ gPn =
          projNT.app (op (n + 1)) := by
        apply ObjectProperty.hom_ext
        exact pullback.lift_snd _ _ _
      exact IsBicategoricalEquivalence.of_comp_right (g := gPn)
        (monoRLP_isBicategoricalEquivalence gPn hpbsnd_rlp)
        (by rw [hcomp]; exact monoRLP_isBicategoricalEquivalence _ hproj_n1_rlp)
    exact monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence
      (ObjectProperty.homMk stepMap : E.obj (op (n + 1)) ⟶ PnQ) hstep_iso hstep_eq
  -- Step D: Apply `isBicategoricalEquivalence_limit_of_trivialFibration_tower` to `fstNT` and `projNT`.
  have hlim_fst : IsBicategoricalEquivalence (qcatTowerLimitMap fstNT hE hF) :=
    isBicategoricalEquivalence_limit_of_trivialFibration_tower fstNT hE hF
      (qcatEquivPathSpaceDiagramFst_app_mem_monomorphisms_rlp α'
        (fun j ↦ (G.obj j).property) (op 0))
      hfst_step
  have hlim_proj : IsBicategoricalEquivalence (qcatTowerLimitMap projNT hE hG) :=
    isBicategoricalEquivalence_limit_of_trivialFibration_tower projNT hE hG
      (qcatEquivPathSpaceDiagramProj_app_mem_monomorphisms_rlp α'
        (fun j ↦ (F.obj j).property) (fun j ↦ (G.obj j).property) (fun j ↦ hα j.unop) (op 0))
      hproj_step
  let limSec : qcatTowerLimit F hF ⟶ qcatTowerLimit E hE :=
    qcatTowerLimitMap secNT hF hE
  have hsec_fst : limSec ≫ qcatTowerLimitMap fstNT hE hF = 𝟙 (qcatTowerLimit F hF) := by
    apply ObjectProperty.hom_ext
    apply limit.hom_ext; intro j
    change (limMap _ ≫ limMap _) ≫ limit.π _ j = 𝟙 _ ≫ limit.π _ j
    rw [Category.assoc, limMap_π, ← Category.assoc, limMap_π, Category.assoc, Category.id_comp]
    have h1 : (qcatEquivPathSpaceDiagramSec α').app j ≫
        (qcatEquivPathSpaceDiagramFst α').app j = 𝟙 _ :=
      qcatEquivPathSpaceSec_comp_fst (α'.app j)
    change limit.π F' j ≫
        ((qcatEquivPathSpaceDiagramSec α').app j ≫ (qcatEquivPathSpaceDiagramFst α').app j) =
      limit.π F' j
    rw [h1, Category.comp_id]
  have hsec_proj : limSec ≫ qcatTowerLimitMap projNT hE hG = qcatTowerLimitMap α hF hG := by
    apply ObjectProperty.hom_ext
    apply limit.hom_ext; intro j
    change (limMap _ ≫ limMap _) ≫ limit.π _ j = limMap _ ≫ limit.π _ j
    rw [Category.assoc, limMap_π, ← Category.assoc, limMap_π, Category.assoc, limMap_π]
    have h1 : (qcatEquivPathSpaceDiagramSec α').app j ≫
        (qcatEquivPathSpaceDiagramProj α').app j = α'.app j :=
      qcatEquivPathSpaceSec_comp_proj (α'.app j)
    change limit.π F' j ≫
        ((qcatEquivPathSpaceDiagramSec α').app j ≫ (qcatEquivPathSpaceDiagramProj α').app j) =
      limit.π F' j ≫ α'.app j
    rw [h1]
  have hlim_sec : IsBicategoricalEquivalence limSec :=
    IsBicategoricalEquivalence.of_comp_right hlim_fst
      (by rw [hsec_fst]; exact isBicategoricalEquivalence_id (qcatTowerLimit F hF))
  rw [← hsec_proj]
  exact hlim_sec.comp hlim_proj

/-- **Unconditional Bisimplicial Diagonal `W`-Localization Theorem**:
If `φ : X ⟶ Y` is a morphism of bisimplicial sets over a fixed marked base `(A, WA)` whose level
`n` map `φ_n : X_n ⟶ Y_n` is a `W`-localization equivalence for every `n : ℕ`, then the diagonal
map `bisimplicialDiagonalMap φ : diag(X) ⟶ diag(Y)` is a `W`-localization equivalence. -/
theorem bisimplicialDiagonalMap_isWLocalizationEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (φ : X ⟶ Y) (hpφ : φ ≫ pY = pX) (Q : SSet.QCat.{u})
    (hlevel : ∀ n : ℕ,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking WA (pX.app (op ⦋n⦌)))
          (WY := pullbackEdgeMarking WA (pY.app (op ⦋n⦌)))
          (φ.app (op ⦋n⦌))
          (fun e he ↦ by
            change WA.marked ((φ.app (op ⦋n⦌) ≫ pY.app (op ⦋n⦌)).app (op ⦋1⦌) e)
            rw [← NatTrans.comp_app, hpφ]; exact he) Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking Y A WA pY)
        (bisimplicialDiagonalMap φ)
        (fun e he ↦ by
          change WA.marked
            ((bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap φ ≫ bisimplicialDiagonalMap pY =
              bisimplicialDiagonalMap pX := by
            rw [← hpφ]; ext Δ x; rfl
          rw [hmap]; exact he) Q) :=
  bisimplicialDiagonalMap_isWLocalizationEquivalence_of_qcatTowerEquiv
    qcatIsofibrationTowerEquivHypothesis.{u} WA pX pY φ hpφ Q hlevel

open MetrizableBoundedComplexes in
/-- **Unconditional DG Path Diagonal Inclusion `W`-Localization Theorem**:
The canonical inclusion `dgPathSimpDiagonalIncl K : nerve (Under K) ⟶ dgPathSimpDiagonal K`
induces a bicategorical equivalence on `W_K`-inverting functors into any quasicategory
`Q : SSet.QCat.{1}`. -/
theorem dgPathSimpDiagonalIncl_isWLocalizationEquivalence
    (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := underCategoryEdgeMarking K)
        (WY := dgPathSimpDiagonalMarking K)
        (dgPathSimpDiagonalIncl K)
        (dgPathSimpDiagonalIncl_preservesMarking K) Q) :=
  dgPathSimpDiagonalIncl_isWLocalizationEquivalence_of_qcatTowerEquiv
    qcatIsofibrationTowerEquivHypothesis.{1} K Q

end UnconditionalTowerEquivAndUnderSliceBridge

/-! ## Section 3B: Ordinary under-slice wiring and fiberwise comparison reduction -/

section FiberwiseUnderSliceComparison

open MetrizableBoundedComplexes

/-- Canonical isomorphism `dgOrdinaryUnderSlice K ⟶ nerve (Under K)` instantiated from
`underSliceNerveIso ComplexCategory K`. -/
def dgOrdinaryUnderSliceToUnderNerve (K : ComplexCategory) :
    dgOrdinaryUnderSlice K ⟶ CategoryTheory.nerve (Under K) :=
  (underSliceNerveIso.{1, 0} ComplexCategory K).hom

/-- `dgOrdinaryUnderSliceToUnderNerve K` preserves the pulled-back chain-homotopy-equivalence
edge markings. -/
lemma dgOrdinaryUnderSliceToUnderNerve_preservesMarking (K : ComplexCategory) :
    ∀ e : (dgOrdinaryUnderSlice K) _⦋1⦌,
      (dgOrdinaryUnderSliceMarking K).marked e →
        (underCategoryEdgeMarking K).marked
          ((dgOrdinaryUnderSliceToUnderNerve K).app (op ⦋1⦌) e) := by
  intro e he
  change chainHomotopyEquivalenceEdgeMarking.marked
    ((CategoryTheory.nerveMap (Under.forget K)).app (op ⦋1⦌)
      ((underSliceNerveIso.{1, 0} ComplexCategory K).hom.app (op ⦋1⦌) e))
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceNerveIso_hom_comp_forget.{1, 0} ComplexCategory K) (op ⦋1⦌)) e
  simpa [NatTrans.comp_app] using (hcomp.symm ▸ he)

/-- **Unconditional Ordinary Under-Slice Nerve Equivalence**:
`dgOrdinaryUnderSliceToUnderNerve K : dgOrdinaryUnderSlice K ⟶ nerve (Under K)` induces a
bicategorical equivalence on `W_K`-inverting functor quasicategories. -/
theorem dgOrdinaryUnderSliceToUnderNerve_isWLocalizationEquivalence
    (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := dgOrdinaryUnderSliceMarking K)
        (WY := underCategoryEdgeMarking K)
        (dgOrdinaryUnderSliceToUnderNerve K)
        (dgOrdinaryUnderSliceToUnderNerve_preservesMarking K) Q) :=
  underSliceNerveIso_hom_isWLocalizationEquivalence.{1, 0} ComplexCategory K
    chainHomotopyEquivalenceEdgeMarking Q

/-- **Unconditional Reduction of `dgPathUnderSliceComparison` to the Fiberwise Map `Φ`**:
Discharging both `QCatIsofibrationTowerEquivHypothesis.{1}` (Section 3A) and the ordinary
under-slice isomorphism `ι = dgOrdinaryUnderSliceToUnderNerve K`, the metrizable DG path
under-slice comparison `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence
as soon as a marking-preserving fiberwise comparison
`Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K` fits into
`dgPathUnderSliceComparison K = dgOrdinaryUnderSliceToUnderNerve K ≫ dgPathSimpDiagonalIncl K ≫ Φ`
and induces a bicategorical equivalence on `W_K`-inverting functor quasicategories. -/
theorem dgPathUnderSliceComparison_isWLocalizationEquivalence_of_fiberwiseComparison
    (K : ComplexCategory) (Q : SSet.QCat.{1})
    (Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K)
    (hΦm : ∀ e : (dgPathSimpDiagonal K) _⦋1⦌,
      (dgPathSimpDiagonalMarking K).marked e →
        (dgPathUnderSlicePullbackMarking K).marked (Φ.app (op ⦋1⦌) e))
    (hfac : dgPathUnderSliceComparison K =
      dgOrdinaryUnderSliceToUnderNerve K ≫ dgPathSimpDiagonalIncl K ≫ Φ)
    (hΦ_eq : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking Φ hΦm Q)) :
    IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q) :=
  dgPathUnderSliceComparison_isWLocalizationEquivalence_of_qcatTowerEquiv
    qcatIsofibrationTowerEquivHypothesis.{1} K Q
    (dgOrdinaryUnderSliceToUnderNerve K)
    (dgOrdinaryUnderSliceToUnderNerve_preservesMarking K)
    Φ hΦm hfac
    (dgOrdinaryUnderSliceToUnderNerve_isWLocalizationEquivalence K Q)
    hΦ_eq

end FiberwiseUnderSliceComparison

end LeanLCAExactChallenge.Infinity
