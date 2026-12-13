/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofFactorization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCommaExtensions

/-!
# Full Subcomplex Localization Equivalences and Unconditional Gap 1 `hIncl` Closure

This module establishes general quasicategory localization theorems for essentially surjective
full subcomplex inclusions and for left- and right-fibration submarking saturation, and uses
them to unconditionally discharge the first-stage inclusion obligation **`hIncl`** in Gap 1
(for both the under-slice `underSliceLeftRoofInclOfLe` and the dual over-slice
`overSliceRightRoofInclOfLe`, including the direct-DG instantiation).

Main contents:
1. **Section 1 (`FullSubcomplexLocalization`)**:
   - `fullSubQCatIncl_isBicategoricalEquivalence_of_essSurj` and
     `fullSubQCatIncl_isBicategoricalEquivalence_of_vertex_iso`: any full subcomplex inclusion
     `fullSubQCatIncl B P : fullSubQCat B P ⟶ B` whose image meets every isomorphism class in
     `ho(B)` is an `IsBicategoricalEquivalence`.
   - `fullSubQCatIncl_isWLocalizationEquivalence_of_essSurj`,
     `fullSubQCatIncl_isWLocalizationEquivalence_of_vertex_iso`, and
     `fullSubQCatIncl_isWLocalizationEquivalence_of_submarking`: upgrading an essentially
     surjective full subcomplex inclusion to an `IsWLocalizationEquivalence` for pulled-back
     markings (and saturated submarkings).
2. **Section 2 (`FibrationArrowIsoSubmarking`)**:
   - `leftFibration_inverts_of_arrowIso_surj` and `rightFibration_inverts_of_arrowIso_surj`:
     for any `LeftFibration` or `RightFibration` `p : E ⟶ A.obj` over a quasicategory `A` and
     edge markings `W₁ ≤ W₂` on `A.obj` such that every `W₂`-marked edge is arrow-isomorphic
     in `ho(A)` to a `W₁`-marked edge, every functor `E ⟶ Q` inverting `p⁻¹ W₁` automatically
     inverts `p⁻¹ W₂`.
   - `edgeSourceFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj` and
     `edgeTargetFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj`.
3. **Section 3 (`RoofInclusionLocalization`)**:
   - Dual over-slice monotonicity inclusion `leftRoofInclOfLe`, `overSliceRightRoofInclOfLe`,
     `overSliceRightRoofInclOfLe_comp_leftEval`, `overSliceRightRoofInclOfLe_preservesMarking`,
     and `overSliceRightRoofToLeftPullback_factor_saturated`.
   - `underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj` and
     `overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj`.
4. **Section 4 (`DirectDGInclusionClosure`)**:
   - `directDG_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence` and
     `directDG_overSliceRightRoofInclOfLe_isWLocalizationEquivalence`: unconditional direct-DG
     closure of `hIncl` via `saturatedEdgeMarking_directDG_exists_marked_arrowIso`.
   - `directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof`: eliminates the
     `hIncl` hypothesis from
     `directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace FullSubcomplexLocalization

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open scoped MonoidalCategory MonoidalClosed Classical

local instance fslQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance fslPullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance fslPushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-! ## Section 1: General Full Subcomplex Equivalence & Localization -/

section FullSubcomplexLocalization

/-- Any full subcomplex inclusion `fullSubQCatIncl B P : fullSubQCat B P ⟶ B` that is
essentially surjective on homotopy categories is a bicategorical equivalence. -/
theorem fullSubQCatIncl_isBicategoricalEquivalence_of_essSurj
    (B : SSet.QCat.{u}) (P : B.obj _⦋0⦌ → Prop)
    (hEss : (SSet.hoFunctor.map (fullSubQCatIncl B P).hom).toFunctor.EssSurj) :
    IsBicategoricalEquivalence (fullSubQCatIncl B P) :=
  endpointFiberRecognition (fullSubQCatIncl B P) hEss
    (fullSubQCat_endpointFiber_isBicategoricalEquivalence B P)

/-- Any full subcomplex inclusion `fullSubQCatIncl B P : fullSubQCat B P ⟶ B` such that every
vertex of `B` is isomorphic in `ho(B)` to a vertex satisfying `P` is a bicategorical
equivalence. -/
theorem fullSubQCatIncl_isBicategoricalEquivalence_of_vertex_iso
    (B : SSet.QCat.{u}) (P : B.obj _⦋0⦌ → Prop)
    (hSurj : ∀ b : B.obj _⦋0⦌, ∃ a : B.obj _⦋0⦌, P a ∧
      Nonempty (homotopyObject b ≅ homotopyObject a)) :
    IsBicategoricalEquivalence (fullSubQCatIncl B P) := by
  refine fullSubQCatIncl_isBicategoricalEquivalence_of_essSurj B P ?_
  refine hoFunctorMap_essSurj_of_inEssentialImage (fullSubQCatIncl B P) fun b ↦ ?_
  obtain ⟨a, ha, ⟨iso⟩⟩ := hSurj b
  let aSub : (fullSubQCat B P).obj _⦋0⦌ :=
    ⟨a, (mem_fullSubcomplexOnVertices_zero_iff B.obj P a).2 ha⟩
  obtain ⟨eT, heT⟩ := homotopyCategory_homMk_surjective_of_quasicategory iso.symm.hom
  refine ⟨aSub, SSet.Edge.ofTruncated eT, ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk eT)
  rw [heT]
  exact iso.isIso_inv

/-- If `fullSubQCatIncl B P : fullSubQCat B P ⟶ B` is essentially surjective on `ho(B)` and
`W_B` is a 2-of-3 edge marking on `B` containing all equivalences, then `fullSubQCatIncl B P`
is an `IsWLocalizationEquivalence` from the pulled-back marking to `W_B`. -/
theorem fullSubQCatIncl_isWLocalizationEquivalence_of_essSurj
    (B : SSet.QCat.{u}) (P : B.obj _⦋0⦌ → Prop)
    (hEss : (SSet.hoFunctor.map (fullSubQCatIncl B P).hom).toFunctor.EssSurj)
    (W_B : EdgeMarking B.obj)
    (hW_eqv : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W_B.marked e)
    (hW_23 : EdgeMarkingHasTwoOfThree W_B) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong (fullSubQCatIncl B P).hom W_B)
      W_B
      (fullSubQCatIncl B P).hom
      (fun _ he ↦ he) := by
  have hEqv : IsBicategoricalEquivalence (fullSubQCatIncl B P) :=
    fullSubQCatIncl_isBicategoricalEquivalence_of_essSurj B P hEss
  have hLoc := isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_replete
    (X := fullSubQCat B P) (Y := B) (A := B)
    (fullSubQCatIncl B P) hEqv
    (fullSubQCatIncl B P).hom (𝟙 B.obj) (Category.comp_id _)
    W_B hW_eqv hW_23
  exact hLoc

/-- Vertex-isomorphism form of `fullSubQCatIncl_isWLocalizationEquivalence_of_essSurj`. -/
theorem fullSubQCatIncl_isWLocalizationEquivalence_of_vertex_iso
    (B : SSet.QCat.{u}) (P : B.obj _⦋0⦌ → Prop)
    (hSurj : ∀ b : B.obj _⦋0⦌, ∃ a : B.obj _⦋0⦌, P a ∧
      Nonempty (homotopyObject b ≅ homotopyObject a))
    (W_B : EdgeMarking B.obj)
    (hW_eqv : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W_B.marked e)
    (hW_23 : EdgeMarkingHasTwoOfThree W_B) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong (fullSubQCatIncl B P).hom W_B)
      W_B
      (fullSubQCatIncl B P).hom
      (fun _ he ↦ he) := by
  refine fullSubQCatIncl_isWLocalizationEquivalence_of_essSurj B P ?_ W_B hW_eqv hW_23
  refine hoFunctorMap_essSurj_of_inEssentialImage (fullSubQCatIncl B P) fun b ↦ ?_
  obtain ⟨a, ha, ⟨iso⟩⟩ := hSurj b
  let aSub : (fullSubQCat B P).obj _⦋0⦌ :=
    ⟨a, (mem_fullSubcomplexOnVertices_zero_iff B.obj P a).2 ha⟩
  obtain ⟨eT, heT⟩ := homotopyCategory_homMk_surjective_of_quasicategory iso.symm.hom
  refine ⟨aSub, SSet.Edge.ofTruncated eT, ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk eT)
  rw [heT]
  exact iso.isIso_inv

/-- Submarking descent for an essentially surjective full subcomplex inclusion: if `W_A` is a
submarking of `pullbackEdgeMarkingAlong (fullSubQCatIncl B P).hom W_B` such that every functor
`fullSubQCat B P ⟶ Q` inverting `W_A` already inverts the pulled-back marking, then
`fullSubQCatIncl B P : (fullSubQCat B P, W_A) ⟶ (B, W_B)` is an `IsWLocalizationEquivalence`. -/
theorem fullSubQCatIncl_isWLocalizationEquivalence_of_submarking
    (B : SSet.QCat.{u}) (P : B.obj _⦋0⦌ → Prop)
    (hEss : (SSet.hoFunctor.map (fullSubQCatIncl B P).hom).toFunctor.EssSurj)
    (W_A : EdgeMarking (fullSubQCat B P).obj)
    (W_B : EdgeMarking B.obj)
    (hPres : ∀ e : (fullSubQCat B P).obj _⦋1⦌,
      W_A.marked e → W_B.marked ((fullSubQCatIncl B P).hom.app (op ⦋1⦌) e))
    (hW_eqv : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W_B.marked e)
    (hW_23 : EdgeMarkingHasTwoOfThree W_B)
    (hSat : ∀ (Q : SSet.QCat.{u}) (v : ((ihom (fullSubQCat B P).obj).obj Q.obj) _⦋0⦌),
      (∀ e : (fullSubQCat B P).obj _⦋1⦌, W_A.marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map
          (internalHomVertexMap (fullSubQCat B P).obj Q.obj v))) →
      ∀ e : (fullSubQCat B P).obj _⦋1⦌,
        (pullbackEdgeMarkingAlong (fullSubQCatIncl B P).hom W_B).marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map
          (internalHomVertexMap (fullSubQCat B P).obj Q.obj v))) :
    IsWLocalizationEquivalence W_A W_B (fullSubQCatIncl B P).hom hPres := by
  have hId := isWLocalizationEquivalence_id_of_submarking_inverts
    W_A (pullbackEdgeMarkingAlong (fullSubQCatIncl B P).hom W_B) hPres hSat
  have hIncl := fullSubQCatIncl_isWLocalizationEquivalence_of_essSurj B P hEss W_B hW_eqv hW_23
  have hComp := isWLocalizationEquivalence_comp _ _ hId hIncl
  intro Q
  have hEq : 𝟙 (fullSubQCat B P).obj ≫ (fullSubQCatIncl B P).hom = (fullSubQCatIncl B P).hom :=
    Category.id_comp _
  have := hComp Q
  simpa [hEq] using this

end FullSubcomplexLocalization

/-! ## Section 2: Left-Fibration & Right-Fibration Arrow-Iso Submarking Saturation -/

section FibrationArrowIsoSubmarking

private lemma edgeIsEquivalence_of_edge_eq_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he' : EdgeIsEquivalence e') (h : e.edge = e'.edge) :
    EdgeIsEquivalence e := by
  have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
  have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
  subst hx hy
  have heq : e = e' := SSet.Edge.ext h
  rw [heq]
  exact he'

private lemma arrowMk_edgeHomotopyClass_of_edge_eq_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge x' y')
    (h : e.edge = e'.edge) :
    Arrow.mk (edgeHomotopyClass e) = Arrow.mk (edgeHomotopyClass e') := by
  have hx : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  have hy : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  subst hx hy
  have heq : e = e' := SSet.Edge.ext h
  rw [heq]

private lemma yonedaEquiv_delta_comp_local {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  change X.map (SimplexCategory.δ i).op
    (f.app (op ⦋n + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  rw [← NatTrans.naturality_apply f (SimplexCategory.δ i).op]
  rfl

private lemma compStruct_hom_eq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y z : Q _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (σ : (Δ[2] : SSet.{u}) ⟶ Q)
    (hd₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge)
    (hd₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge)
    (hd₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm h.edge) :
    edgeHomotopyClass f ≫ edgeHomotopyClass g = edgeHomotopyClass h := by
  let cs : SSet.Edge.CompStruct f g h :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := by
        change Q.δ 2 (SSet.yonedaEquiv σ) = f.edge
        rw [yonedaEquiv_delta_comp_local, hd₂, Equiv.apply_symm_apply]
      d₀ := by
        change Q.δ 0 (SSet.yonedaEquiv σ) = g.edge
        rw [yonedaEquiv_delta_comp_local, hd₀, Equiv.apply_symm_apply]
      d₁ := by
        change Q.δ 1 (SSet.yonedaEquiv σ) = h.edge
        rw [yonedaEquiv_delta_comp_local, hd₁, Equiv.apply_symm_apply] }
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated

/-- Given an arrow isomorphism `Arrow.mk (edgeHomotopyClass e) ≅ Arrow.mk (edgeHomotopyClass e')`
in `ho(A)`, extract equivalence edges `β₁ : y₁ ⟶ y₁'`, `β₂ : y₂ ⟶ y₂'`, a diagonal edge
`d : y₁ ⟶ y₂'`, and two 2-simplices witnessing `e ∘ β₂ ~ d` and `β₁ ∘ e' ~ d`. -/
private lemma arrowIso_square_data {A : SSet.QCat.{u}}
    {y₁ y₂ y₁' y₂' : A.obj _⦋0⦌}
    (e : SSet.Edge y₁ y₂) (e' : SSet.Edge y₁' y₂')
    (hIso : Arrow.mk (edgeHomotopyClass e) ≅ Arrow.mk (edgeHomotopyClass e')) :
    ∃ (β₁ : SSet.Edge y₁ y₁') (β₂ : SSet.Edge y₂ y₂') (d : SSet.Edge y₁ y₂')
      (σ_hi σ_lo : (Δ[2] : SSet.{u}) ⟶ A.obj),
      EdgeIsEquivalence β₁ ∧ EdgeIsEquivalence β₂ ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_hi = SSet.yonedaEquiv.symm e.edge ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_hi = SSet.yonedaEquiv.symm β₂.edge ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_hi = SSet.yonedaEquiv.symm d.edge ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_lo = SSet.yonedaEquiv.symm β₁.edge ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_lo = SSet.yonedaEquiv.symm e'.edge ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_lo = SSet.yonedaEquiv.symm d.edge := by
  let isoL : homotopyObject y₁ ≅ homotopyObject y₁' := Arrow.leftFunc.mapIso hIso
  let isoR : homotopyObject y₂ ≅ homotopyObject y₂' := Arrow.rightFunc.mapIso hIso
  have hcomm : edgeHomotopyClass e ≫ isoR.hom = isoL.hom ≫ edgeHomotopyClass e' :=
    hIso.hom.w.symm
  obtain ⟨β₁T, hβ₁T⟩ := homotopyCategory_homMk_surjective_of_quasicategory isoL.hom
  obtain ⟨β₂T, hβ₂T⟩ := homotopyCategory_homMk_surjective_of_quasicategory isoR.hom
  obtain ⟨dT, hdT⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e ≫ isoR.hom)
  let β₁ : SSet.Edge y₁ y₁' := SSet.Edge.ofTruncated β₁T
  let β₂ : SSet.Edge y₂ y₂' := SSet.Edge.ofTruncated β₂T
  let d : SSet.Edge y₁ y₂' := SSet.Edge.ofTruncated dT
  have hβ₁Eq : EdgeIsEquivalence β₁ := by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk β₁T)
    rw [hβ₁T]; exact isoL.isIso_hom
  have hβ₂Eq : EdgeIsEquivalence β₂ := by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk β₂T)
    rw [hβ₂T]; exact isoR.isIso_hom
  have hhi : edgeHomotopyClass d = edgeHomotopyClass e ≫ edgeHomotopyClass β₂ := by
    change SSet.Truncated.HomotopyCategory.homMk dT =
      edgeHomotopyClass e ≫ SSet.Truncated.HomotopyCategory.homMk β₂T
    rw [hdT, hβ₂T]
  have hlo : edgeHomotopyClass d = edgeHomotopyClass β₁ ≫ edgeHomotopyClass e' := by
    change SSet.Truncated.HomotopyCategory.homMk dT =
      SSet.Truncated.HomotopyCategory.homMk β₁T ≫ edgeHomotopyClass e'
    rw [hdT, hβ₁T, hcomm]
  let cs_hi := compStructOfHomotopyCompEq e β₂ d hhi.symm
  let cs_lo := compStructOfHomotopyCompEq β₁ e' d hlo.symm
  refine ⟨β₁, β₂, d, SSet.yonedaEquiv.symm cs_hi.simplex, SSet.yonedaEquiv.symm cs_lo.simplex,
    hβ₁Eq, hβ₂Eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_hi.d₂
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_hi.d₀
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_hi.d₁
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_lo.d₂
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_lo.d₀
  · apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cs_lo.d₁

/-- Map-level relative lifting of an inner `2`-horn `Λ[2, 1] → Δ[2]` for a `RightFibration`. -/
private lemma rightFibration_liftHorn₂₁
    {X Y : SSet.{u}} (p : X ⟶ Y) [RightFibration p]
    (f₀₁ f₁₂ : (Δ[1] : SSet.{u}) ⟶ X)
    (hcompat : SSet.stdSimplex.δ 0 ≫ f₀₁ = SSet.stdSimplex.δ 1 ≫ f₁₂)
    (b : (Δ[2] : SSet.{u}) ⟶ Y)
    (hb₀₁ : f₀₁ ≫ p = SSet.stdSimplex.δ 2 ≫ b)
    (hb₁₂ : f₁₂ ≫ p = SSet.stdSimplex.δ 0 ≫ b) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      SSet.stdSimplex.δ 2 ≫ σ = f₀₁ ∧
      SSet.stdSimplex.δ 0 ≫ σ = f₁₂ ∧ σ ≫ p = b := by
  let h : (Λ[2, 1] : SSet.{u}) ⟶ X :=
    SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat
  have hsquare : h ≫ p = (SSet.horn 2 (1 : Fin 3)).ι ≫ b := by
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, hb₀₁]
      rfl
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, hb₁₂]
      rfl
  let sq : CommSq h (SSet.horn 2 (1 : Fin 3)).ι p b := ⟨hsquare⟩
  have : HasLiftingProperty (SSet.horn 2 (1 : Fin 3)).ι p :=
    RightFibration.hasLiftingProperty p (by simp)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · calc
      SSet.stdSimplex.δ 2 ≫ sq.lift =
          SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι ≫ sq.lift := rfl
      _ = SSet.horn₂₁.ι₀₁ ≫ h := by rw [sq.fac_left]
      _ = f₀₁ := SSet.horn₂₁.isPushout.inl_desc _ _ _
  · calc
      SSet.stdSimplex.δ 0 ≫ sq.lift =
          SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι ≫ sq.lift := rfl
      _ = SSet.horn₂₁.ι₁₂ ≫ h := by rw [sq.fac_left]
      _ = f₁₂ := SSet.horn₂₁.isPushout.inr_desc _ _ _

/-- **Left-fibration arrow-isomorphism submarking saturation**:
for any `LeftFibration p : E ⟶ A.obj` over a quasicategory `A` and markings `W₁ ≤ W₂` on `A.obj`
such that every `W₂`-marked edge is arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, any
functor `F : E ⟶ Q` into a quasicategory `Q` that inverts `p⁻¹ W₁` already inverts `p⁻¹ W₂`. -/
theorem leftFibration_inverts_of_arrowIso_surj
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [LeftFibration p]
    (W₁ W₂ : EdgeMarking A.obj)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (Q : SSet.QCat.{u}) (F : E ⟶ Q.obj)
    (hF : ∀ α : E _⦋1⦌, (pullbackEdgeMarkingAlong p W₁).marked α →
      EdgeIsEquivalence ((SSet.Edge.mk' α).map F)) :
    ∀ α : E _⦋1⦌, (pullbackEdgeMarkingAlong p W₂).marked α →
      EdgeIsEquivalence ((SSet.Edge.mk' α).map F) := by
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  intro α hα
  let αEdge : SSet.Edge (E.δ 1 α) (E.δ 0 α) := SSet.Edge.mk' α
  let e : SSet.Edge (p.app (op ⦋0⦌) (E.δ 1 α)) (p.app (op ⦋0⦌) (E.δ 0 α)) := αEdge.map p
  obtain ⟨e'Raw, he'W₁, ⟨hIsoRaw⟩⟩ := hSurj (p.app (op ⦋1⦌) α) hα
  let e' : SSet.Edge (A.obj.δ 1 e'Raw) (A.obj.δ 0 e'Raw) := SSet.Edge.mk' e'Raw
  have hArrEq : Arrow.mk (edgeHomotopyClass e) =
      Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' (p.app (op ⦋1⦌) α))) :=
    arrowMk_edgeHomotopyClass_of_edge_eq_local e (SSet.Edge.mk' (p.app (op ⦋1⦌) α)) rfl
  have hIso : Arrow.mk (edgeHomotopyClass e) ≅ Arrow.mk (edgeHomotopyClass e') :=
    eqToIso hArrEq ≪≫ hIsoRaw
  obtain ⟨β₁, β₂, d, σ_hi, σ_lo, hβ₁Eq, hβ₂Eq,
    hhi2, hhi0, hhi1, hlo2, hlo0, hlo1⟩ := arrowIso_square_data e e' hIso
  -- Step 1: Lift `β₂` from `E.δ 0 α` along the left fibration `p`.
  obtain ⟨β₂Raw, hβ₂Src, hβ₂Map⟩ := LeftFibration.exists_edge_lift_source p (E.δ 0 α) β₂
  let β₂Lift : SSet.Edge (E.δ 0 α) (E.δ 0 β₂Raw) := SSet.Edge.mk β₂Raw hβ₂Src rfl
  have hβ₂LiftEq : EdgeIsEquivalence β₂Lift :=
    LeftFibration.edgeIsEquivalence_of_map p β₂Lift
      (edgeIsEquivalence_of_edge_eq_local hβ₂Eq hβ₂Map)
  -- Step 2: Lift `σ_hi` (inner 2-horn `Λ[2, 1]` on `α` and `β₂Lift`) along `p`.
  have hcompat_hi : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm αEdge.edge =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm β₂Lift.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, ← yonedaEquiv_delta_comp_local,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hβ₂Src.symm
  have hb01_hi : SSet.yonedaEquiv.symm αEdge.edge ≫ p = SSet.stdSimplex.δ 2 ≫ σ_hi := by
    rw [hhi2]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hb12_hi : SSet.yonedaEquiv.symm β₂Lift.edge ≫ p = SSet.stdSimplex.δ 0 ≫ σ_hi := by
    rw [hhi0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hβ₂Map
  obtain ⟨σHiLift, hσHi2, hσHi0, hσHiP⟩ :=
    LeftFibration.liftHorn₂₁ p (SSet.yonedaEquiv.symm αEdge.edge)
      (SSet.yonedaEquiv.symm β₂Lift.edge) hcompat_hi σ_hi hb01_hi hb12_hi
  let dLiftRaw : E _⦋1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ σHiLift)
  have hdLiftSrc : E.δ 1 dLiftRaw = E.δ 1 α := by
    calc E.δ 1 dLiftRaw
        = E.δ 1 (E.δ 1 (SSet.yonedaEquiv σHiLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 1 σHiLift).symm
      _ = E.δ 1 (E.δ 2 (SSet.yonedaEquiv σHiLift)) :=
            (E.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by simp) _).symm
      _ = E.δ 1 α := by
            rw [yonedaEquiv_delta_comp_local, hσHi2, Equiv.apply_symm_apply]; rfl
  have hdLiftTgt : E.δ 0 dLiftRaw = E.δ 0 β₂Raw := by
    calc E.δ 0 dLiftRaw
        = E.δ 0 (E.δ 1 (SSet.yonedaEquiv σHiLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 1 σHiLift).symm
      _ = E.δ 0 (E.δ 0 (SSet.yonedaEquiv σHiLift)) :=
            E.δ_comp_δ_apply (le_refl (0 : Fin 2)) _
      _ = E.δ 0 β₂Raw := by
            rw [yonedaEquiv_delta_comp_local, hσHi0, Equiv.apply_symm_apply]; rfl
  let dLift : SSet.Edge (E.δ 1 α) (E.δ 0 β₂Raw) := SSet.Edge.mk dLiftRaw hdLiftSrc hdLiftTgt
  -- Step 3: Lift `β₁` from `E.δ 1 α` along `p`.
  obtain ⟨β₁Raw, hβ₁Src, hβ₁Map⟩ := LeftFibration.exists_edge_lift_source p (E.δ 1 α) β₁
  let β₁Lift : SSet.Edge (E.δ 1 α) (E.δ 0 β₁Raw) := SSet.Edge.mk β₁Raw hβ₁Src rfl
  have hβ₁LiftEq : EdgeIsEquivalence β₁Lift :=
    LeftFibration.edgeIsEquivalence_of_map p β₁Lift
      (edgeIsEquivalence_of_edge_eq_local hβ₁Eq hβ₁Map)
  -- Step 4: Lift `σ_lo` (left outer 2-horn `Λ[2, 0]` on `β₁Lift` and `dLift`) along `p`.
  have hcompat_lo : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm β₁Lift.edge =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm dLift.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, ← yonedaEquiv_delta_comp_local,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hβ₁Src.trans hdLiftSrc.symm
  have hb01_lo : SSet.yonedaEquiv.symm β₁Lift.edge ≫ p = SSet.stdSimplex.δ 2 ≫ σ_lo := by
    rw [hlo2]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hβ₁Map
  have hb02_lo : SSet.yonedaEquiv.symm dLift.edge ≫ p = SSet.stdSimplex.δ 1 ≫ σ_lo := by
    rw [hlo1, ← hhi1, ← hσHiP, ← Category.assoc]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ σHiLift)) ≫ p = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨σLoLift, hσLo2, hσLo1, hσLoP⟩ :=
    LeftFibration.liftHorn₂₀ p (SSet.yonedaEquiv.symm β₁Lift.edge)
      (SSet.yonedaEquiv.symm dLift.edge) hcompat_lo σ_lo hb01_lo hb02_lo
  let α'Raw : E _⦋1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ σLoLift)
  have hα'Src : E.δ 1 α'Raw = E.δ 0 β₁Raw := by
    calc E.δ 1 α'Raw
        = E.δ 1 (E.δ 0 (SSet.yonedaEquiv σLoLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 0 σLoLift).symm
      _ = E.δ 0 (E.δ 2 (SSet.yonedaEquiv σLoLift)) :=
            (E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by simp) _).symm
      _ = E.δ 0 β₁Raw := by
            rw [yonedaEquiv_delta_comp_local, hσLo2, Equiv.apply_symm_apply]; rfl
  have hα'Tgt : E.δ 0 α'Raw = E.δ 0 β₂Raw := by
    calc E.δ 0 α'Raw
        = E.δ 0 (E.δ 0 (SSet.yonedaEquiv σLoLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 0 σLoLift).symm
      _ = E.δ 0 (E.δ 1 (SSet.yonedaEquiv σLoLift)) :=
            (E.δ_comp_δ_apply (le_refl (0 : Fin 2)) _).symm
      _ = E.δ 0 β₂Raw := by
            rw [yonedaEquiv_delta_comp_local, hσLo1, Equiv.apply_symm_apply]
            exact hdLiftTgt
  let α' : SSet.Edge (E.δ 0 β₁Raw) (E.δ 0 β₂Raw) := SSet.Edge.mk α'Raw hα'Src hα'Tgt
  have hα'Map : p.app (op ⦋1⦌) α'Raw = e'Raw := by
    have h1 : SSet.yonedaEquiv.symm α'Raw ≫ p = SSet.yonedaEquiv.symm e'Raw := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ σLoLift)) ≫ p = _
      rw [Equiv.symm_apply_apply, Category.assoc, hσLoP, hlo0]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact h2
  have hα'W₁ : (pullbackEdgeMarkingAlong p W₁).marked α'Raw := by
    change W₁.marked (p.app (op ⦋1⦌) α'Raw)
    rw [hα'Map]; exact he'W₁
  have hFα' : EdgeIsEquivalence (α'.map F) :=
    edgeIsEquivalence_of_edge_eq_local (hF α'Raw hα'W₁) rfl
  have hFβ₁ : EdgeIsEquivalence (β₁Lift.map F) := hβ₁LiftEq.map F
  have hFβ₂ : EdgeIsEquivalence (β₂Lift.map F) := hβ₂LiftEq.map F
  have hEqHi : edgeHomotopyClass (αEdge.map F) ≫ edgeHomotopyClass (β₂Lift.map F) =
      edgeHomotopyClass (dLift.map F) :=
    compStruct_hom_eq (σHiLift ≫ F)
      (by rw [← Category.assoc, hσHi2]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by rw [← Category.assoc, hσHi0]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by apply SSet.yonedaEquiv.injective
          rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hEqLo : edgeHomotopyClass (β₁Lift.map F) ≫ edgeHomotopyClass (α'.map F) =
      edgeHomotopyClass (dLift.map F) :=
    compStruct_hom_eq (σLoLift ≫ F)
      (by rw [← Category.assoc, hσLo2]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by apply SSet.yonedaEquiv.injective
          rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by rw [← Category.assoc, hσLo1]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
  have : IsIso (edgeHomotopyClass (β₁Lift.map F)) := hFβ₁
  have : IsIso (edgeHomotopyClass (β₂Lift.map F)) := hFβ₂
  have : IsIso (edgeHomotopyClass (α'.map F)) := hFα'
  have hEq : edgeHomotopyClass (αEdge.map F) =
      edgeHomotopyClass (β₁Lift.map F) ≫ edgeHomotopyClass (α'.map F) ≫
        inv (edgeHomotopyClass (β₂Lift.map F)) := by
    rw [← Category.assoc, hEqLo, ← hEqHi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change IsIso (edgeHomotopyClass (αEdge.map F))
  rw [hEq]
  infer_instance

/-- **Right-fibration arrow-isomorphism submarking saturation** (exact dual of
`leftFibration_inverts_of_arrowIso_surj`): for any `RightFibration p : E ⟶ A.obj` over a
quasicategory `A` and markings `W₁ ≤ W₂` on `A.obj` such that every `W₂`-marked edge is
arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, any functor `F : E ⟶ Q` into a quasicategory
`Q` that inverts `p⁻¹ W₁` already inverts `p⁻¹ W₂`. -/
theorem rightFibration_inverts_of_arrowIso_surj
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [RightFibration p]
    (W₁ W₂ : EdgeMarking A.obj)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (Q : SSet.QCat.{u}) (F : E ⟶ Q.obj)
    (hF : ∀ α : E _⦋1⦌, (pullbackEdgeMarkingAlong p W₁).marked α →
      EdgeIsEquivalence ((SSet.Edge.mk' α).map F)) :
    ∀ α : E _⦋1⦌, (pullbackEdgeMarkingAlong p W₂).marked α →
      EdgeIsEquivalence ((SSet.Edge.mk' α).map F) := by
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  intro α hα
  let αEdge : SSet.Edge (E.δ 1 α) (E.δ 0 α) := SSet.Edge.mk' α
  let e : SSet.Edge (p.app (op ⦋0⦌) (E.δ 1 α)) (p.app (op ⦋0⦌) (E.δ 0 α)) := αEdge.map p
  obtain ⟨e'Raw, he'W₁, ⟨hIsoRaw⟩⟩ := hSurj (p.app (op ⦋1⦌) α) hα
  let e' : SSet.Edge (A.obj.δ 1 e'Raw) (A.obj.δ 0 e'Raw) := SSet.Edge.mk' e'Raw
  have hArrEq : Arrow.mk (edgeHomotopyClass e) =
      Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' (p.app (op ⦋1⦌) α))) :=
    arrowMk_edgeHomotopyClass_of_edge_eq_local e (SSet.Edge.mk' (p.app (op ⦋1⦌) α)) rfl
  -- Invert the arrow isomorphism to orient γ₁ : y₁' ⟶ y₁, γ₂ : y₂' ⟶ y₂.
  have hIsoInv : Arrow.mk (edgeHomotopyClass e') ≅ Arrow.mk (edgeHomotopyClass e) :=
    (eqToIso hArrEq ≪≫ hIsoRaw).symm
  obtain ⟨γ₁, γ₂, d', τ_hi, τ_lo, hγ₁Eq, hγ₂Eq,
    hhi2, hhi0, hhi1, hlo2, hlo0, hlo1⟩ := arrowIso_square_data e' e hIsoInv
  -- Step 1: Lift `γ₁ : y₁' ⟶ y₁` ending at `E.δ 1 α` along the right fibration `p`.
  obtain ⟨γ₁Raw, hγ₁Tgt, hγ₁Map⟩ := RightFibration.exists_edge_lift_target p (E.δ 1 α) γ₁
  let γ₁Lift : SSet.Edge (E.δ 1 γ₁Raw) (E.δ 1 α) := SSet.Edge.mk γ₁Raw rfl hγ₁Tgt
  have hγ₁LiftEq : EdgeIsEquivalence γ₁Lift :=
    RightFibration.edgeIsEquivalence_of_map p γ₁Lift
      (edgeIsEquivalence_of_edge_eq_local hγ₁Eq hγ₁Map)
  -- Step 2: Lift `τ_lo` (inner 2-horn `Λ[2, 1]` on `γ₁Lift` and `α`) along `p`.
  have hcompat_lo : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm γ₁Lift.edge =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm αEdge.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, ← yonedaEquiv_delta_comp_local,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hγ₁Tgt
  have hb01_lo : SSet.yonedaEquiv.symm γ₁Lift.edge ≫ p = SSet.stdSimplex.δ 2 ≫ τ_lo := by
    rw [hlo2]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hγ₁Map
  have hb12_lo : SSet.yonedaEquiv.symm αEdge.edge ≫ p = SSet.stdSimplex.δ 0 ≫ τ_lo := by
    rw [hlo0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  obtain ⟨τLoLift, hτLo2, hτLo0, hτLoP⟩ :=
    rightFibration_liftHorn₂₁ p (SSet.yonedaEquiv.symm γ₁Lift.edge)
      (SSet.yonedaEquiv.symm αEdge.edge) hcompat_lo τ_lo hb01_lo hb12_lo
  let d'LiftRaw : E _⦋1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ τLoLift)
  have hd'LiftSrc : E.δ 1 d'LiftRaw = E.δ 1 γ₁Raw := by
    calc E.δ 1 d'LiftRaw
        = E.δ 1 (E.δ 1 (SSet.yonedaEquiv τLoLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 1 τLoLift).symm
      _ = E.δ 1 (E.δ 2 (SSet.yonedaEquiv τLoLift)) :=
            (E.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by simp) _).symm
      _ = E.δ 1 γ₁Raw := by
            rw [yonedaEquiv_delta_comp_local, hτLo2, Equiv.apply_symm_apply]; rfl
  have hd'LiftTgt : E.δ 0 d'LiftRaw = E.δ 0 α := by
    calc E.δ 0 d'LiftRaw
        = E.δ 0 (E.δ 1 (SSet.yonedaEquiv τLoLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 1 τLoLift).symm
      _ = E.δ 0 (E.δ 0 (SSet.yonedaEquiv τLoLift)) :=
            E.δ_comp_δ_apply (le_refl (0 : Fin 2)) _
      _ = E.δ 0 α := by
            rw [yonedaEquiv_delta_comp_local, hτLo0, Equiv.apply_symm_apply]; rfl
  let d'Lift : SSet.Edge (E.δ 1 γ₁Raw) (E.δ 0 α) := SSet.Edge.mk d'LiftRaw hd'LiftSrc hd'LiftTgt
  -- Step 3: Lift `γ₂ : y₂' ⟶ y₂` ending at `E.δ 0 α` along `p`.
  obtain ⟨γ₂Raw, hγ₂Tgt, hγ₂Map⟩ := RightFibration.exists_edge_lift_target p (E.δ 0 α) γ₂
  let γ₂Lift : SSet.Edge (E.δ 1 γ₂Raw) (E.δ 0 α) := SSet.Edge.mk γ₂Raw rfl hγ₂Tgt
  have hγ₂LiftEq : EdgeIsEquivalence γ₂Lift :=
    RightFibration.edgeIsEquivalence_of_map p γ₂Lift
      (edgeIsEquivalence_of_edge_eq_local hγ₂Eq hγ₂Map)
  -- Step 4: Lift `τ_hi` (right outer 2-horn `Λ[2, 2]` on `d'Lift` and `γ₂Lift`) along `p`.
  have hcompat_hi : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm d'Lift.edge =
      SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm γ₂Lift.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_local, ← yonedaEquiv_delta_comp_local,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hd'LiftTgt.trans hγ₂Tgt.symm
  have hb02_hi : SSet.yonedaEquiv.symm d'Lift.edge ≫ p = SSet.stdSimplex.δ 1 ≫ τ_hi := by
    rw [hhi1, ← hlo1, ← hτLoP, ← Category.assoc]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τLoLift)) ≫ p = _
    rw [Equiv.symm_apply_apply]
  have hb12_hi : SSet.yonedaEquiv.symm γ₂Lift.edge ≫ p = SSet.stdSimplex.δ 0 ≫ τ_hi := by
    rw [hhi0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hγ₂Map
  obtain ⟨τHiLift, hτHi1, hτHi0, hτHiP⟩ :=
    RightFibration.liftHorn₂₂ p (SSet.yonedaEquiv.symm d'Lift.edge)
      (SSet.yonedaEquiv.symm γ₂Lift.edge) hcompat_hi τ_hi hb02_hi hb12_hi
  let α'Raw : E _⦋1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ τHiLift)
  have hα'Src : E.δ 1 α'Raw = E.δ 1 γ₁Raw := by
    calc E.δ 1 α'Raw
        = E.δ 1 (E.δ 2 (SSet.yonedaEquiv τHiLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 2 τHiLift).symm
      _ = E.δ 1 (E.δ 1 (SSet.yonedaEquiv τHiLift)) :=
            E.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by simp) _
      _ = E.δ 1 γ₁Raw := by
            rw [yonedaEquiv_delta_comp_local, hτHi1, Equiv.apply_symm_apply]
            exact hd'LiftSrc
  have hα'Tgt : E.δ 0 α'Raw = E.δ 1 γ₂Raw := by
    calc E.δ 0 α'Raw
        = E.δ 0 (E.δ 2 (SSet.yonedaEquiv τHiLift)) := by
            congr 1; exact (yonedaEquiv_delta_comp_local 2 τHiLift).symm
      _ = E.δ 1 (E.δ 0 (SSet.yonedaEquiv τHiLift)) :=
            E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by simp) _
      _ = E.δ 1 γ₂Raw := by
            rw [yonedaEquiv_delta_comp_local, hτHi0, Equiv.apply_symm_apply]; rfl
  let α' : SSet.Edge (E.δ 1 γ₁Raw) (E.δ 1 γ₂Raw) := SSet.Edge.mk α'Raw hα'Src hα'Tgt
  have hα'Map : p.app (op ⦋1⦌) α'Raw = e'Raw := by
    have h1 : SSet.yonedaEquiv.symm α'Raw ≫ p = SSet.yonedaEquiv.symm e'Raw := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ τHiLift)) ≫ p = _
      rw [Equiv.symm_apply_apply, Category.assoc, hτHiP, hhi2]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact h2
  have hα'W₁ : (pullbackEdgeMarkingAlong p W₁).marked α'Raw := by
    change W₁.marked (p.app (op ⦋1⦌) α'Raw)
    rw [hα'Map]; exact he'W₁
  have hFα' : EdgeIsEquivalence (α'.map F) :=
    edgeIsEquivalence_of_edge_eq_local (hF α'Raw hα'W₁) rfl
  have hFγ₁ : EdgeIsEquivalence (γ₁Lift.map F) := hγ₁LiftEq.map F
  have hFγ₂ : EdgeIsEquivalence (γ₂Lift.map F) := hγ₂LiftEq.map F
  have hEqLo : edgeHomotopyClass (γ₁Lift.map F) ≫ edgeHomotopyClass (αEdge.map F) =
      edgeHomotopyClass (d'Lift.map F) :=
    compStruct_hom_eq (τLoLift ≫ F)
      (by rw [← Category.assoc, hτLo2]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by rw [← Category.assoc, hτLo0]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by apply SSet.yonedaEquiv.injective
          rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hEqHi : edgeHomotopyClass (α'.map F) ≫ edgeHomotopyClass (γ₂Lift.map F) =
      edgeHomotopyClass (d'Lift.map F) :=
    compStruct_hom_eq (τHiLift ≫ F)
      (by apply SSet.yonedaEquiv.injective
          rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by rw [← Category.assoc, hτHi0]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      (by rw [← Category.assoc, hτHi1]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
  have : IsIso (edgeHomotopyClass (γ₁Lift.map F)) := hFγ₁
  have : IsIso (edgeHomotopyClass (γ₂Lift.map F)) := hFγ₂
  have : IsIso (edgeHomotopyClass (α'.map F)) := hFα'
  have hEq : edgeHomotopyClass (αEdge.map F) =
      inv (edgeHomotopyClass (γ₁Lift.map F)) ≫
        edgeHomotopyClass (α'.map F) ≫ edgeHomotopyClass (γ₂Lift.map F) := by
    rw [hEqHi, ← hEqLo, IsIso.inv_hom_id_assoc]
  change IsIso (edgeHomotopyClass (αEdge.map F))
  rw [hEq]
  infer_instance

/-- Canonical isomorphism `Δ[1] ≅ Δ[1].op`, reversing the vertices `0 ↔ 1`. -/
private noncomputable def delta1OpIso : (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}).op :=
  { hom :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          SSet.opObjEquiv.symm (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ ((SSet.stdSimplex.objEquiv s).toOrderHom i.rev).rev,
              fun i j hij ↦ Fin.rev_le_rev.mpr
                ((SSet.stdSimplex.objEquiv s).toOrderHom.monotone (Fin.rev_le_rev.mpr hij))⟩))
        naturality := fun U V f ↦ by
          apply ConcreteCategory.hom_ext; intro s
          apply SSet.opObjEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext i
          change ((SSet.stdSimplex.objEquiv s).toOrderHom (f.unop.toOrderHom i.rev)).rev.val =
            ((SSet.stdSimplex.objEquiv s).toOrderHom ((f.unop.toOrderHom i.rev).rev).rev).rev.val
          rw [Fin.rev_rev] }
    inv :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦
              ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv s)).toOrderHom i.rev).rev,
              fun i j hij ↦ Fin.rev_le_rev.mpr
                ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv s)).toOrderHom.monotone
                  (Fin.rev_le_rev.mpr hij))⟩)
        naturality := fun U V f ↦ by
          apply ConcreteCategory.hom_ext; intro s
          apply SSet.stdSimplex.objEquiv.injective
          ext i
          change ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv s)).toOrderHom
              (f.unop.toOrderHom i.rev.rev).rev).rev.val =
            ((SSet.stdSimplex.objEquiv (SSet.opObjEquiv s)).toOrderHom
              (f.unop.toOrderHom i).rev).rev.val
          rw [Fin.rev_rev] }
    hom_inv_id := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      apply SSet.stdSimplex.objEquiv.injective; ext i; simp [Fin.rev_rev]
    inv_hom_id := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
      ext i; simp [Fin.rev_rev] }

/-- Canonical isomorphism `((ihom Δ[1]).obj Q).op ≅ (ihom Δ[1]).obj Q.op`, exchanging `ev₀` and
`ev₁`. -/
private noncomputable def ihomDelta1OpIso (Q : SSet.{u}) :
    SSet.opFunctor.{u}.obj ((ihom (Δ[1] : SSet.{u})).obj Q) ≅
      (ihom (Δ[1] : SSet.{u})).obj (SSet.opFunctor.{u}.obj Q) :=
  ihomOpIso (Δ[1] : SSet.{u}) Q ≪≫
    { hom := internalHomPrecomp delta1OpIso.hom (SSet.opFunctor.{u}.obj Q)
      inv := internalHomPrecomp delta1OpIso.inv (SSet.opFunctor.{u}.obj Q)
      hom_inv_id := by
        rw [internalHomPrecomp_comp, delta1OpIso.inv_hom_id]
        simp [internalHomPrecomp]
      inv_hom_id := by
        rw [internalHomPrecomp_comp, delta1OpIso.hom_inv_id]
        simp [internalHomPrecomp] }

private lemma comp_internalHomEvaluationAtVertex_eq {X Y Z : SSet.{u}}
    (g : Z ⟶ (ihom X).obj Y) (v : X _⦋0⦌) :
    g ≫ internalHomEvaluationAtVertex X Y v =
      (MonoidalCategory.leftUnitor Z).inv ≫
        ((SSet.unitHomEquiv X).symm v ⊗ₘ 𝟙 Z) ≫ MonoidalClosed.uncurry g := by
  unfold internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1

private lemma internalHomPrecomp_comp_eval_local {A A' B : SSet.{u}}
    (f : A ⟶ A') (v : A _⦋0⦌) :
    internalHomPrecomp f B ≫ internalHomEvaluationAtVertex A B v =
      internalHomEvaluationAtVertex A' B (f.app (op ⦋0⦌) v) := by
  rw [comp_internalHomEvaluationAtVertex_eq]
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  rw [MonoidalClosed.uncurry_pre]
  congr 1
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight]
  congr 1
  congr 1
  apply (SSet.unitHomEquiv A').injective
  rw [Equiv.apply_symm_apply]
  change (f.app (op ⦋0⦌)) (((SSet.unitHomEquiv A).symm v).app (op ⦋0⦌) PUnit.unit) = f.app (op ⦋0⦌) v
  congr 1
  exact (SSet.unitHomEquiv A).apply_symm_apply v

private lemma ihomOpHom_comp_eval_local {A B : SSet.{u}} (v : A _⦋0⦌) :
    ihomOpHom A B ≫ internalHomEvaluationAtVertex A.op B.op (SSet.opObjEquiv.symm v) =
      SSet.opFunctor.{u}.map (internalHomEvaluationAtVertex A B v) := by
  rw [comp_internalHomEvaluationAtVertex_eq]
  unfold ihomOpHom internalHomEvaluationAtVertex
  rw [MonoidalClosed.uncurry_curry]
  ext U s
  rfl

private lemma ihomDelta1OpIso_hom_eval0 (Q : SSet.{u}) :
    (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₀ (SSet.opFunctor.{u}.obj Q) =
      SSet.opFunctor.{u}.map (internalHomEdgeEval₁ Q) := by
  change (ihomOpHom (Δ[1] : SSet.{u}) Q ≫
      internalHomPrecomp delta1OpIso.hom (SSet.opFunctor.{u}.obj Q)) ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) (SSet.opFunctor.{u}.obj Q)
        stdSimplex1Vertex0 =
    SSet.opFunctor.{u}.map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q stdSimplex1Vertex1)
  rw [Category.assoc, internalHomPrecomp_comp_eval_local]
  have hv : delta1OpIso.hom.app (op ⦋0⦌) stdSimplex1Vertex0 =
      SSet.opObjEquiv.symm stdSimplex1Vertex1 := by
    apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  rw [hv]
  exact ihomOpHom_comp_eval_local stdSimplex1Vertex1

private lemma ihomDelta1OpIso_hom_eval1 (Q : SSet.{u}) :
    (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj Q) =
      SSet.opFunctor.{u}.map (internalHomEdgeEval₀ Q) := by
  change (ihomOpHom (Δ[1] : SSet.{u}) Q ≫
      internalHomPrecomp delta1OpIso.hom (SSet.opFunctor.{u}.obj Q)) ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) (SSet.opFunctor.{u}.obj Q)
        stdSimplex1Vertex1 =
    SSet.opFunctor.{u}.map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q stdSimplex1Vertex0)
  rw [Category.assoc, internalHomPrecomp_comp_eval_local]
  have hv : delta1OpIso.hom.app (op ⦋0⦌) stdSimplex1Vertex1 =
      SSet.opObjEquiv.symm stdSimplex1Vertex0 := by
    apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  rw [hv]
  exact ihomOpHom_comp_eval_local stdSimplex1Vertex0

/-- `edgeTargetFiberSource Q x : edgeTargetFiber Q x ⟶ Q` is a `RightFibration` whenever `Q`
is a quasicategory (dual to `edgeSourceFiberTarget_leftFibration` via `SSet.opFunctor`). -/
private theorem edgeTargetFiberSource_rightFibration_local
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    RightFibration (edgeTargetFiberSource Q x) := by
  rw [rightFibration_iff_leftFibration_op]
  let Qop := SSet.opFunctor.{u}.obj Q
  let xop : Qop _⦋0⦌ := SSet.opObjEquiv.symm x
  have : SSet.Quasicategory Qop := inferInstance
  have : LeftFibration (edgeSourceFiberTarget Qop xop) := inferInstance
  let e0 : SSet.opFunctor.{u}.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    { hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ SSet.stdSimplex.objEquiv.symm
                  (SimplexCategory.const _ ⦋0⦌ 0)
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      inv := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ SSet.opObjEquiv.symm
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.stdSimplex.objEquiv.injective; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm) }
  have hpt : e0.hom ≫ endpointVertex Qop xop = SSet.opFunctor.{u}.map (endpointVertex Q x) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
    apply SSet.opObjEquiv.injective
    rfl
  let pbOp : IsPullback
      (SSet.opFunctor.{u}.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.{u}.map (pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.{u}.map (endpointVertex Q x))
      (SSet.opFunctor.{u}.map (internalHomEdgeEval₁ Q)) :=
    (IsPullback.of_hasPullback (endpointVertex Q x) (internalHomEdgeEval₁ Q)).map SSet.opFunctor.{u}
  let eFib : SSet.opFunctor.{u}.obj (edgeTargetFiber Q x) ≅ edgeSourceFiber Qop xop :=
    (IsPullback.of_iso pbOp (Iso.refl _) e0 (ihomDelta1OpIso Q) (Iso.refl _)
      (fst' := SSet.opFunctor.{u}.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ e0.hom)
      (snd' := SSet.opFunctor.{u}.map (pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ (ihomDelta1OpIso Q).hom)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (by simpa using hpt.symm)
      (by simpa using (ihomDelta1OpIso_hom_eval0 Q).symm)).isoPullback
  let eArr : Arrow.mk (SSet.opFunctor.{u}.map (edgeTargetFiberSource Q x)) ≅
      Arrow.mk (edgeSourceFiberTarget Qop xop) :=
    Arrow.isoMk eFib (Iso.refl Qop) (by
      change eFib.hom ≫ pullback.snd _ _ ≫ internalHomEdgeEval₁ Qop =
        SSet.opFunctor.{u}.map (pullback.snd _ _ ≫ internalHomEdgeEval₀ Q)
      rw [← Category.assoc, IsPullback.isoPullback_hom_snd]
      rw [Category.assoc, ihomDelta1OpIso_hom_eval1, ← Functor.map_comp])
  exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff eArr).mpr LeftFibration.mem⟩

/-- **Under-slice `edgeSourceFiber` submarking saturation**: if `W₁ ≤ W₂` on `A` and every
`W₂`-marked edge is arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, then
`𝟙 (edgeSourceFiber A.obj x)` is an `IsWLocalizationEquivalence` from
`underSliceMarking A.obj W₁ x` to `underSliceMarking A.obj W₂ x`. -/
theorem edgeSourceFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (underSliceMarking A.obj W₁ x)
      (underSliceMarking A.obj W₂ x)
      (𝟙 (edgeSourceFiber A.obj x))
      (fun _ he ↦ hLe _ he) := by
  refine isWLocalizationEquivalence_id_of_submarking_inverts
    (underSliceMarking A.obj W₁ x) (underSliceMarking A.obj W₂ x)
    (fun _ he ↦ hLe _ he) (fun Q v hv ↦ ?_)
  exact leftFibration_inverts_of_arrowIso_surj
    (edgeSourceFiberTarget A.obj x) W₁ W₂ hSurj Q
    (internalHomVertexMap (edgeSourceFiber A.obj x) Q.obj v) hv

/-- **Over-slice `edgeTargetFiber` submarking saturation** (exact dual): if `W₁ ≤ W₂` on `A` and
every `W₂`-marked edge is arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, then
`𝟙 (edgeTargetFiber A.obj x)` is an `IsWLocalizationEquivalence` from
`edgeTargetFiberMarking A.obj W₁ x` to `edgeTargetFiberMarking A.obj W₂ x`. -/
theorem edgeTargetFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (edgeTargetFiberMarking A.obj W₁ x)
      (edgeTargetFiberMarking A.obj W₂ x)
      (𝟙 (edgeTargetFiber A.obj x))
      (fun _ he ↦ hLe _ he) := by
  have : RightFibration (edgeTargetFiberSource A.obj x) :=
    edgeTargetFiberSource_rightFibration_local A.obj x
  refine isWLocalizationEquivalence_id_of_submarking_inverts
    (edgeTargetFiberMarking A.obj W₁ x) (edgeTargetFiberMarking A.obj W₂ x)
    (fun _ he ↦ hLe _ he) (fun Q v hv ↦ ?_)
  exact rightFibration_inverts_of_arrowIso_surj
    (edgeTargetFiberSource A.obj x) W₁ W₂ hSurj Q
    (internalHomVertexMap (edgeTargetFiber A.obj x) Q.obj v) hv

end FibrationArrowIsoSubmarking

/-! ## Section 3: Under-Slice & Over-Slice Roof Inclusion Localization (`hIncl`) -/

section RoofInclusionLocalization

/-- Monotonicity inclusion `leftRoofQCat A W₁ ⟶ leftRoofQCat A W₂` whenever `W₁ ≤ W₂`. -/
noncomputable def leftRoofInclOfLe (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    (leftRoofQCat A W₁).obj ⟶ (leftRoofQCat A W₂).obj :=
  SSet.Subcomplex.lift (leftRoofQCatIncl A W₁).hom (by
    intro U s ⟨t, ht⟩
    rw [← ht]
    intro j
    exact hLe _ (t.2 j))

lemma leftRoofInclOfLe_comp_evalRight (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    leftRoofInclOfLe A W₁ W₂ hLe ≫ leftRoofEvalRight A W₂ = leftRoofEvalRight A W₁ := by
  unfold leftRoofEvalRight leftRoofToArrow
  change (leftRoofInclOfLe A W₁ W₂ hLe ≫ (leftRoofQCatIncl A W₂).hom) ≫
      internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj =
    (leftRoofQCatIncl A W₁).hom ≫
      internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj
  have hfac : leftRoofInclOfLe A W₁ W₂ hLe ≫ (leftRoofQCatIncl A W₂).hom =
      (leftRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
  rw [hfac]

lemma leftRoofInclOfLe_comp_evalLeft (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    leftRoofInclOfLe A W₁ W₂ hLe ≫ leftRoofEvalLeft A W₂ = leftRoofEvalLeft A W₁ := by
  unfold leftRoofEvalLeft
  rw [← Category.assoc]
  have hfac : leftRoofInclOfLe A W₁ W₂ hLe ≫ (leftRoofQCatIncl A W₂).hom =
      (leftRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
  rw [hfac]

/-- Dual over-slice monotonicity inclusion `overSliceRightRoof A W₁ x ⟶ overSliceRightRoof A W₂ x`
whenever `W₁ ≤ W₂`. -/
noncomputable def overSliceRightRoofInclOfLe (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W₁ x ⟶ overSliceRightRoof A W₂ x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (leftRoofEvalRight A W₁))
    (pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W₁) ≫
      leftRoofInclOfLe A W₁ W₂ hLe)
    (by
      change pullback.fst _ _ ≫ endpointVertex A.obj x =
        pullback.snd _ _ ≫ leftRoofInclOfLe A W₁ W₂ hLe ≫ leftRoofEvalRight A W₂
      rw [leftRoofInclOfLe_comp_evalRight]
      exact pullback.condition)

lemma overSliceRightRoofInclOfLe_comp_leftEval (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    overSliceRightRoofInclOfLe A W₁ W₂ hLe x ≫ overSliceRightRoofLeftEval A W₂ x =
      overSliceRightRoofLeftEval A W₁ x := by
  unfold overSliceRightRoofLeftEval overSliceRightRoofInclOfLe
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [Category.assoc, leftRoofInclOfLe_comp_evalLeft]

lemma overSliceRightRoofInclOfLe_preservesMarking (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌)
    (e : (overSliceRightRoof A W₁ x) _⦋1⦌)
    (he : (overSliceRightRoofMarking A W₁ x).marked e) :
    (overSliceRightRoofMarking A W₂ x).marked
      ((overSliceRightRoofInclOfLe A W₁ W₂ hLe x).app (op ⦋1⦌) e) := fun v ↦ by
  have hfac : overSliceRightRoofInclOfLe A W₁ W₂ hLe x ≫
      pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W₂) ≫
      (leftRoofQCatIncl A W₂).hom =
      pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W₁) ≫
      (leftRoofQCatIncl A W₁).hom := by
    unfold overSliceRightRoofInclOfLe
    rw [← Category.assoc]
    erw [pullback.lift_snd]
    rw [Category.assoc]
    have hlif : leftRoofInclOfLe A W₁ W₂ hLe ≫ (leftRoofQCatIncl A W₂).hom =
        (leftRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
    rw [hlif]
  change W₂.marked (((overSliceRightRoofInclOfLe A W₁ W₂ hLe x ≫
    (pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W₂) ≫
      (leftRoofQCatIncl A W₂).hom)) ≫
    internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj v).app (op ⦋1⦌) e)
  rw [hfac, Category.assoc]
  exact hLe _ (he v)

/-- **Exact dual factorization through the saturated right-roof over-slice**:
`overSliceRightRoofToLeftPullback ell W hInv x` factors as `overSliceRightRoofInclOfLe`
followed by `overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell) _ x`. -/
theorem overSliceRightRoofToLeftPullback_factor_saturated
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    overSliceRightRoofToLeftPullback ell W hInv x =
      overSliceRightRoofInclOfLe A W (saturatedEdgeMarking ell)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_local (hInv e he) rfl) x ≫
      overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
        (fun _ h ↦ edgeIsEquivalence_of_edge_eq_local h rfl) x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, overSliceRightRoofToLeftPullback, pullback.lift_fst]
    exact (overSliceRightRoofInclOfLe_comp_leftEval A W (saturatedEdgeMarking ell) _ x).symm
  · simp only [Category.assoc, overSliceRightRoofToLeftPullback, pullback.lift_snd]
    apply pullback.hom_ext
    · unfold overSliceRightRoofMap overSliceRightRoofInclOfLe
      rw [pullback.lift_fst, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
    · unfold overSliceRightRoofMap overSliceRightRoofInclOfLe
      rw [pullback.lift_snd, Category.assoc]
      erw [pullback.lift_snd]
      rw [← Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.assoc]
      congr 1

private lemma edgeSourceFiberToUnderSliceLeftRoof_comp_inclOfLe
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    edgeSourceFiberToUnderSliceLeftRoof A W₁ x ≫ underSliceLeftRoofInclOfLe A W₁ W₂ hLe x =
      edgeSourceFiberToUnderSliceLeftRoof A W₂ x := by
  apply pullback.hom_ext
  · unfold edgeSourceFiberToUnderSliceLeftRoof underSliceLeftRoofInclOfLe
    rw [Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · unfold edgeSourceFiberToUnderSliceLeftRoof underSliceLeftRoofInclOfLe
    rw [Category.assoc]
    erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have : Mono (rightRoofQCatIncl A W₂).hom :=
      inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
    apply (cancel_mono (rightRoofQCatIncl A W₂).hom).1
    have hfac : rightRoofInclOfLe A W₁ W₂ hLe ≫ (rightRoofQCatIncl A W₂).hom =
        (rightRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
    rw [Category.assoc, hfac]
    rfl

private lemma edgeTargetFiberToOverSliceRightRoof_comp_inclOfLe
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    edgeTargetFiberToOverSliceRightRoof A W₁ x ≫ overSliceRightRoofInclOfLe A W₁ W₂ hLe x =
      edgeTargetFiberToOverSliceRightRoof A W₂ x := by
  apply pullback.hom_ext
  · unfold edgeTargetFiberToOverSliceRightRoof overSliceRightRoofInclOfLe
    rw [Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · unfold edgeTargetFiberToOverSliceRightRoof overSliceRightRoofInclOfLe
    rw [Category.assoc]
    erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have : Mono (leftRoofQCatIncl A W₂).hom :=
      inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
    apply (cancel_mono (leftRoofQCatIncl A W₂).hom).1
    have hfac : leftRoofInclOfLe A W₁ W₂ hLe ≫ (leftRoofQCatIncl A W₂).hom =
        (leftRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
    rw [Category.assoc, hfac]
    rfl

/-- **General under-slice left-roof inclusion localization theorem**:
for any quasicategory `A`, edge markings `W₁ ≤ W₂` on `A` such that every `W₂`-marked edge is
arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, and any vertex `x : A.obj _⦋0⦌`, the
inclusion `underSliceLeftRoofInclOfLe A W₁ W₂ hLe x` is an `IsWLocalizationEquivalence`. -/
theorem underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A W₁ x)
      (underSliceLeftRoofMarking A W₂ x)
      (underSliceLeftRoofInclOfLe A W₁ W₂ hLe x)
      (underSliceLeftRoofInclOfLe_preservesMarking A W₁ W₂ hLe x) := by
  have hId := edgeSourceFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj
    A W₁ W₂ hLe hSurj x
  have hJ₁ := (edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence A W₁ x).1
  have hJ₂ := (edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence A W₂ x).1
  have hCompTop := isWLocalizationEquivalence_comp _ _ hId hJ₂
  have hTri := edgeSourceFiberToUnderSliceLeftRoof_comp_inclOfLe A W₁ W₂ hLe x
  intro Q
  have hCompMark : ∀ e : (edgeSourceFiber A.obj x) _⦋1⦌,
      (underSliceMarking A.obj W₁ x).marked e →
      (underSliceLeftRoofMarking A W₂ x).marked
        ((edgeSourceFiberToUnderSliceLeftRoof A W₁ x ≫
          underSliceLeftRoofInclOfLe A W₁ W₂ hLe x).app (op ⦋1⦌) e) :=
    fun e he ↦ underSliceLeftRoofInclOfLe_preservesMarking A W₁ W₂ hLe x _
      (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W₁ x e he)
  have hBot : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToUnderSliceLeftRoof A W₁ x ≫
          underSliceLeftRoofInclOfLe A W₁ W₂ hLe x)
        hCompMark Q) := by
    have hEq : 𝟙 (edgeSourceFiber A.obj x) ≫ edgeSourceFiberToUnderSliceLeftRoof A W₂ x =
        edgeSourceFiberToUnderSliceLeftRoof A W₁ x ≫
          underSliceLeftRoofInclOfLe A W₁ W₂ hLe x := by
      rw [Category.id_comp, hTri]
    have := hCompTop Q
    simpa [hEq] using this
  have hFac : relativeInternalHomPrecompQCatOfMarking
      (underSliceLeftRoofInclOfLe A W₁ W₂ hLe x)
      (underSliceLeftRoofInclOfLe_preservesMarking A W₁ W₂ hLe x) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToUnderSliceLeftRoof A W₁ x)
        (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W₁ x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToUnderSliceLeftRoof A W₁ x ≫
          underSliceLeftRoofInclOfLe A W₁ W₂ hLe x)
        hCompMark Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (underSliceMarking A.obj W₁ x) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
      internalHomPrecomp_comp, Category.assoc]
  exact IsBicategoricalEquivalence.of_comp_right (hJ₁ Q) (hFac ▸ hBot)

/-- **General dual over-slice right-roof inclusion localization theorem**:
for any quasicategory `A`, edge markings `W₁ ≤ W₂` on `A` such that every `W₂`-marked edge is
arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, and any vertex `x : A.obj _⦋0⦌`, the
inclusion `overSliceRightRoofInclOfLe A W₁ W₂ hLe x` is an `IsWLocalizationEquivalence`. -/
theorem overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W₁ x)
      (overSliceRightRoofMarking A W₂ x)
      (overSliceRightRoofInclOfLe A W₁ W₂ hLe x)
      (overSliceRightRoofInclOfLe_preservesMarking A W₁ W₂ hLe x) := by
  have hId := edgeTargetFiber_submarking_isWLocalizationEquivalence_of_arrowIso_surj
    A W₁ W₂ hLe hSurj x
  have hJ₁ := (edgeTargetFiberToOverSliceRightRoof_isWLocalizationEquivalence A W₁ x).1
  have hJ₂ := (edgeTargetFiberToOverSliceRightRoof_isWLocalizationEquivalence A W₂ x).1
  have hCompTop := isWLocalizationEquivalence_comp _ _ hId hJ₂
  have hTri := edgeTargetFiberToOverSliceRightRoof_comp_inclOfLe A W₁ W₂ hLe x
  intro Q
  have hCompMark : ∀ e : (edgeTargetFiber A.obj x) _⦋1⦌,
      (edgeTargetFiberMarking A.obj W₁ x).marked e →
      (overSliceRightRoofMarking A W₂ x).marked
        ((edgeTargetFiberToOverSliceRightRoof A W₁ x ≫
          overSliceRightRoofInclOfLe A W₁ W₂ hLe x).app (op ⦋1⦌) e) :=
    fun e he ↦ overSliceRightRoofInclOfLe_preservesMarking A W₁ W₂ hLe x _
      (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W₁ x e he)
  have hBot : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (edgeTargetFiberToOverSliceRightRoof A W₁ x ≫
          overSliceRightRoofInclOfLe A W₁ W₂ hLe x)
        hCompMark Q) := by
    have hEq : 𝟙 (edgeTargetFiber A.obj x) ≫ edgeTargetFiberToOverSliceRightRoof A W₂ x =
        edgeTargetFiberToOverSliceRightRoof A W₁ x ≫
          overSliceRightRoofInclOfLe A W₁ W₂ hLe x := by
      rw [Category.id_comp, hTri]
    have := hCompTop Q
    simpa [hEq] using this
  have hFac : relativeInternalHomPrecompQCatOfMarking
      (overSliceRightRoofInclOfLe A W₁ W₂ hLe x)
      (overSliceRightRoofInclOfLe_preservesMarking A W₁ W₂ hLe x) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (edgeTargetFiberToOverSliceRightRoof A W₁ x)
        (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W₁ x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeTargetFiberToOverSliceRightRoof A W₁ x ≫
          overSliceRightRoofInclOfLe A W₁ W₂ hLe x)
        hCompMark Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (edgeTargetFiberMarking A.obj W₁ x) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
      internalHomPrecomp_comp, Category.assoc]
  exact IsBicategoricalEquivalence.of_comp_right (hJ₁ Q) (hFac ▸ hBot)

end RoofInclusionLocalization

/-! ## Section 4: Unconditional Direct-DG `hIncl` Closure (Under-Slice & Over-Slice) -/

section DirectDGInclusionClosure

/-- **Unconditional direct-DG under-slice `hIncl` closure**:
the inclusion `underSliceLeftRoofInclOfLe` from `directDGQCatEdgeMarking` to
`saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` is unconditionally an
`IsWLocalizationEquivalence`. -/
theorem directDG_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking x)
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (underSliceLeftRoofInclOfLe directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_local
          (directDGQCat_invertsMarkedEdges e he) rfl) x)
      (underSliceLeftRoofInclOfLe_preservesMarking directDGHomotopyCoherentNerveQCat
        directDGQCatEdgeMarking
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_local
          (directDGQCat_invertsMarkedEdges e he) rfl) x) :=
  underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    directDGHomotopyCoherentNerveQCat
    directDGQCatEdgeMarking
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq_local (directDGQCat_invertsMarkedEdges e he) rfl)
    saturatedEdgeMarking_directDG_exists_marked_arrowIso
    x

/-- **Unconditional direct-DG over-slice `hIncl` closure** (exact dual):
the inclusion `overSliceRightRoofInclOfLe` from `directDGQCatEdgeMarking` to
`saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` is unconditionally an
`IsWLocalizationEquivalence`. -/
theorem directDG_overSliceRightRoofInclOfLe_isWLocalizationEquivalence
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking x)
      (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (overSliceRightRoofInclOfLe directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_local
          (directDGQCat_invertsMarkedEdges e he) rfl) x)
      (overSliceRightRoofInclOfLe_preservesMarking directDGHomotopyCoherentNerveQCat
        directDGQCatEdgeMarking
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_local
          (directDGQCat_invertsMarkedEdges e he) rfl) x) :=
  overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    directDGHomotopyCoherentNerveQCat
    directDGQCatEdgeMarking
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq_local (directDGQCat_invertsMarkedEdges e he) rfl)
    saturatedEdgeMarking_directDG_exists_marked_arrowIso
    x

/-- **Direct-DG Gap 1 reduction with `hIncl` unconditionally discharged**:
`edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x` satisfies
`MappingQuasicategoryLocalizationProperty` at `underSliceMarking` whenever the saturated
left-roof comparison `underSliceLeftRoofToRightPullback ell W_sat _ x` is an
`IsWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hSat :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (underSliceLeftRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_local h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_local h rfl) x)) :
    have : SSet.Quasicategory
        (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) :=
  directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization
    x (directDG_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence x) hSat

end DirectDGInclusionClosure

end FullSubcomplexLocalization
end Infinity
end LeanLCAExactChallenge
