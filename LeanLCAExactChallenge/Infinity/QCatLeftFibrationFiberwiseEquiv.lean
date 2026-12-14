/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization
import LeanLCAExactChallenge.Infinity.LeftFibrationIsoLift
import LeanLCAExactChallenge.Infinity.SSetDiagonalFiltrationBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGObligationAClosure

/-!
# Fiberwise Recognition of Equivalences Between Left Fibrations & Marked Functor Localization

This file exports the fiberwise recognition theorem for equivalences of left fibrations over a
quasicategory `B` (Lurie HTT 2.2.3.3 / Joyal) and proves its marked-localization consequence for
`relativeInternalHomPrecompQCatOfMarking`:

1. **Section 1 (`FiberwiseRecognitionOfLeftFibrations`)**:
   - `isBicategoricalEquivalence_of_leftFibration_fiberwise`: a morphism `Φ : E₁ ⟶ E₂` between
     left fibrations `p₁ : E₁ ⟶ B`, `p₂ : E₂ ⟶ B` over a quasicategory `B` (`Φ ≫ p₂ = p₁`) is a
     bicategorical equivalence whenever every fiber map `Φ_b : fiber(p₁, b) ⟶ fiber(p₂, b)` is a
     bicategorical equivalence.
   - `isBicategoricalEquivalence_of_leftFibration_fiberwise_sset`: convenience unbundled variant
     for raw simplicial sets `E₁, E₂`.
2. **Section 2 (`RelativeInternalHomPrecompOfBicategoricalEquiv`)**:
   - `twoIso_lift_relativeInternalHom`: lifts any `2`-isomorphism `f₁ ≫ ι ≅ f₂ ≫ ι` into
     `relativeInternalHomQCat W Q` (since `relativeInternalHom W Q` is a full subcomplex).
   - `isBicategoricalEquivalence_relativeInternalHomPrecomp_of_bicategoricalEquivalence`: if
     `Φ : E₁ ⟶ E₂` is a bicategorical equivalence preserving `M₁ → M₂` and reflecting
     `InvertsMarkedEdges`, then `relativeInternalHomPrecompQCatOfMarking Φ hΦ Q` is a
     bicategorical equivalence for every quasicategory `Q`.
3. **Section 3 (`LeftFibrationFiberwiseMarkedLocalization`)**:
   - `LeftFibration.liftHorn₂₁`: map-level relative lifting of inner `2`-horns `Λ[2, 1] → Δ[2]`.
   - `invertsMarkedEdges_reflect_of_leftFibration_fiberwise`: for any fiberwise equivalence
     `Φ : E₁ ⟶ E₂` of left fibrations over `B` and **any** edge marking `W` on `B`, `Φ`
     unconditionally reflects `InvertsMarkedEdges` for the pulled-back markings
     `pullbackEdgeMarking W p₁` and `pullbackEdgeMarking W p₂`.
   - `isBicategoricalEquivalence_relativeInternalHomPrecomp_of_leftFibration_fiberwise` and
     `isWLocalizationEquivalence_of_leftFibration_fiberwise`: unconditional marked functor-category
     equivalence from fiberwise equivalence of left fibrations.
4. **Section 4 (`MetrizableDGPathUnderSliceBridge`)**:
   - `dgPathUnderSlicePullbackProj_leftFibration`: `dgPathUnderSlicePullbackProj K` is a
     `LeftFibration`.
   - `dgPathUnderSliceComparison_isWLocalizationEquivalence_of_leftFibration_factorization`:
     5-line plug-in discharging `dgPathUnderSliceComparisonPrecomp K Q` from any intermediate
     `LeftFibration` factoring `dgPathUnderSliceComparison K` via a fiberwise equivalence into
     `dgPathUnderSlicePullback K`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed SSet.modelCategoryQuillen

/-! ## Section 1: Fiberwise Recognition of Equivalences Between Left Fibrations -/

section FiberwiseRecognitionOfLeftFibrations

private lemma kanComplex_stdSimplex0_local : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma edgeIsEquivalence_of_edge_eq_local
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (h : e.edge = e'.edge) (he' : EdgeIsEquivalence e') :
    EdgeIsEquivalence e := by
  have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
  have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
  subst hx hy
  have heq : e = e' := by
    cases e; cases e'; congr
  rw [heq]
  exact he'

private lemma yonedaEquiv_δ_comp_local {X : SSet.{u}} {n : ℕ} (k : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ f) = X.δ k (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have h0 : SSet.yonedaEquiv (SSet.stdSimplex.δ k : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]) =
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.δ k).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [h0]
  exact NatTrans.naturality_apply f (SimplexCategory.δ k).op _

/-- **Fiberwise recognition of bicategorical equivalences between left fibrations**
(Lurie HTT 2.2.3.3 / Joyal): let `p₁ : E₁ ⟶ B` and `p₂ : E₂ ⟶ B` be `LeftFibration`s over a
quasicategory `B`, and let `Φ : E₁ ⟶ E₂` satisfy `Φ.hom ≫ p₂.hom = p₁.hom`. If for every vertex
`b : B.obj _⦋0⦌`, the induced map on fibers `Φ_b : fiber(p₁, b) ⟶ fiber(p₂, b)` is a bicategorical
equivalence, then `Φ` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_leftFibration_fiberwise
    {E₁ E₂ B : SSet.QCat.{u}} (p₁ : E₁ ⟶ B) (p₂ : E₂ ⟶ B)
    [LeftFibration p₁.hom] [LeftFibration p₂.hom]
    (Φ : E₁ ⟶ E₂) (hΦp : Φ.hom ≫ p₂.hom = p₁.hom)
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p₁.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₁.hom (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd p₂.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₂.hom (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p₁.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₁.hom (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback p₂.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₂.hom (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁.hom (endpointVertex B.obj b) ≫ Φ.hom)
            (pullback.snd p₁.hom (endpointVertex B.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p₁.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂.hom (endpointVertex B.obj b), inferInstance⟩)) :
    IsBicategoricalEquivalence Φ :=
  isBicategoricalEquivalence_of_fiberwise_leftFibration_local p₁ p₂ Φ hΦp hfib

/-- Unbundled `SSet` version of `isBicategoricalEquivalence_of_leftFibration_fiberwise`: given
`LeftFibration`s `p₁ : E₁ ⟶ B.obj` and `p₂ : E₂ ⟶ B.obj` over a quasicategory `B`, and
`Φ : E₁ ⟶ E₂` with `Φ ≫ p₂ = p₁` inducing a bicategorical equivalence on every fiber, `Φ` is a
bicategorical equivalence in `SSet.QCat`. -/
theorem isBicategoricalEquivalence_of_leftFibration_fiberwise_sset
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (Φ : E₁ ⟶ E₂) (hΦp : Φ ≫ p₂ = p₁)
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p₁ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback p₂ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
    have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk Φ : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  let p₁' : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ B := ObjectProperty.homMk p₁
  let p₂' : (⟨E₂, inferInstance⟩ : SSet.QCat.{u}) ⟶ B := ObjectProperty.homMk p₂
  let Φ' : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩ := ObjectProperty.homMk Φ
  have : LeftFibration p₁'.hom := ‹LeftFibration p₁›
  have : LeftFibration p₂'.hom := ‹LeftFibration p₂›
  exact isBicategoricalEquivalence_of_leftFibration_fiberwise p₁' p₂' Φ' hΦp hfib

end FiberwiseRecognitionOfLeftFibrations

/-! ## Section 2: Marked Functor-Category Precomposition Along Bicategorical Equivalences -/

section RelativeInternalHomPrecompOfBicategoricalEquiv

private lemma fullSubcomplex_reflects_edgeIsEquivalence_local {X : SSet.{u}}
    (W : EdgeMarking X) (Q : SSet.{u}) [SSet.Quasicategory Q]
    {u v : (relativeInternalHom W Q : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge u v)
    (he : EdgeIsEquivalence (e.map (relativeInternalHom W Q).ι)) :
    EdgeIsEquivalence e := by
  let _ : SSet.Quasicategory ((ihom X).obj Q) := quasicategory_ihom
  let _ : SSet.Quasicategory (relativeInternalHom W Q : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  let F := (SSet.hoFunctor.map (relativeInternalHom W Q).ι).toFunctor
  have _ : F.Full := fullSubcomplexOnVertices_hoFunctor_full ((ihom X).obj Q) _
  have _ : F.Faithful := fullSubcomplexOnVertices_hoFunctor_faithful ((ihom X).obj Q) _
  have _ : IsIso (F.map (edgeHomotopyClass e)) := by
    change IsIso ((SSet.Truncated.mapHomotopyCategory
      ((SSet.truncation 2).map (relativeInternalHom W Q).ι)).map
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated))
    rw [SSet.Truncated.mapHomotopyCategory_homMk]
    exact he
  exact isIso_of_fully_faithful F (edgeHomotopyClass e)

/-- Lifting a `2`-isomorphism into the full subcomplex `relativeInternalHom W Q.obj`:
if `f₁, f₂ : X ⟶ relativeInternalHomQCat W Q.obj _` become `2`-isomorphic after postcomposing with
the inclusion `ι : relativeInternalHomQCat W Q.obj _ ⟶ internalHomQCat A Q.obj _`, then `f₁ ≅ f₂`
in `SSet.QCat`. -/
noncomputable def twoIso_lift_relativeInternalHom
    {X : SSet.QCat.{u}} {A : SSet.{u}} (W : EdgeMarking A) (Q : SSet.QCat.{u})
    (f₁ f₂ : X ⟶ relativeInternalHomQCat W Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property W))
    (α :
      let ι : relativeInternalHomQCat W Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property W) ⟶
        internalHomQCat A Q.obj (@quasicategory_ihom A Q.obj Q.property) :=
        ObjectProperty.homMk (relativeInternalHom W Q.obj).ι
      f₁ ≫ ι ≅ f₂ ≫ ι) :
    f₁ ≅ f₂ := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom A).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  let ι : relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property W) ⟶
      internalHomQCat A Q.obj (@quasicategory_ihom A Q.obj Q.property) :=
    ObjectProperty.homMk (relativeInternalHom W Q.obj).ι
  let preEdge := internalHomEdgeOfTwoIso α
  have hPreEdgeEq : EdgeIsEquivalence preEdge := internalHomEdgeOfTwoIso_isEquivalence α
  let eAmb : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj ((ihom A).obj Q.obj) :=
    SSet.yonedaEquiv.symm preEdge.edge
  let uAmb : X.obj ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom A).obj Q.obj :=
    MonoidalClosed.uncurry eAmb
  have huAmb_range : SSet.Subcomplex.range uAmb ≤ relativeInternalHom W Q.obj := by
    let p0 : (Δ[0] : SSet.{u}) ⟶ 𝟙_ SSet.{u} :=
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})
    have hyon_unit : ∀ {Y : SSet.{u}} (v : Y _⦋0⦌),
        SSet.yonedaEquiv.symm v = p0 ≫ (SSet.unitHomEquiv Y).symm v := by
      intro Y v
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply (SSet.unitHomEquiv Y) v).symm
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ eAmb =
        p0 ≫ MonoidalClosed.curry' (f₁ ≫ ι).hom := by
      have hsrc : SSet.stdSimplex.δ (1 : Fin 2) ≫ eAmb =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom X.obj).obj ((ihom A).obj Q.obj))
              (MonoidalClosed.curry' (f₁ ≫ ι).hom)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact preEdge.src_eq
      rw [hsrc, hyon_unit, Equiv.symm_apply_apply]
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ eAmb =
        p0 ≫ MonoidalClosed.curry' (f₂ ≫ ι).hom := by
      have htgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ eAmb =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom X.obj).obj ((ihom A).obj Q.obj))
              (MonoidalClosed.curry' (f₂ ≫ ι).hom)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact preEdge.tgt_eq
      rw [htgt, hyon_unit, Equiv.symm_apply_apply]
    have hsrc_all : ∀ x0 : X.obj _⦋0⦌,
        uAmb.app (op ⦋0⦌) (x0, stdSimplex1Vertex0) = (f₁ ≫ ι).hom.app (op ⦋0⦌) x0 := by
      intro x0
      have hu0 := congrArg MonoidalClosed.uncurry hδ1
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at hu0
      rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at hu0
      let pt : (X.obj ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
        (x0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hu0 (op ⦋0⦌)) pt
      have hδ1v : (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change uAmb.app (op ⦋0⦌)
          (x0, (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (f₁ ≫ ι).hom.app (op ⦋0⦌) x0 at hpt
      rw [hδ1v] at hpt
      exact hpt
    have htgt_all : ∀ x0 : X.obj _⦋0⦌,
        uAmb.app (op ⦋0⦌) (x0, stdSimplex1Vertex1) = (f₂ ≫ ι).hom.app (op ⦋0⦌) x0 := by
      intro x0
      have hu1 := congrArg MonoidalClosed.uncurry hδ0
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at hu1
      rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at hu1
      let pt : (X.obj ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
        (x0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hu1 (op ⦋0⦌)) pt
      have hδ0v : (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change uAmb.app (op ⦋0⦌)
          (x0, (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (f₂ ≫ ι).hom.app (op ⦋0⦌) x0 at hpt
      rw [hδ0v] at hpt
      exact hpt
    rintro U _ ⟨p, rfl⟩ i
    let pt0 : (X.obj ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ :=
      (X.obj ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.const ⦋0⦌ U.unop i).op p
    have hnat : ((ihom A).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (uAmb.app U p) = uAmb.app (op ⦋0⦌) pt0 := by
      have h := ConcreteCategory.congr_hom
        (uAmb.naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) p
      simp only [types_comp_apply] at h
      exact h.symm
    change InvertsMarkedEdges W (internalHomVertexMap A Q.obj
      (((ihom A).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op (uAmb.app U p)))
    rw [hnat]
    rcases pt0 with ⟨x0, t0⟩
    have ht_cases : t0 = stdSimplex1Vertex0 ∨ t0 = stdSimplex1Vertex1 := by
      have h01 : (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = 0 ∨
          (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = 1 := by
        generalize (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = v
        fin_cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h0 | h1
      · left; apply SSet.stdSimplex.ext; intro a; fin_cases a; exact h0
      · right; apply SSet.stdSimplex.ext; intro a; fin_cases a; exact h1
    rcases ht_cases with ht0 | ht1
    · rw [ht0, hsrc_all x0]; exact (f₁.hom.app (op ⦋0⦌) x0).property 0
    · rw [ht1, htgt_all x0]; exact (f₂.hom.app (op ⦋0⦌) x0).property 0
  let uRel : X.obj ⊗ (Δ[1] : SSet.{u}) ⟶ (relativeInternalHom W Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift uAmb huAmb_range
  let eRelSimp : (Δ[1] : SSet.{u}) ⟶
      (ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u}) :=
    MonoidalClosed.curry uRel
  have heRel_comp : eRelSimp ≫ (ihom X.obj).map (relativeInternalHom W Q.obj).ι = eAmb := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact SSet.Subcomplex.lift_ι uAmb huAmb_range
  let eRel : SSet.Edge
      (SSet.unitHomEquiv ((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u}))
        (MonoidalClosed.curry' f₁.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u}))
        (MonoidalClosed.curry' f₂.hom)) :=
    { edge := SSet.yonedaEquiv eRelSimp
      src_eq := by
        change (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
            (SSet.yonedaEquiv eRelSimp)) = _
        apply (SSet.unitHomEquiv _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        have h0 : ((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
            (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
              (SSet.yonedaEquiv eRelSimp)) =
            SSet.unitHomEquiv ((ihom X.obj).obj ((ihom A).obj Q.obj))
              (MonoidalClosed.curry' (f₁ ≫ ι).hom) := by
          have hnat := ConcreteCategory.congr_hom
            (((ihom X.obj).map (relativeInternalHom W Q.obj).ι).naturality
              (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv eRelSimp)
          have hmap : ((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋1⦌)
              (SSet.yonedaEquiv eRelSimp) = preEdge.edge := by
            rw [← SSet.yonedaEquiv_comp, heRel_comp, Equiv.apply_symm_apply]
          have hres := hnat.trans preEdge.src_eq
          simpa [SimplicialObject.δ, hmap, internalHomQCat, ι] using hres
        have h0' := congrArg (SSet.unitHomEquiv _).symm h0
        rw [Equiv.symm_apply_apply] at h0'
        have hnat_u :
            (SSet.unitHomEquiv _).symm
              (((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
                (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
                  (SSet.yonedaEquiv eRelSimp))) =
            (SSet.unitHomEquiv _).symm
              (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
                (SSet.yonedaEquiv eRelSimp)) ≫
              (ihom X.obj).map (relativeInternalHom W Q.obj).ι := by
          apply (SSet.unitHomEquiv _).injective; simp [SSet.unitHomEquiv]
        rw [hnat_u] at h0'
        have := congrArg MonoidalClosed.uncurry h0'
        rw [MonoidalClosed.uncurry_natural_right] at this
        simpa [ι, MonoidalClosed.curry', MonoidalClosed.uncurry_curry] using this
      tgt_eq := by
        change (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
            (SSet.yonedaEquiv eRelSimp)) = _
        apply (SSet.unitHomEquiv _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        have h1 : ((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
            (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
              (SSet.yonedaEquiv eRelSimp)) =
            SSet.unitHomEquiv ((ihom X.obj).obj ((ihom A).obj Q.obj))
              (MonoidalClosed.curry' (f₂ ≫ ι).hom) := by
          have hnat := ConcreteCategory.congr_hom
            (((ihom X.obj).map (relativeInternalHom W Q.obj).ι).naturality
              (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv eRelSimp)
          have hmap : ((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋1⦌)
              (SSet.yonedaEquiv eRelSimp) = preEdge.edge := by
            rw [← SSet.yonedaEquiv_comp, heRel_comp, Equiv.apply_symm_apply]
          have hres := hnat.trans preEdge.tgt_eq
          simpa [SimplicialObject.δ, hmap, internalHomQCat, ι] using hres
        have h1' := congrArg (SSet.unitHomEquiv _).symm h1
        rw [Equiv.symm_apply_apply] at h1'
        have hnat_u :
            (SSet.unitHomEquiv _).symm
              (((ihom X.obj).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
                (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
                  (SSet.yonedaEquiv eRelSimp))) =
            (SSet.unitHomEquiv _).symm
              (((ihom X.obj).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
                (SSet.yonedaEquiv eRelSimp)) ≫
              (ihom X.obj).map (relativeInternalHom W Q.obj).ι := by
          apply (SSet.unitHomEquiv _).injective; simp [SSet.unitHomEquiv]
        rw [hnat_u] at h1'
        have := congrArg MonoidalClosed.uncurry h1'
        rw [MonoidalClosed.uncurry_natural_right] at this
        simpa [ι, MonoidalClosed.curry', MonoidalClosed.uncurry_curry] using this }
  have heRel_eq : EdgeIsEquivalence eRel := by
    refine internalHomPointwiseEquivalence_general
      (Q := relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property W))
      eRel fun x ↦ ?_
    have hpt := hPreEdgeEq.map
      (internalHomEvaluationAtVertex X.obj ((ihom A).obj Q.obj) x)
    have hι_edge :
        ((SSet.Edge.mk' (SSet.yonedaEquiv
            (SSet.yonedaEquiv.symm eRel.edge ≫
              internalHomEvaluationAtVertex X.obj
                (relativeInternalHom W Q.obj : SSet.{u}) x))).map
            (relativeInternalHom W Q.obj).ι).edge =
        (preEdge.map
          (internalHomEvaluationAtVertex X.obj ((ihom A).obj Q.obj) x)).edge := by
      have h1 : SSet.yonedaEquiv.symm eRel.edge = eRelSimp :=
        Equiv.symm_apply_apply SSet.yonedaEquiv eRelSimp
      change (relativeInternalHom W Q.obj).ι.app (op ⦋1⦌) (SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm eRel.edge ≫
            internalHomEvaluationAtVertex X.obj
              (relativeInternalHom W Q.obj : SSet.{u}) x)) =
        (internalHomEvaluationAtVertex X.obj ((ihom A).obj Q.obj) x).app
          (op ⦋1⦌) preEdge.edge
      rw [h1, ← SSet.yonedaEquiv_comp, Category.assoc,
        ← internalHomEvaluationAtVertex_comp_map (relativeInternalHom W Q.obj).ι x,
        ← Category.assoc, heRel_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact fullSubcomplex_reflects_edgeIsEquivalence_local W Q.obj _
      (edgeIsEquivalence_of_edge_eq_local hι_edge hpt)
  exact twoIsoOfInternalHomEquivalenceEdge
    (X := X)
    (Y := relativeInternalHomQCat W Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property W))
    eRel heRel_eq

/-- **Marked functor-category equivalence from a bicategorical equivalence**:
if `Φ : E₁ ⟶ E₂` is a bicategorical equivalence between quasicategories with edge markings
`M₁` and `M₂` such that `Φ` preserves `M₁ → M₂` and reflects `InvertsMarkedEdges` (for any
`g : E₂.obj ⟶ Q.obj`, `InvertsMarkedEdges M₁ (Φ.hom ≫ g) → InvertsMarkedEdges M₂ g`), then
precomposition `relativeInternalHomPrecompQCatOfMarking Φ.hom hΦ Q : Fun_{M₂}(E₂, Q) ⟶ Fun_{M₁}(E₁, Q)`
is a bicategorical equivalence for every quasicategory `Q`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_bicategoricalEquivalence
    {E₁ E₂ : SSet.QCat.{u}} {M₁ : EdgeMarking E₁.obj} {M₂ : EdgeMarking E₂.obj}
    (Φ : E₁ ⟶ E₂)
    (hEquiv : IsBicategoricalEquivalence Φ)
    (hΦ : ∀ e : E₁.obj _⦋1⦌, M₁.marked e → M₂.marked (Φ.hom.app (op ⦋1⦌) e))
    (hReflect : ∀ (Q : SSet.QCat.{u}) (g : E₂.obj ⟶ Q.obj),
      InvertsMarkedEdges M₁ (Φ.hom ≫ g) → InvertsMarkedEdges M₂ g)
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking Φ.hom hΦ Q) := by
  obtain ⟨e, he⟩ := hEquiv
  subst he
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom E₁.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₂.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom M₁ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory M₁
  have : SSet.Quasicategory (relativeInternalHom M₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory M₂
  let R₁ := relativeInternalHomQCat M₁ Q.obj
    (@relativeInternalHom_quasicategory_of_quasicategory E₁.obj Q.obj Q.property M₁)
  let R₂ := relativeInternalHomQCat M₂ Q.obj
    (@relativeInternalHom_quasicategory_of_quasicategory E₂.obj Q.obj Q.property M₂)
  let H₁ := internalHomQCat E₁.obj Q.obj (@quasicategory_ihom E₁.obj Q.obj Q.property)
  let H₂ := internalHomQCat E₂.obj Q.obj (@quasicategory_ihom E₂.obj Q.obj Q.property)
  let ι₁ : R₁ ⟶ H₁ := ObjectProperty.homMk (relativeInternalHom M₁ Q.obj).ι
  let ι₂ : R₂ ⟶ H₂ := ObjectProperty.homMk (relativeInternalHom M₂ Q.obj).ι
  let F : R₂ ⟶ R₁ := relativeInternalHomPrecompQCatOfMarking e.hom.hom hΦ Q
  -- Lift `ι₁ ≫ internalHomPrecomp e.inv.hom Q.obj` into `R₂`.
  have hInvRange : SSet.Subcomplex.range
      ((relativeInternalHom M₁ Q.obj).ι ≫ internalHomPrecomp e.inv.hom Q.obj) ≤
        relativeInternalHom M₂ Q.obj := by
    rintro U _ ⟨s, rfl⟩ i
    have hnat : ((ihom E₂.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((relativeInternalHom M₁ Q.obj).ι ≫ internalHomPrecomp e.inv.hom Q.obj).app U s) =
        (internalHomPrecomp e.inv.hom Q.obj).app (op ⦋0⦌)
          ((relativeInternalHom M₁ Q.obj).ι.app (op ⦋0⦌)
            ((relativeInternalHom M₁ Q.obj : SSet.{u}).map
              (SimplexCategory.const ⦋0⦌ U.unop i).op s)) := by
      rw [← NatTrans.naturality_apply
        ((relativeInternalHom M₁ Q.obj).ι ≫ internalHomPrecomp e.inv.hom Q.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      rfl
    change InvertsMarkedEdges M₂ (internalHomVertexMap E₂.obj Q.obj
      (((ihom E₂.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((relativeInternalHom M₁ Q.obj).ι ≫ internalHomPrecomp e.inv.hom Q.obj).app U s)))
    rw [hnat, internalHomVertexMap_precomp]
    let v : ((ihom E₁.obj).obj Q.obj) _⦋0⦌ :=
      (relativeInternalHom M₁ Q.obj).ι.app (op ⦋0⦌)
        ((relativeInternalHom M₁ Q.obj : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ U.unop i).op s)
    have hv : InvertsMarkedEdges M₁ (internalHomVertexMap E₁.obj Q.obj v) :=
      ((relativeInternalHom M₁ Q.obj : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op s).property 0
    refine hReflect Q (e.inv.hom ≫ internalHomVertexMap E₁.obj Q.obj v) ?_
    let fQ : E₁ ⟶ Q := ObjectProperty.homMk (internalHomVertexMap E₁.obj Q.obj v)
    let α : fQ ≅ (e.hom ≫ e.inv) ≫ fQ :=
      (Bicategory.leftUnitor fQ).symm.trans (Bicategory.whiskerRightIso e.unit fQ)
    have hinv := invertsMarkedEdges_of_twoIso α hv
    simpa [fQ, Category.assoc] using hinv
  let G : R₁ ⟶ R₂ :=
    ObjectProperty.homMk
      (SSet.Subcomplex.lift
        ((relativeInternalHom M₁ Q.obj).ι ≫ internalHomPrecomp e.inv.hom Q.obj) hInvRange)
  have hFι : F ≫ ι₁ = ι₂ ≫ (ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj) : H₂ ⟶ H₁) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact relativeInternalHomPrecompOfMarking_comp_ι e.hom.hom hΦ Q
  have hGι : G ≫ ι₂ = ι₁ ≫ (ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj) : H₁ ⟶ H₂) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.Subcomplex.lift_ι _ hInvRange
  let p : H₂ ⟶ H₁ := ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj)
  let s : H₁ ⟶ H₂ := ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj)
  let eAmb := internalHomPrecompBicategoricalEquivalence e Q
  have heAmb_hom : eAmb.hom = p := rfl
  have heAmb_inv : eAmb.inv = s := rfl
  let _ : Category (R₂ ⟶ R₂) := SSet.QCat.bicategory.homCategory R₂ R₂
  let _ : Category (R₁ ⟶ R₁) := SSet.QCat.bicategory.homCategory R₁ R₁
  let _ : Category (R₂ ⟶ H₂) := SSet.QCat.bicategory.homCategory R₂ H₂
  let _ : Category (R₁ ⟶ H₁) := SSet.QCat.bicategory.homCategory R₁ H₁
  have hFGι : (F ≫ G) ≫ ι₂ = ι₂ ≫ (eAmb.hom ≫ eAmb.inv) := by
    rw [Category.assoc, hGι, ← Category.assoc, hFι, Category.assoc, heAmb_hom, heAmb_inv]
  have hGFι : (G ≫ F) ≫ ι₁ = ι₁ ≫ (eAmb.inv ≫ eAmb.hom) := by
    rw [Category.assoc, hFι, ← Category.assoc, hGι, Category.assoc, heAmb_hom, heAmb_inv]
  let αUnit : (𝟙 R₂) ≫ ι₂ ≅ (F ≫ G) ≫ ι₂ :=
    (eqToIso (by dsimp only [H₂]; rw [Category.id_comp, Category.comp_id])).trans
      ((Bicategory.whiskerLeftIso ι₂ eAmb.unit).trans (eqToIso hFGι.symm))
  let αCounit : (G ≫ F) ≫ ι₁ ≅ (𝟙 R₁) ≫ ι₁ :=
    (eqToIso hGFι).trans
      ((Bicategory.whiskerLeftIso ι₁ eAmb.counit).trans
        (eqToIso (by dsimp only [H₁]; rw [Category.comp_id, Category.id_comp])))
  let unitR : 𝟙 R₂ ≅ F ≫ G := twoIso_lift_relativeInternalHom M₂ Q (𝟙 R₂) (F ≫ G) αUnit
  let counitR : G ≫ F ≅ 𝟙 R₁ := twoIso_lift_relativeInternalHom M₁ Q (G ≫ F) (𝟙 R₁) αCounit
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unitR counitR, rfl⟩

/-- `IsWLocalizationEquivalence` packaging of
`isBicategoricalEquivalence_relativeInternalHomPrecomp_of_bicategoricalEquivalence`. -/
theorem isWLocalizationEquivalence_of_bicategoricalEquivalence
    {E₁ E₂ : SSet.QCat.{u}} {M₁ : EdgeMarking E₁.obj} {M₂ : EdgeMarking E₂.obj}
    (Φ : E₁ ⟶ E₂)
    (hEquiv : IsBicategoricalEquivalence Φ)
    (hΦ : ∀ e : E₁.obj _⦋1⦌, M₁.marked e → M₂.marked (Φ.hom.app (op ⦋1⦌) e))
    (hReflect : ∀ (Q : SSet.QCat.{u}) (g : E₂.obj ⟶ Q.obj),
      InvertsMarkedEdges M₁ (Φ.hom ≫ g) → InvertsMarkedEdges M₂ g) :
    IsWLocalizationEquivalence M₁ M₂ Φ.hom hΦ :=
  fun Q ↦ isBicategoricalEquivalence_relativeInternalHomPrecomp_of_bicategoricalEquivalence
    Φ hEquiv hΦ hReflect Q

end RelativeInternalHomPrecompOfBicategoricalEquiv

/-! ## Section 3: Unconditional Marked Localization from Fiberwise Equivalence of Left Fibrations -/

section LeftFibrationFiberwiseMarkedLocalization

/-- Map-level relative lifting of an inner `2`-horn `Λ[2, 1] → Δ[2]` for a `LeftFibration`. -/
lemma LeftFibration.liftHorn₂₁
    {X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p]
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
    LeftFibration.hasLiftingProperty p (by simp)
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

/-- **Unconditional reflection of `InvertsMarkedEdges` along a fiberwise equivalence of left
fibrations**: for ANY `LeftFibration`s `p₁ : E₁ ⟶ B.obj` and `p₂ : E₂ ⟶ B.obj`, ANY morphism
`Φ : E₁ ⟶ E₂` over `B` inducing a bicategorical equivalence on every fiber, and **ANY** edge
marking `W : EdgeMarking B.obj` (with no saturation or 2-out-of-3 assumptions on `W`), a functor
`g : E₂ ⟶ Q.obj` inverts `pullbackEdgeMarking W p₂` whenever `Φ ≫ g` inverts
`pullbackEdgeMarking W p₁`. -/
theorem invertsMarkedEdges_reflect_of_leftFibration_fiberwise
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (Φ : E₁ ⟶ E₂) (hΦp : Φ ≫ p₂ = p₁)
    (W : EdgeMarking B.obj)
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p₁ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback p₂ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩))
    (Q : SSet.QCat.{u}) (g : E₂ ⟶ Q.obj)
    (hg : InvertsMarkedEdges (pullbackEdgeMarking W p₁) (Φ ≫ g)) :
    InvertsMarkedEdges (pullbackEdgeMarking W p₂) g := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  intro m hm
  let y₀ : E₂ _⦋0⦌ := E₂.δ (1 : Fin 2) m
  let y₁ : E₂ _⦋0⦌ := E₂.δ (0 : Fin 2) m
  let b₀ : B.obj _⦋0⦌ := p₂.app (op ⦋0⦌) y₀
  let b₁ : B.obj _⦋0⦌ := p₂.app (op ⦋0⦌) y₁
  let w : B.obj _⦋1⦌ := p₂.app (op ⦋1⦌) m
  have hw_src : B.obj.δ (1 : Fin 2) w = b₀ :=
    (NatTrans.naturality_apply p₂ (SimplexCategory.δ (1 : Fin 2)).op m).symm
  have hw_tgt : B.obj.δ (0 : Fin 2) w = b₁ :=
    (NatTrans.naturality_apply p₂ (SimplexCategory.δ (0 : Fin 2)).op m).symm
  -- Step 1: Essential surjectivity on the fiber over `b₀` gives `x₀ ∈ E₁` over `b₀`
  -- and a vertical equivalence `α₀ : Φ(x₀) ⟶ y₀` in `fiber(p₂, b₀)`.
  have : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b₀)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b₀)).flip
  have : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b₀)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b₀)).flip
  have : SSet.KanComplex (pullback p₁ (endpointVertex B.obj b₀)) :=
    kanComplex_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b₀))
  have : SSet.KanComplex (pullback p₂ (endpointVertex B.obj b₀)) :=
    kanComplex_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b₀))
  let fFibHom : pullback p₁ (endpointVertex B.obj b₀) ⟶
      pullback p₂ (endpointVertex B.obj b₀) :=
    pullback.lift (pullback.fst p₁ (endpointVertex B.obj b₀) ≫ Φ)
      (pullback.snd p₁ (endpointVertex B.obj b₀))
      (by rw [Category.assoc, hΦp, pullback.condition])
  have hfFib : IsBicategoricalEquivalence
      (ObjectProperty.homMk fFibHom :
        (⟨pullback p₁ (endpointVertex B.obj b₀), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback p₂ (endpointVertex B.obj b₀), inferInstance⟩) := hfib b₀
  let e_eq := hfFib.choose
  have he_eq : e_eq.hom = ObjectProperty.homMk fFibHom := hfFib.choose_spec
  let ε := internalHomEdgeOfTwoIso e_eq.counit
  have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e_eq.counit
  let yPt : (Δ[0] : SSet.{u}) ⟶ pullback p₂ (endpointVertex B.obj b₀) :=
    pullback.lift (SSet.yonedaEquiv.symm y₀) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change b₀ = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀
      have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [h]; simp)
  let yFib : (pullback p₂ (endpointVertex B.obj b₀)) _⦋0⦌ := SSet.yonedaEquiv yPt
  let uFib := e_eq.inv.hom.app (op ⦋0⦌) yFib
  let x₀ : E₁ _⦋0⦌ := (pullback.fst p₁ (endpointVertex B.obj b₀)).app (op ⦋0⦌) uFib
  have hx₀_proj : p₁.app (op ⦋0⦌) x₀ = b₀ := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p₁) (g := endpointVertex B.obj b₀)) (op ⦋0⦌)) uFib
    change p₁.app (op ⦋0⦌) x₀ =
      (endpointVertex B.obj b₀).app (op ⦋0⦌)
        ((pullback.snd p₁ (endpointVertex B.obj b₀)).app (op ⦋0⦌) uFib) at hcond
    rw [hcond]
    change B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀ = b₀
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [h]; simp
  have hsrc : (pullback.fst p₂ (endpointVertex B.obj b₀)).app (op ⦋0⦌)
      ((e_eq.inv ≫ e_eq.hom).hom.app (op ⦋0⦌) yFib) = Φ.app (op ⦋0⦌) x₀ := by
    rw [he_eq]
    change (fFibHom ≫ pullback.fst p₂ (endpointVertex B.obj b₀)).app (op ⦋0⦌) uFib = _
    rw [pullback.lift_fst]; rfl
  have htgt : (pullback.fst p₂ (endpointVertex B.obj b₀)).app (op ⦋0⦌) yFib = y₀ := by
    have h : yPt ≫ pullback.fst p₂ (endpointVertex B.obj b₀) = SSet.yonedaEquiv.symm y₀ :=
      pullback.lift_fst _ _ _
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp] at h'
    exact h'.trans (Equiv.apply_symm_apply SSet.yonedaEquiv y₀)
  let α₀Edge : SSet.Edge (Φ.app (op ⦋0⦌) x₀) y₀ :=
    SSet.Edge.castEndpoints hsrc.symm htgt.symm
      ((internalHomEdgeApp ε yFib).map (pullback.fst p₂ (endpointVertex B.obj b₀)))
  have hα₀_eq : EdgeIsEquivalence α₀Edge :=
    ((internalHomEdgeApp_isEquivalence ε hε yFib).map _).castEndpoints hsrc.symm htgt.symm
  have hα₀_proj : p₂.app (op ⦋1⦌) α₀Edge.edge = B.obj.σ (0 : Fin 1) b₀ := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p₂) (g := endpointVertex B.obj b₀)) (op ⦋1⦌))
      (internalHomEdgeApp ε yFib).edge
    simp only [NatTrans.comp_app, types_comp_apply] at hcond
    have hα₀_edge : α₀Edge.edge =
        (pullback.fst p₂ (endpointVertex B.obj b₀)).app (op ⦋1⦌)
          (internalHomEdgeApp ε yFib).edge :=
      SSet.Edge.castEndpoints_edge _ _ _
    rw [hα₀_edge, hcond]
    change B.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b₀ =
      B.obj.map (SimplexCategory.σ (0 : Fin 1)).op b₀
    have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    rw [h]
  -- Step 2: Lift `w : b₀ ⟶ b₁` along `LeftFibration p₁` starting at `x₀` to `em : E₁ _⦋1⦌`
  -- with `p₁(em) = w` on the nose, hence `(pullbackEdgeMarking W p₁).marked em`.
  let wEdge : SSet.Edge (p₁.app (op ⦋0⦌) x₀) b₁ :=
    { edge := w
      src_eq := hw_src.trans hx₀_proj.symm
      tgt_eq := hw_tgt }
  obtain ⟨em, hem_src, hem_proj⟩ := LeftFibration.exists_edge_lift_source p₁ x₀ wEdge
  have hem_marked : (pullbackEdgeMarking W p₁).marked em := by
    change W.marked (p₁.app (op ⦋1⦌) em)
    rw [hem_proj]
    exact hm
  have hΦem_g_eq : EdgeIsEquivalence ((SSet.Edge.mk' em).map (Φ ≫ g)) := hg em hem_marked
  -- Step 3: Fill inner horn `Λ[2, 1]` in `E₂` with `d₂ = α₀`, `d₀ = m` over `s₀(w)`.
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ E₂ := SSet.yonedaEquiv.symm α₀Edge.edge
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ E₂ := SSet.yonedaEquiv.symm m
  let b₂₁ : (Δ[2] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm (B.obj.σ (0 : Fin 2) w)
  have hcompat₁ : SSet.stdSimplex.δ 0 ≫ f₀₁ = SSet.stdSimplex.δ 1 ≫ f₁₂ := by
    apply SSet.yonedaEquiv.injective
    change E₂.δ (0 : Fin 2) α₀Edge.edge = E₂.δ (1 : Fin 2) m
    exact α₀Edge.tgt_eq
  have hb₀₁₁ : f₀₁ ≫ p₂ = SSet.stdSimplex.δ 2 ≫ b₂₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change p₂.app (op ⦋1⦌) α₀Edge.edge = B.obj.δ (2 : Fin 3) (B.obj.σ (0 : Fin 2) w)
    rw [hα₀_proj, ← hw_src]
    change B.obj.map (SimplexCategory.σ (0 : Fin 1)).op (B.obj.map (SimplexCategory.δ (1 : Fin 2)).op w) =
      B.obj.map (SimplexCategory.δ (2 : Fin 3)).op (B.obj.map (SimplexCategory.σ (0 : Fin 2)).op w)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    have h : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) =
        SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    rw [h]
  have hb₁₂₁ : f₁₂ ≫ p₂ = SSet.stdSimplex.δ 0 ≫ b₂₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change w = B.obj.δ (0 : Fin 3) (B.obj.σ (0 : Fin 2) w)
    change w = B.obj.map (SimplexCategory.δ (0 : Fin 3)).op (B.obj.map (SimplexCategory.σ (0 : Fin 2)).op w)
    rw [← Functor.map_comp_apply, ← op_comp]
    have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [h]; simp
  obtain ⟨σ₁Map, hσ₁_d2, hσ₁_d0, hσ₁_proj⟩ :=
    LeftFibration.liftHorn₂₁ p₂ f₀₁ f₁₂ hcompat₁ b₂₁ hb₀₁₁ hb₁₂₁
  let σ₁ : E₂ _⦋2⦌ := SSet.yonedaEquiv σ₁Map
  let hMap : (Δ[1] : SSet.{u}) ⟶ E₂ := SSet.stdSimplex.δ 1 ≫ σ₁Map
  -- Step 4: Fill left horn `Λ[2, 0]` in `E₂` with `d₂ = Φ(em)`, `d₁ = h` over `s₁(w)`.
  let f₀₁' : (Δ[1] : SSet.{u}) ⟶ E₂ := SSet.yonedaEquiv.symm (Φ.app (op ⦋1⦌) em)
  let b₂₀ : (Δ[2] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm (B.obj.σ (1 : Fin 2) w)
  have hcompat₂ : SSet.stdSimplex.δ 1 ≫ f₀₁' = SSet.stdSimplex.δ 1 ≫ hMap := by
    apply SSet.yonedaEquiv.injective
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ f₀₁') = Φ.app (op ⦋0⦌) x₀ := by
      change E₂.map (SimplexCategory.δ (1 : Fin 2)).op (Φ.app (op ⦋1⦌) em) = Φ.app (op ⦋0⦌) x₀
      rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (1 : Fin 2)).op em]
      exact congrArg (Φ.app (op ⦋0⦌)) hem_src
    have h2 : SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ hMap) = Φ.app (op ⦋0⦌) x₀ := by
      have hfac : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
        change SSet.stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1) =
          SSet.stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)
        congr 1; ext i; fin_cases i; rfl
      change SSet.yonedaEquiv ((SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1) ≫ σ₁Map) = _
      rw [hfac, Category.assoc, hσ₁_d2]
      exact α₀Edge.src_eq
    exact h1.trans h2.symm
  have hb₀₁₂ : f₀₁' ≫ p₂ = SSet.stdSimplex.δ 2 ≫ b₂₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (Φ ≫ p₂).app (op ⦋1⦌) em = B.obj.δ (2 : Fin 3) (B.obj.σ (1 : Fin 2) w)
    rw [hΦp, hem_proj]
    change w = B.obj.map (SimplexCategory.δ (2 : Fin 3)).op (B.obj.map (SimplexCategory.σ (1 : Fin 2)).op w)
    rw [← Functor.map_comp_apply, ← op_comp]
    have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [h]; simp
  have hb₀₂₂ : hMap ≫ p₂ = SSet.stdSimplex.δ 1 ≫ b₂₀ := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ (σ₁Map ≫ p₂)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ b₂₀)
    rw [hσ₁_proj]
    change B.obj.map (SimplexCategory.δ (1 : Fin 3)).op (B.obj.map (SimplexCategory.σ (0 : Fin 2)).op w) =
      B.obj.map (SimplexCategory.δ (1 : Fin 3)).op (B.obj.map (SimplexCategory.σ (1 : Fin 2)).op w)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    have h1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    have h2 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [h1, h2]
  obtain ⟨σ₂Map, hσ₂_d2, hσ₂_d1, hσ₂_proj⟩ :=
    LeftFibration.liftHorn₂₀ p₂ f₀₁' hMap hcompat₂ b₂₀ hb₀₁₂ hb₀₂₂
  let σ₂ : E₂ _⦋2⦌ := SSet.yonedaEquiv σ₂Map
  -- Step 5: `α₁ := d₀ σ₂` lies over `s₀(b₁)` (an identity in `B`), hence is an equivalence in `E₂`!
  let α₁ : E₂ _⦋1⦌ := E₂.δ (0 : Fin 3) σ₂
  have hα₁_proj : p₂.app (op ⦋1⦌) α₁ = B.obj.σ (0 : Fin 1) b₁ := by
    have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ (σ₂Map ≫ p₂) = SSet.stdSimplex.δ (0 : Fin 3) ≫ b₂₀ :=
      congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) hσ₂_proj
    have h' := congrArg SSet.yonedaEquiv h
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_comp_local,
      yonedaEquiv_δ_comp_local, Equiv.apply_symm_apply] at h'
    rw [h', ← hw_tgt]
    change B.obj.map (SimplexCategory.δ (0 : Fin 3)).op (B.obj.map (SimplexCategory.σ (1 : Fin 2)).op w) =
      B.obj.map (SimplexCategory.σ (0 : Fin 1)).op (B.obj.map (SimplexCategory.δ (0 : Fin 2)).op w)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    have hc : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    rw [hc]
  have hα₁_eq : EdgeIsEquivalence (SSet.Edge.mk' α₁) := by
    apply LeftFibration.edgeIsEquivalence_of_map p₂ (SSet.Edge.mk' α₁)
    have hid : EdgeIsEquivalence (SSet.Edge.id b₁) := by
      change IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj B.obj) b₁))
      rw [SSet.Truncated.HomotopyCategory.homMk_id]
      infer_instance
    exact edgeIsEquivalence_of_edge_eq_local (e' := SSet.Edge.id b₁) hα₁_proj hid
  -- Step 6: Transfer through `g : E₂ ⟶ Q.obj` and apply 2-out-of-3 on `g(σ₂)` and `g(σ₁)`.
  have hcomp_simplex : ∀ (τ : Q.obj _⦋2⦌),
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) τ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) τ)) := by
    intro τ h2 h0
    let e0 := SSet.Edge.castEndpoints
      (by
        change Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      rfl (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) τ))
    let e1 := SSet.Edge.castEndpoints
      (by
        change Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      (by
        change Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) τ))
    have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)) e0 e1 :=
      { simplex := τ
        d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
        d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
        d₂ := rfl }
    have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)).toTruncated) := h2
    have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) := h0.castEndpoints _ _
    have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
    have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := by
      rw [← hcomp]; exact IsIso.comp_isIso
    exact edgeIsEquivalence_of_edge_eq_local (by simp [e1]) h1'
  have hcancel_left_simplex : ∀ (τ : Q.obj _⦋2⦌),
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) τ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) τ)) := by
    intro τ h2 h1
    let e0 := SSet.Edge.castEndpoints
      (by
        change Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      rfl (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) τ))
    let e1 := SSet.Edge.castEndpoints
      (by
        change Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      (by
        change Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op τ) =
          Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op τ)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [h])
      (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) τ))
    have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)) e0 e1 :=
      { simplex := τ
        d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
        d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
        d₂ := rfl }
    have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)).toTruncated) := h2
    have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := h1.castEndpoints _ _
    have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
    rw [← hcomp] at h1'
    have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) :=
      IsIso.of_isIso_comp_left
        (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)).toTruncated)
        _
    exact edgeIsEquivalence_of_edge_eq_local (by simp [e0]) h0'
  -- Apply `hcomp_simplex` to `g(σ₂)` to get `g(d₁ σ₂) = g(h)` is an equivalence.
  have hgσ₂_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (g.app (op ⦋2⦌) σ₂))) := by
    have heq : Q.obj.δ (2 : Fin 3) (g.app (op ⦋2⦌) σ₂) =
        ((SSet.Edge.mk' em).map (Φ ≫ g)).edge := by
      change Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op (g.app (op ⦋2⦌) σ₂) = _
      rw [← NatTrans.naturality_apply g (SimplexCategory.δ (2 : Fin 3)).op σ₂]
      have h : E₂.δ (2 : Fin 3) σ₂ = Φ.app (op ⦋1⦌) em := by
        have := congrArg SSet.yonedaEquiv hσ₂_d2
        rw [yonedaEquiv_δ_comp_local, Equiv.apply_symm_apply] at this
        exact this
      change g.app (op ⦋1⦌) (E₂.δ (2 : Fin 3) σ₂) = g.app (op ⦋1⦌) (Φ.app (op ⦋1⦌) em)
      rw [h]
    exact edgeIsEquivalence_of_edge_eq_local heq hΦem_g_eq
  have hgσ₂_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (g.app (op ⦋2⦌) σ₂))) := by
    have heq : Q.obj.δ (0 : Fin 3) (g.app (op ⦋2⦌) σ₂) = ((SSet.Edge.mk' α₁).map g).edge :=
      (NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 3)).op σ₂).symm
    exact edgeIsEquivalence_of_edge_eq_local heq (hα₁_eq.map g)
  have hgσ₂_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (g.app (op ⦋2⦌) σ₂))) :=
    hcomp_simplex (g.app (op ⦋2⦌) σ₂) hgσ₂_d2 hgσ₂_d0
  -- Now apply `hcancel_left_simplex` to `g(σ₁)` to get `g(m)` is an equivalence!
  have hgσ₁_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (g.app (op ⦋2⦌) σ₁))) := by
    have heq : Q.obj.δ (2 : Fin 3) (g.app (op ⦋2⦌) σ₁) = (α₀Edge.map g).edge := by
      change Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op (g.app (op ⦋2⦌) σ₁) = _
      rw [← NatTrans.naturality_apply g (SimplexCategory.δ (2 : Fin 3)).op σ₁]
      have h : E₂.δ (2 : Fin 3) σ₁ = α₀Edge.edge := by
        have := congrArg SSet.yonedaEquiv hσ₁_d2
        rw [yonedaEquiv_δ_comp_local, Equiv.apply_symm_apply] at this
        exact this
      change g.app (op ⦋1⦌) (E₂.δ (2 : Fin 3) σ₁) = g.app (op ⦋1⦌) α₀Edge.edge
      rw [h]
    exact edgeIsEquivalence_of_edge_eq_local heq (hα₀_eq.map g)
  have hgσ₁_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (g.app (op ⦋2⦌) σ₁))) := by
    have heq : Q.obj.δ (1 : Fin 3) (g.app (op ⦋2⦌) σ₁) =
        Q.obj.δ (1 : Fin 3) (g.app (op ⦋2⦌) σ₂) := by
      change Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op (g.app (op ⦋2⦌) σ₁) =
        Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op (g.app (op ⦋2⦌) σ₂)
      rw [← NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 3)).op σ₁,
        ← NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 3)).op σ₂]
      have h : E₂.δ (1 : Fin 3) σ₂ = E₂.δ (1 : Fin 3) σ₁ := by
        have := congrArg SSet.yonedaEquiv hσ₂_d1
        rw [yonedaEquiv_δ_comp_local, yonedaEquiv_δ_comp_local] at this
        exact this
      exact congrArg (g.app (op ⦋1⦌)) h.symm
    exact edgeIsEquivalence_of_edge_eq_local
      (e' := SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (g.app (op ⦋2⦌) σ₂))) heq hgσ₂_d1
  have hgσ₁_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (g.app (op ⦋2⦌) σ₁))) :=
    hcancel_left_simplex (g.app (op ⦋2⦌) σ₁) hgσ₁_d2 hgσ₁_d1
  have hgm : ((SSet.Edge.mk' m).map g).edge = Q.obj.δ (0 : Fin 3) (g.app (op ⦋2⦌) σ₁) := by
    change _ = Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op (g.app (op ⦋2⦌) σ₁)
    rw [← NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 3)).op σ₁]
    have h : E₂.δ (0 : Fin 3) σ₁ = m := by
      have := congrArg SSet.yonedaEquiv hσ₁_d0
      rw [yonedaEquiv_δ_comp_local, Equiv.apply_symm_apply] at this
      exact this
    change g.app (op ⦋1⦌) m = g.app (op ⦋1⦌) (E₂.δ (0 : Fin 3) σ₁)
    rw [h]
  exact edgeIsEquivalence_of_edge_eq_local
    (e' := SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (g.app (op ⦋2⦌) σ₁))) hgm hgσ₁_d0

/-- **Unconditional marked functor-category equivalence from fiberwise equivalence of left
fibrations**: if `p₁ : E₁ ⟶ B.obj` and `p₂ : E₂ ⟶ B.obj` are `LeftFibration`s over a quasicategory
`B`, `Φ : E₁ ⟶ E₂` satisfies `Φ ≫ p₂ = p₁` and induces a bicategorical equivalence on every fiber
`fiber(p₁, b) ⟶ fiber(p₂, b)`, and `W : EdgeMarking B.obj` is **any** edge marking on `B`, then
precomposition along `Φ` induces a bicategorical equivalence
`Fun_{p₂⁻¹W}(E₂, Q) ⟶ Fun_{p₁⁻¹W}(E₁, Q)` for every quasicategory `Q`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_leftFibration_fiberwise
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (Φ : E₁ ⟶ E₂) (hΦp : Φ ≫ p₂ = p₁)
    (W : EdgeMarking B.obj)
    (hΦm : ∀ e : E₁ _⦋1⦌,
      (pullbackEdgeMarking W p₁).marked e →
        (pullbackEdgeMarking W p₂).marked (Φ.app (op ⦋1⦌) e))
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p₁ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback p₂ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking W p₁)
        (WY := pullbackEdgeMarking W p₂)
        Φ hΦm Q) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_bicategoricalEquivalence
    (ObjectProperty.homMk Φ : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)
    (isBicategoricalEquivalence_of_leftFibration_fiberwise_sset p₁ p₂ Φ hΦp hfib)
    hΦm
    (invertsMarkedEdges_reflect_of_leftFibration_fiberwise p₁ p₂ Φ hΦp W hfib)
    Q

/-- `IsWLocalizationEquivalence` packaging of
`isBicategoricalEquivalence_relativeInternalHomPrecomp_of_leftFibration_fiberwise`. -/
theorem isWLocalizationEquivalence_of_leftFibration_fiberwise
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (Φ : E₁ ⟶ E₂) (hΦp : Φ ≫ p₂ = p₁)
    (W : EdgeMarking B.obj)
    (hΦm : ∀ e : E₁ _⦋1⦌,
      (pullbackEdgeMarking W p₁).marked e →
        (pullbackEdgeMarking W p₂).marked (Φ.app (op ⦋1⦌) e))
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p₁ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback p₂ (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩)) :
    IsWLocalizationEquivalence (pullbackEdgeMarking W p₁) (pullbackEdgeMarking W p₂) Φ hΦm :=
  fun Q ↦ isBicategoricalEquivalence_relativeInternalHomPrecomp_of_leftFibration_fiberwise
    p₁ p₂ Φ hΦp W hΦm hfib Q

end LeftFibrationFiberwiseMarkedLocalization

/-! ## Section 4: Metrizable DG Path Under-Slice Bridge -/

section MetrizableDGPathUnderSliceBridge

open MetrizableBoundedComplexes

/-- The target projection `dgPathUnderSlicePullbackProj K : dgPathUnderSlicePullback K ⟶ nerve ComplexCategory`
is a `LeftFibration` (as a pullback of the under-slice left fibration of
`directDGHomotopyCoherentNerve`). -/
instance dgPathUnderSlicePullbackProj_leftFibration (K : ComplexCategory) :
    LeftFibration (dgPathUnderSlicePullbackProj K) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  exact leftFibration_of_isPullback (IsPullback.of_hasPullback
    metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)))

/-- **5-line plug-in for Obligation A**: if `dgPathUnderSliceComparison K` factors through ANY
intermediate `LeftFibration p : E ⟶ nerve ComplexCategory` as `dgPathUnderSliceComparison K = j ≫ Φ`,
where `j : dgOrdinaryUnderSlice K ⟶ E` is a `W`-localization equivalence over `nerve ComplexCategory`
and `Φ : E ⟶ dgPathUnderSlicePullback K` is a fiberwise bicategorical equivalence over
`nerve ComplexCategory`, then `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence
for every quasicategory `Q`. -/
theorem dgPathUnderSliceComparison_isWLocalizationEquivalence_of_leftFibration_factorization
    (K : ComplexCategory) (Q : SSet.QCat.{1})
    {E : SSet.{1}} (p : E ⟶ CategoryTheory.nerve ComplexCategory) [LeftFibration p]
    (j : dgOrdinaryUnderSlice K ⟶ E)
    (Φ : E ⟶ dgPathUnderSlicePullback K)
    (hΦp : Φ ≫ dgPathUnderSlicePullbackProj K = p)
    (hfac : dgPathUnderSliceComparison K = j ≫ Φ)
    (hj_eq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := dgOrdinaryUnderSliceMarking K)
        (WY := pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking p)
        j (fun e he ↦ by
          change chainHomotopyEquivalenceEdgeMarking.marked ((j ≫ p).app (op ⦋1⦌) e)
          have hjp : j ≫ p = dgOrdinaryUnderSliceProj K := by
            rw [← hΦp, ← Category.assoc, ← hfac, dgPathUnderSliceComparison_comp_proj]
          change chainHomotopyEquivalenceEdgeMarking.marked ((dgOrdinaryUnderSliceProj K).app (op ⦋1⦌) e) at he
          rw [hjp]; exact he) Q))
    (hfib : ∀ L : (CategoryTheory.nerve ComplexCategory) _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{1}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p (endpointVertex (CategoryTheory.nerve ComplexCategory) L)) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback p (endpointVertex (CategoryTheory.nerve ComplexCategory) L)).flip
      have : LeftFibration (pullback.snd (dgPathUnderSlicePullbackProj K)
          (endpointVertex (CategoryTheory.nerve ComplexCategory) L)) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback (dgPathUnderSlicePullbackProj K)
            (endpointVertex (CategoryTheory.nerve ComplexCategory) L)).flip
      have : SSet.KanComplex (pullback p (endpointVertex (CategoryTheory.nerve ComplexCategory) L)) :=
        kanComplex_of_leftFibration
          (pullback.snd p (endpointVertex (CategoryTheory.nerve ComplexCategory) L))
      have : SSet.KanComplex (pullback (dgPathUnderSlicePullbackProj K)
          (endpointVertex (CategoryTheory.nerve ComplexCategory) L)) :=
        kanComplex_of_leftFibration
          (pullback.snd (dgPathUnderSlicePullbackProj K)
            (endpointVertex (CategoryTheory.nerve ComplexCategory) L))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst p (endpointVertex (CategoryTheory.nerve ComplexCategory) L) ≫ Φ)
            (pullback.snd p (endpointVertex (CategoryTheory.nerve ComplexCategory) L))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p (endpointVertex (CategoryTheory.nerve ComplexCategory) L), inferInstance⟩ :
              SSet.QCat.{1}) ⟶
            ⟨pullback (dgPathUnderSlicePullbackProj K)
              (endpointVertex (CategoryTheory.nerve ComplexCategory) L), inferInstance⟩)) :
    IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q) := by
  have hΦm : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking p).marked e →
        (dgPathUnderSlicePullbackMarking K).marked (Φ.app (op ⦋1⦌) e) := by
    intro e he
    change chainHomotopyEquivalenceEdgeMarking.marked
      ((Φ ≫ dgPathUnderSlicePullbackProj K).app (op ⦋1⦌) e)
    rw [hΦp]; exact he
  have hΦ_eq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking p)
        (WY := dgPathUnderSlicePullbackMarking K) Φ hΦm Q) :=
    isBicategoricalEquivalence_relativeInternalHomPrecomp_of_leftFibration_fiberwise
      (B := ⟨CategoryTheory.nerve ComplexCategory, inferInstance⟩)
      p (dgPathUnderSlicePullbackProj K) Φ hΦp chainHomotopyEquivalenceEdgeMarking hΦm hfib Q
  have hcomp_eq :
      relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking p)
          (WY := dgPathUnderSlicePullbackMarking K) Φ hΦm Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := dgOrdinaryUnderSliceMarking K)
          (WY := pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking p)
          j (fun e he ↦ by
            change chainHomotopyEquivalenceEdgeMarking.marked ((j ≫ p).app (op ⦋1⦌) e)
            have hjp : j ≫ p = dgOrdinaryUnderSliceProj K := by
              rw [← hΦp, ← Category.assoc, ← hfac, dgPathUnderSliceComparison_comp_proj]
            change chainHomotopyEquivalenceEdgeMarking.marked ((dgOrdinaryUnderSliceProj K).app (op ⦋1⦌) e) at he
            rw [hjp]; exact he) Q =
      dgPathUnderSliceComparisonPrecomp K Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (dgOrdinaryUnderSliceMarking K) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, dgPathUnderSliceComparisonPrecomp,
      ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, ← hfac]
    exact (relativeInternalHomPrecompOfMarking_comp_ι _ _ Q).symm
  rw [← hcomp_eq]
  exact hΦ_eq.comp hj_eq

end MetrizableDGPathUnderSliceBridge

end Infinity
end LeanLCAExactChallenge
