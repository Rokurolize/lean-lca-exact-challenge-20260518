/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.SSetDiagonalFiltrationBridge
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatAcyclicIsofibrationFactorization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationStability
import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization

/-!
# General Bisimplicial Left-Fibration Cotensor Bridge for `W`-Localizations

Let `B : SSet.QCat.{u}` carry an arbitrary edge marking `W : EdgeMarking B.obj`, and let
`π : E ⟶ B.obj` be a `LeftFibration`. This file constructs the fiberwise cotensor bisimplicial
set `leftFibrationCotensorBiSSet π : SimplexCategoryᵒᵖ ⥤ SSet.{u}` and proves a completely
general bisimplicial fiberwise-recognition theorem for `W`-localizations without requiring the
source diagonal `bisimplicialDiagonal X ⟶ B.obj` to be a `LeftFibration`:

1. **Section 1 (`LeftFibrationCotensorBiSSet`)**:
   - `leftFibrationCotensorBiSSet π` with `(q, p)`-simplices
     `{ (σ : Δ[p] ⟶ B, τ : Δ[p] ⊗ Δ[q] ⟶ E) // τ ≫ π = fst ≫ σ }`.
   - Canonical projection `leftFibrationCotensorProj π`, inclusion `leftFibrationCotensorIncl π`,
     levelwise `0`-evaluation `leftFibrationCotensorEvalZero π q`, and diagonal evaluation
     `leftFibrationCotensorDiagEval π` satisfying `diag(i) ≫ diagEval = 𝟙 E`.
2. **Section 2 (`CotensorTrivialFibrationAndDiagEval`)**:
   - `leftFibrationCotensorEvalZero_mem_monomorphisms_rlp`: for every `q`, `eval_0` is a trivial
     Kan fibration (`(monomorphisms SSet.{u}).rlp`) via `(∂Δ[m] ↪ Δ[m]) □ ({0} ↪ Δ[q])`.
   - `leftFibrationCotensorDiagIncl_isWLocalizationEquivalence` and
     `leftFibrationCotensorDiagEval_isWLocalizationEquivalence`: both `diag(i)` and `diagEval`
     are `W`-localization equivalences for **every** edge marking `W` on `B`.
3. **Section 3 (`BisimplicialTransposeSigmaAndRowFibers`)**:
   - `bisimplicialTranspose`, `sigmaSSet`, `sigmaSSet_isBicategoricalEquivalence`, and
     `bisimplicialRowFiber`.
   - `leftFibrationCotensorRowFiberEvalZero_mem_monomorphisms_rlp` and
     `leftFibrationCotensorRowFiberEvalZero_isBicategoricalEquivalence`.
4. **Section 4 (`BisimplicialLeftFibrationFiberwiseBridge`)**:
   - `isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise`,
     `isWLocalizationEquivalence_diagPhi_of_leftFibration_bisimplicial_fiberwise`, and
     `isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise_evalZero`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MorphismProperty
open scoped Bicategory MonoidalCategory MonoidalClosed SSet.modelCategoryQuillen

/-! ## Local Helpers -/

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
  have heq : e = e' := by cases e; cases e'; congr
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

private lemma edgeIsEquivalence_simplex_comp_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (τ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ)) := by
  let e0 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    rfl (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ))
  let e1 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ))
  have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)) e0 e1 :=
    { simplex := τ
      d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
      d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
      d₂ := rfl }
  have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)).toTruncated) := h2
  have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) := h0.castEndpoints _ _
  have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
  have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := by
    rw [← hcomp]; exact IsIso.comp_isIso
  exact edgeIsEquivalence_of_edge_eq_local (e' := e1) (by simp [e1]) h1'

private lemma edgeIsEquivalence_simplex_cancel_left_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (τ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ)) := by
  let e0 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    rfl (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ))
  let e1 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ))
  have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)) e0 e1 :=
    { simplex := τ
      d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
      d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
      d₂ := rfl }
  have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)).toTruncated) := h2
  have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := h1.castEndpoints _ _
  have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
  rw [← hcomp] at h1'
  have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) :=
    IsIso.of_isIso_comp_left
      (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)).toTruncated) _
  exact edgeIsEquivalence_of_edge_eq_local (e' := e0) (by simp [e0]) h0'

private lemma edgeIsEquivalence_simplex_cancel_right_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (τ : Q _⦋2⦌)
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)) := by
  let e0 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    rfl (SSet.Edge.mk' (Q.δ (0 : Fin 3) τ))
  let e1 := SSet.Edge.castEndpoints
    (by
      change Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (2 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (1 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (by
      change Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (0 : Fin 3)).op τ) =
        Q.map (SimplexCategory.δ (0 : Fin 2)).op (Q.map (SimplexCategory.δ (1 : Fin 3)).op τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
        ext a; fin_cases a; rfl
      rw [h])
    (SSet.Edge.mk' (Q.δ (1 : Fin 3) τ))
  have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)) e0 e1 :=
    { simplex := τ
      d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
      d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
      d₂ := rfl }
  have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) := h0.castEndpoints _ _
  have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := h1.castEndpoints _ _
  have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
  rw [← hcomp] at h1'
  exact IsIso.of_isIso_comp_right
    (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ (2 : Fin 3) τ)).toTruncated)
    (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated)

/-- The minimal edge marking on a simplicial set `A` (only identity/degenerate edges marked). -/
def minimalEdgeMarking (A : SSet.{u}) : EdgeMarking A where
  marked e := ∃ x : A _⦋0⦌, e = (SSet.Edge.id x).edge
  id_marked x := ⟨x, rfl⟩

lemma minimalEdgeMarking_maps {X Y : SSet.{u}} (f : X ⟶ Y) :
    ∀ e : X _⦋1⦌, (minimalEdgeMarking X).marked e →
      (minimalEdgeMarking Y).marked (f.app (op ⦋1⦌) e) := by
  rintro e ⟨x, rfl⟩
  refine ⟨f.app (op ⦋0⦌) x, ?_⟩
  change f.app (op ⦋1⦌) (X.σ 0 x) = Y.σ 0 (f.app (op ⦋0⦌) x)
  have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ (0 : Fin 1)).op) x
  simp only [types_comp_apply] at h
  exact h

lemma invertsMarkedEdges_minimalEdgeMarking {A Q : SSet.{u}} [SSet.Quasicategory Q] (F : A ⟶ Q) :
    InvertsMarkedEdges (minimalEdgeMarking A) F := by
  rintro e ⟨x, rfl⟩
  have heq : ((SSet.Edge.mk' (SSet.Edge.id x).edge).map F).edge =
      (SSet.Edge.id (F.app (op ⦋0⦌) x)).edge := by
    change F.app (op ⦋1⦌) (A.σ 0 x) = Q.σ 0 (F.app (op ⦋0⦌) x)
    have h := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 1)).op) x
    simp only [types_comp_apply] at h
    exact h
  exact edgeIsEquivalence_of_edge_eq_local heq (edgeIsEquivalence_id (F.app (op ⦋0⦌) x))

/-- Canonical isomorphism `relativeInternalHom (minimalEdgeMarking A) Q ≅ (ihom A).obj Q`. -/
def relativeInternalHomMinimalIso (A Q : SSet.{u}) [SSet.Quasicategory Q] :
    (relativeInternalHom (minimalEdgeMarking A) Q : SSet.{u}) ≅ (ihom A).obj Q where
  hom := (relativeInternalHom (minimalEdgeMarking A) Q).ι
  inv := SSet.Subcomplex.lift (𝟙 ((ihom A).obj Q)) (by
    rintro U _ ⟨x, rfl⟩ i
    exact invertsMarkedEdges_minimalEdgeMarking _)
  hom_inv_id := by
    apply (cancel_mono (relativeInternalHom (minimalEdgeMarking A) Q).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [SSet.Subcomplex.lift_ι]

/-- For `minimalEdgeMarking`, `relativeInternalHomPrecompQCatOfMarking` is a bicategorical
equivalence iff `internalHomPrecomp` is a bicategorical equivalence. -/
lemma isBicategoricalEquivalence_internalHomPrecomp_iff_minimalMarking
    {X Y : SSet.{u}} (f : X ⟶ Y) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance) ↔
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := minimalEdgeMarking X) (WY := minimalEdgeMarking Y)
        f (minimalEdgeMarking_maps f) Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom (minimalEdgeMarking X) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory (minimalEdgeMarking X)
  have : SSet.Quasicategory (relativeInternalHom (minimalEdgeMarking Y) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory (minimalEdgeMarking Y)
  let eX : relativeInternalHomQCat (minimalEdgeMarking X) Q.obj inferInstance ≅
      internalHomQCat X Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (relativeInternalHomMinimalIso X Q.obj).hom
      inv := ObjectProperty.homMk (relativeInternalHomMinimalIso X Q.obj).inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (relativeInternalHomMinimalIso X Q.obj).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (relativeInternalHomMinimalIso X Q.obj).inv_hom_id }
  let eY : relativeInternalHomQCat (minimalEdgeMarking Y) Q.obj inferInstance ≅
      internalHomQCat Y Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (relativeInternalHomMinimalIso Y Q.obj).hom
      inv := ObjectProperty.homMk (relativeInternalHomMinimalIso Y Q.obj).inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (relativeInternalHomMinimalIso Y Q.obj).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (relativeInternalHomMinimalIso Y Q.obj).inv_hom_id }
  have hsq : relativeInternalHomPrecompQCatOfMarking
        (WX := minimalEdgeMarking X) (WY := minimalEdgeMarking Y)
        f (minimalEdgeMarking_maps f) Q ≫ eX.hom =
      eY.hom ≫ (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact relativeInternalHomPrecompOfMarking_comp_ι f (minimalEdgeMarking_maps f) Q
  constructor
  · intro h
    have h1 : IsBicategoricalEquivalence (eY.hom ≫
        (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
          internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance) ≫
        eX.inv) :=
      (isBicategoricalEquivalence_of_strictIso eY).comp
        (h.comp (isBicategoricalEquivalence_of_strictIso eX.symm))
    have heq : eY.hom ≫
        (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
          internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance) ≫
        eX.inv =
      relativeInternalHomPrecompQCatOfMarking
        (WX := minimalEdgeMarking X) (WY := minimalEdgeMarking Y)
        f (minimalEdgeMarking_maps f) Q := by
      rw [← Category.assoc, ← hsq, Category.assoc, eX.hom_inv_id, Category.comp_id]
    rwa [heq] at h1
  · intro h
    have h1 : IsBicategoricalEquivalence (eY.inv ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := minimalEdgeMarking X) (WY := minimalEdgeMarking Y)
          f (minimalEdgeMarking_maps f) Q ≫
        eX.hom) :=
      (isBicategoricalEquivalence_of_strictIso eY.symm).comp
        (h.comp (isBicategoricalEquivalence_of_strictIso eX))
    have heq : eY.inv ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := minimalEdgeMarking X) (WY := minimalEdgeMarking Y)
          f (minimalEdgeMarking_maps f) Q ≫
        eX.hom =
      (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance) := by
      rw [hsq, ← Category.assoc, eY.inv_hom_id, Category.id_comp]
    rwa [heq] at h1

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

private noncomputable def twoIso_lift_relativeInternalHom_local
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

/-- Restricting an unmarked bicategorical equivalence `internalHomPrecomp f Q` to
`relativeInternalHomPrecompQCatOfMarking f hf Q` whenever `f` reflects `InvertsMarkedEdges`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_internalHomPrecomp
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y)
    (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (hAmb :
      have : SSet.Quasicategory Q.obj := Q.property
      have : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
      have : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
          internalHomQCat Y Q.obj inferInstance ⟶ internalHomQCat X Q.obj inferInstance))
    (hReflect : ∀ g : Y ⟶ Q.obj, InvertsMarkedEdges WX (f ≫ g) → InvertsMarkedEdges WY g) :
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking f hf Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom WX Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WX
  have : SSet.Quasicategory (relativeInternalHom WY Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WY
  let R₁ := relativeInternalHomQCat WX Q.obj inferInstance
  let R₂ := relativeInternalHomQCat WY Q.obj inferInstance
  let H₁ := internalHomQCat X Q.obj inferInstance
  let H₂ := internalHomQCat Y Q.obj inferInstance
  let ι₁ : R₁ ⟶ H₁ := ObjectProperty.homMk (relativeInternalHom WX Q.obj).ι
  let ι₂ : R₂ ⟶ H₂ := ObjectProperty.homMk (relativeInternalHom WY Q.obj).ι
  let F : R₂ ⟶ R₁ := relativeInternalHomPrecompQCatOfMarking f hf Q
  obtain ⟨eAmb, heAmb⟩ := hAmb
  have hFι : F ≫ ι₁ = ι₂ ≫ eAmb.hom := by
    rw [heAmb]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact relativeInternalHomPrecompOfMarking_comp_ι f hf Q
  have hInvRange : SSet.Subcomplex.range
      ((relativeInternalHom WX Q.obj).ι ≫ eAmb.inv.hom) ≤ relativeInternalHom WY Q.obj := by
    rintro U _ ⟨s, rfl⟩ i
    let s0 : (relativeInternalHom WX Q.obj : SSet.{u}) _⦋0⦌ :=
      (relativeInternalHom WX Q.obj : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s
    have hnat : ((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((relativeInternalHom WX Q.obj).ι ≫ eAmb.inv.hom).app U s) =
        eAmb.inv.hom.app (op ⦋0⦌) ((relativeInternalHom WX Q.obj).ι.app (op ⦋0⦌) s0) := by
      have h := ConcreteCategory.congr_hom
        (((relativeInternalHom WX Q.obj).ι ≫ eAmb.inv.hom).naturality
          (SimplexCategory.const ⦋0⦌ U.unop i).op) s
      simp only [types_comp_apply] at h
      exact h.symm
    change InvertsMarkedEdges WY (internalHomVertexMap Y Q.obj
      (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((relativeInternalHom WX Q.obj).ι ≫ eAmb.inv.hom).app U s)))
    rw [hnat]
    let v : ((ihom X).obj Q.obj) _⦋0⦌ := (relativeInternalHom WX Q.obj).ι.app (op ⦋0⦌) s0
    let w : ((ihom Y).obj Q.obj) _⦋0⦌ := eAmb.inv.hom.app (op ⦋0⦌) v
    have hv : InvertsMarkedEdges WX (internalHomVertexMap X Q.obj v) := s0.property 0
    refine hReflect (internalHomVertexMap Y Q.obj w) ?_
    let ε := internalHomEdgeOfTwoIso eAmb.counit
    have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence eAmb.counit
    let eV := internalHomEdgeApp ε v
    have heV : EdgeIsEquivalence eV := internalHomEdgeApp_isEquivalence ε hε v
    have heV_src : internalHomVertexMap X Q.obj
        ((eAmb.inv ≫ eAmb.hom).hom.app (op ⦋0⦌) v) =
        f ≫ internalHomVertexMap Y Q.obj w := by
      change internalHomVertexMap X Q.obj (eAmb.hom.hom.app (op ⦋0⦌) w) = _
      rw [heAmb]
      exact internalHomVertexMap_precomp f w
    intro m hm
    have hQ : EdgeIsEquivalence ((SSet.Edge.mk' m).map (internalHomVertexMap X Q.obj v)) := hv m hm
    let mMap : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm m
    let eM := eV.map (internalHomPrecomp mMap Q.obj)
    have heM : EdgeIsEquivalence eM := heV.map (internalHomPrecomp mMap Q.obj)
    let HM : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm eM.edge)
    let upperMap : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift
        (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
        (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
    let lowerMap : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift
        (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
        (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    have hHM_vert : ∀ (c : Fin 2),
        EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ c))
            (𝟙 (Δ[1] : SSet.{u})) ≫ HM))) := by
      intro c
      let vc : (Δ[1] : SSet.{u}) _⦋0⦌ :=
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ c)
      have heval := heM.map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj vc)
      refine edgeIsEquivalence_of_edge_eq_local (e' := eM.map (internalHomEvaluationAtVertex _ _ vc))
        ?_ heval
      change SSet.yonedaEquiv _ =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj vc).app (op ⦋1⦌) eM.edge
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv eM.edge, ← SSet.yonedaEquiv_comp]
      congr 1
    have hHM_horiz0 : SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) ≫ HM) =
        ((SSet.Edge.mk' m).map (f ≫ internalHomVertexMap Y Q.obj w)).edge := by
      have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eM.edge =
          SSet.yonedaEquiv.symm
            ((internalHomPrecomp mMap Q.obj).app (op ⦋0⦌)
              ((eAmb.inv ≫ eAmb.hom).hom.app (op ⦋0⦌) v)) := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; exact eM.src_eq
      have hu := congrArg MonoidalClosed.uncurry hδ1
      rw [MonoidalClosed.uncurry_natural_left] at hu
      have hfac : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
          change SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
          rw [← SSet.stdSimplex.map_comp]; congr 1
      rw [hfac, Category.assoc]
      change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
          (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ HM)) = _
      rw [hu]
      have hmap_eq : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            MonoidalClosed.uncurry
              (SSet.yonedaEquiv.symm
                ((internalHomPrecomp mMap Q.obj).app (op ⦋0⦌)
                  ((eAmb.inv ≫ eAmb.hom).hom.app (op ⦋0⦌) v))) =
          mMap ≫ (f ≫ internalHomVertexMap Y Q.obj w) := by
        rw [← heV_src, ← internalHomVertexMap_precomp mMap]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hmap_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hHM_horiz1 : SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) ≫ HM) =
        ((SSet.Edge.mk' m).map (internalHomVertexMap X Q.obj v)).edge := by
      have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eM.edge =
          SSet.yonedaEquiv.symm ((internalHomPrecomp mMap Q.obj).app (op ⦋0⦌) v) := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; exact eM.tgt_eq
      have hu := congrArg MonoidalClosed.uncurry hδ0
      rw [MonoidalClosed.uncurry_natural_left] at hu
      have hfac : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
          change SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
          rw [← SSet.stdSimplex.map_comp]; congr 1
      rw [hfac, Category.assoc]
      change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
          (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ HM)) = _
      rw [hu]
      have hmap_eq : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            MonoidalClosed.uncurry
              (SSet.yonedaEquiv.symm ((internalHomPrecomp mMap Q.obj).app (op ⦋0⦌) v)) =
          mMap ≫ internalHomVertexMap X Q.obj v := by
        rw [← internalHomVertexMap_precomp mMap]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hmap_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hdiag_eq : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3)
        (SSet.yonedaEquiv (lowerMap ≫ HM)))) := by
      apply edgeIsEquivalence_simplex_comp_local
      · rw [← yonedaEquiv_δ_comp_local]
        have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ lowerMap =
            CartesianMonoidalCategory.lift
              (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
              (𝟙 (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lowerMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]; congr 1; ext a; fin_cases a <;> rfl
          · simp only [lowerMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]
            have : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext a; fin_cases a <;> rfl
            rw [this]; exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
        rw [← Category.assoc, h]; exact hHM_vert 0
      · rw [← yonedaEquiv_δ_comp_local]
        have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ lowerMap =
            CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
              (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lowerMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]
            have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext a; fin_cases a <;> rfl
            rw [this]; exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
          · simp only [lowerMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]; congr 1; ext a; fin_cases a <;> rfl
        rw [← Category.assoc, h]
        exact edgeIsEquivalence_of_edge_eq_local hHM_horiz1 hQ
    have hupper_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3)
        (SSet.yonedaEquiv (upperMap ≫ HM)))) := by
      apply edgeIsEquivalence_simplex_cancel_right_local
      · rw [← yonedaEquiv_δ_comp_local]
        have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ upperMap =
            CartesianMonoidalCategory.lift
              (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
              (𝟙 (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [upperMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]; congr 1; ext a; fin_cases a <;> rfl
          · simp only [upperMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
            rw [← SSet.stdSimplex.map_comp]
            have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext a; fin_cases a <;> rfl
            rw [this]; exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
        rw [← Category.assoc, h]; exact hHM_vert 1
      · have heq : Q.obj.δ (1 : Fin 3) (SSet.yonedaEquiv (upperMap ≫ HM)) =
            Q.obj.δ (1 : Fin 3) (SSet.yonedaEquiv (lowerMap ≫ HM)) := by
          rw [← yonedaEquiv_δ_comp_local, ← yonedaEquiv_δ_comp_local,
            ← Category.assoc, ← Category.assoc]
          congr 2
          apply CartesianMonoidalCategory.hom_ext
          · simp only [upperMap, lowerMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            congr 1; ext a; fin_cases a <;> rfl
          · simp only [upperMap, lowerMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            congr 1; ext a; fin_cases a <;> rfl
        exact edgeIsEquivalence_of_edge_eq_local
          (e' := SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (SSet.yonedaEquiv (lowerMap ≫ HM))))
          heq hdiag_eq
    have hupper_eq : ((SSet.Edge.mk' m).map (f ≫ internalHomVertexMap Y Q.obj w)).edge =
        Q.obj.δ (2 : Fin 3) (SSet.yonedaEquiv (upperMap ≫ HM)) := by
      rw [← yonedaEquiv_δ_comp_local, ← Category.assoc]
      have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ upperMap =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [upperMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
          change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
          rw [← SSet.stdSimplex.map_comp]
          have : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
            ext a; fin_cases a <;> rfl
          rw [this]; exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
        · simp only [upperMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
          change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
          rw [← SSet.stdSimplex.map_comp]; congr 1; ext a; fin_cases a <;> rfl
      rw [h]; exact hHM_horiz0.symm
    exact edgeIsEquivalence_of_edge_eq_local
      (e' := SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (SSet.yonedaEquiv (upperMap ≫ HM))))
      hupper_eq hupper_d2
  let G : R₁ ⟶ R₂ :=
    ObjectProperty.homMk
      (SSet.Subcomplex.lift ((relativeInternalHom WX Q.obj).ι ≫ eAmb.inv.hom) hInvRange)
  have hGι : G ≫ ι₂ = ι₁ ≫ eAmb.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.Subcomplex.lift_ι _ hInvRange
  let _ : Category (R₂ ⟶ R₂) := SSet.QCat.bicategory.homCategory R₂ R₂
  let _ : Category (R₁ ⟶ R₁) := SSet.QCat.bicategory.homCategory R₁ R₁
  let _ : Category (R₂ ⟶ H₂) := SSet.QCat.bicategory.homCategory R₂ H₂
  let _ : Category (R₁ ⟶ H₁) := SSet.QCat.bicategory.homCategory R₁ H₁
  have hFGι : (F ≫ G) ≫ ι₂ = ι₂ ≫ (eAmb.hom ≫ eAmb.inv) := by
    rw [Category.assoc, hGι, ← Category.assoc, hFι, Category.assoc]
  have hGFι : (G ≫ F) ≫ ι₁ = ι₁ ≫ (eAmb.inv ≫ eAmb.hom) := by
    rw [Category.assoc, hFι, ← Category.assoc, hGι, Category.assoc]
  let αUnit : (𝟙 R₂) ≫ ι₂ ≅ (F ≫ G) ≫ ι₂ :=
    (eqToIso (by dsimp only [H₂]; rw [Category.id_comp, Category.comp_id])).trans
      ((Bicategory.whiskerLeftIso ι₂ eAmb.unit).trans (eqToIso hFGι.symm))
  let αCounit : (G ≫ F) ≫ ι₁ ≅ (𝟙 R₁) ≫ ι₁ :=
    (eqToIso hGFι).trans
      ((Bicategory.whiskerLeftIso ι₁ eAmb.counit).trans
        (eqToIso (by dsimp only [H₁]; rw [Category.comp_id, Category.id_comp])))
  let unitR : 𝟙 R₂ ≅ F ≫ G := twoIso_lift_relativeInternalHom_local WY Q (𝟙 R₂) (F ≫ G) αUnit
  let counitR : G ≫ F ≅ 𝟙 R₁ := twoIso_lift_relativeInternalHom_local WX Q (G ≫ F) (𝟙 R₁) αCounit
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unitR counitR, rfl⟩

/-! ## Section 1: Fiberwise Cotensor Bisimplicial Set of a Left Fibration -/

section LeftFibrationCotensorBiSSet

/-- The fiberwise cotensor bisimplicial set `leftFibrationCotensorBiSSet π : SimplexCategoryᵒᵖ ⥤ SSet.{u}`
for a morphism `π : E ⟶ B`: its `(q, p)`-simplices (outer index `q`, inner index `p`) are pairs
`(σ : Δ[p] ⟶ B, τ : Δ[p] ⊗ Δ[q] ⟶ E)` with `τ ≫ π = fst ≫ σ`. -/
def leftFibrationCotensorBiSSet {E B : SSet.{u}} (π : E ⟶ B) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q :=
    { obj := fun p ↦
        { x : (SSet.stdSimplex.obj p.unop ⟶ B) ×
            (SSet.stdSimplex.obj p.unop ⊗ SSet.stdSimplex.obj q.unop ⟶ E) //
          x.2 ≫ π = CartesianMonoidalCategory.fst _ _ ≫ x.1 }
      map := fun {p₁ p₂} f ↦ TypeCat.ofHom fun x ↦
        ⟨(SSet.stdSimplex.map f.unop ≫ x.1.1,
          (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj q.unop) ≫ x.1.2), by
          rw [Category.assoc, x.2, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
      map_id := fun p ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply Prod.ext <;> simp
      map_comp := fun f g ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply Prod.ext
        · simp [Category.assoc]
        · simp [Category.assoc, MonoidalCategory.comp_whiskerRight] }
  map {q₁ q₂} g :=
    { app := fun p ↦ TypeCat.ofHom fun x ↦
        ⟨(x.1.1, (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map g.unop) ≫ x.1.2), by
          rw [Category.assoc, x.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc]⟩
      naturality := fun p₁ p₂ f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply Prod.ext
        · rfl
        · change (SSet.stdSimplex.obj p₂.unop ◁ SSet.stdSimplex.map g.unop) ≫
              (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj q₁.unop) ≫ x.1.2 =
            (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj q₂.unop) ≫
              (SSet.stdSimplex.obj p₁.unop ◁ SSet.stdSimplex.map g.unop) ≫ x.1.2
          rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whisker_exchange] }
  map_id q := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; apply Prod.ext
    · rfl
    · simp
  map_comp g₁ g₂ := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; apply Prod.ext
    · rfl
    · simp [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- Canonical projection `leftFibrationCotensorBiSSet π ⟶ constBisimplicial B`. -/
def leftFibrationCotensorProj {E B : SSet.{u}} (π : E ⟶ B) :
    leftFibrationCotensorBiSSet π ⟶ constBisimplicial B where
  app q :=
    { app := fun p ↦ TypeCat.ofHom fun x ↦ SSet.yonedaEquiv x.1.1
      naturality := fun p₁ p₂ f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        change SSet.yonedaEquiv (SSet.stdSimplex.map f.unop ≫ x.1.1) =
          B.map f (SSet.yonedaEquiv x.1.1)
        rw [SSet.yonedaEquiv_comp]
        have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map f.unop) =
            (SSet.stdSimplex.obj p₁.unop).map f (SSet.stdSimplex.objEquiv.symm (𝟙 p₁.unop)) := by
          apply SSet.stdSimplex.ext; intro a; rfl
        rw [h0]
        exact NatTrans.naturality_apply x.1.1 f _ }
  naturality q₁ q₂ g := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Canonical inclusion `constBisimplicial E ⟶ leftFibrationCotensorBiSSet π`. -/
def leftFibrationCotensorIncl {E B : SSet.{u}} (π : E ⟶ B) :
    constBisimplicial E ⟶ leftFibrationCotensorBiSSet π where
  app q :=
    { app := fun p ↦ TypeCat.ofHom fun e ↦
        ⟨(SSet.yonedaEquiv.symm e ≫ π,
          CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e), by
          exact Category.assoc _ _ _⟩
      naturality := fun p₁ p₂ f ↦ by
        apply ConcreteCategory.hom_ext; intro e
        let e' : E.obj p₁ := e
        have hsymm : SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm e' =
            SSet.yonedaEquiv.symm (E.map f e') := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map f.unop) =
              (SSet.stdSimplex.obj p₁.unop).map f (SSet.stdSimplex.objEquiv.symm (𝟙 p₁.unop)) := by
            apply SSet.stdSimplex.ext; intro a; rfl
          rw [h0]
          have := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e') f
            (SSet.stdSimplex.objEquiv.symm (𝟙 p₁.unop))
          exact this.trans (congrArg (E.map f) (Equiv.apply_symm_apply SSet.yonedaEquiv e'))
        apply Subtype.ext; apply Prod.ext
        · change SSet.yonedaEquiv.symm (E.map f e') ≫ π =
            SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm e' ≫ π
          rw [← Category.assoc, hsymm]
        · change CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm (E.map f e') =
            (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj q.unop) ≫
              CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e'
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hsymm] }
  naturality q₁ q₂ g := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro e
    apply Subtype.ext; apply Prod.ext
    · rfl
    · change CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e =
        (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map g.unop) ≫
          CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]

lemma leftFibrationCotensorIncl_comp_proj {E B : SSet.{u}} (π : E ⟶ B) :
    leftFibrationCotensorIncl π ≫ leftFibrationCotensorProj π =
      (Functor.const SimplexCategoryᵒᵖ).map π := by
  apply NatTrans.ext; funext q; apply NatTrans.ext; funext p
  apply ConcreteCategory.hom_ext; intro e
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ π) = π.app p e
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl

/-- Vertex-`0` evaluation `(leftFibrationCotensorBiSSet π).obj q ⟶ E` at fixed outer level `q`. -/
def leftFibrationCotensorEvalZero {E B : SSet.{u}} (π : E ⟶ B) (q : SimplexCategoryᵒᵖ) :
    (leftFibrationCotensorBiSSet π).obj q ⟶ E where
  app p := TypeCat.ofHom fun x ↦
    SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj p.unop))
        (SSet.stdSimplex.map (SimplexCategory.const p.unop q.unop 0)) ≫ x.1.2)
  naturality p₁ p₂ f := by
    apply ConcreteCategory.hom_ext; intro x
    dsimp only [leftFibrationCotensorBiSSet, types_comp_apply]
    have hcomp : CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj p₂.unop))
          (SSet.stdSimplex.map (SimplexCategory.const p₂.unop q.unop 0)) ≫
        (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj q.unop) =
        SSet.stdSimplex.map f.unop ≫
          CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj p₁.unop))
            (SSet.stdSimplex.map (SimplexCategory.const p₁.unop q.unop 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        rw [← SSet.stdSimplex.map_comp]; congr 1
    change SSet.yonedaEquiv (_ ≫ (_ ▷ _) ≫ x.1.2) = E.map f (SSet.yonedaEquiv (_ ≫ x.1.2))
    rw [← Category.assoc, hcomp, Category.assoc, SSet.yonedaEquiv_comp]
    have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map f.unop) =
        (SSet.stdSimplex.obj p₁.unop).map f (SSet.stdSimplex.objEquiv.symm (𝟙 p₁.unop)) := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [h0]
    exact NatTrans.naturality_apply
      (CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj p₁.unop))
        (SSet.stdSimplex.map (SimplexCategory.const p₁.unop q.unop 0)) ≫ x.1.2) f _

lemma leftFibrationCotensorIncl_comp_evalZero {E B : SSet.{u}} (π : E ⟶ B)
    (q : SimplexCategoryᵒᵖ) :
    (leftFibrationCotensorIncl π).app q ≫ leftFibrationCotensorEvalZero π q = 𝟙 E := by
  apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro e
  change SSet.yonedaEquiv (_ ≫ CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e) = e
  rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
    Equiv.apply_symm_apply]

lemma leftFibrationCotensorEvalZero_comp_proj {E B : SSet.{u}} (π : E ⟶ B)
    (q : SimplexCategoryᵒᵖ) :
    leftFibrationCotensorEvalZero π q ≫ π = (leftFibrationCotensorProj π).app q := by
  apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
  change π.app p (SSet.yonedaEquiv (_ ≫ x.1.2)) = SSet.yonedaEquiv x.1.1
  rw [← SSet.yonedaEquiv_comp, Category.assoc, x.2, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- Diagonal evaluation `bisimplicialDiagonal (leftFibrationCotensorBiSSet π) ⟶ E`. -/
def leftFibrationCotensorDiagEval {E B : SSet.{u}} (π : E ⟶ B) :
    bisimplicialDiagonal (leftFibrationCotensorBiSSet π) ⟶ E where
  app Δ := TypeCat.ofHom fun x ↦
    SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj Δ.unop))
        (𝟙 (SSet.stdSimplex.obj Δ.unop)) ≫ x.1.2)
  naturality Δ₁ Δ₂ f := by
    apply ConcreteCategory.hom_ext; intro x
    have hcomp : CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj Δ₂.unop))
          (𝟙 (SSet.stdSimplex.obj Δ₂.unop)) ≫
        (SSet.stdSimplex.map f.unop ▷ SSet.stdSimplex.obj Δ₂.unop) ≫
        (SSet.stdSimplex.obj Δ₁.unop ◁ SSet.stdSimplex.map f.unop) =
        SSet.stdSimplex.map f.unop ≫
          CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj Δ₁.unop))
            (𝟙 (SSet.stdSimplex.obj Δ₁.unop)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change SSet.yonedaEquiv (_ ≫ (_ ▷ _) ≫ (_ ◁ _) ≫ x.1.2) = E.map f (SSet.yonedaEquiv (_ ≫ x.1.2))
    rw [← Category.assoc, ← Category.assoc, Category.assoc (CartesianMonoidalCategory.lift _ _),
      hcomp, Category.assoc, SSet.yonedaEquiv_comp]
    have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map f.unop) =
        (SSet.stdSimplex.obj Δ₁.unop).map f (SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop)) := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [h0]
    exact NatTrans.naturality_apply
      (CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj Δ₁.unop))
        (𝟙 (SSet.stdSimplex.obj Δ₁.unop)) ≫ x.1.2) f _

lemma leftFibrationCotensorDiagIncl_comp_diagEval {E B : SSet.{u}} (π : E ⟶ B) :
    (bisimplicialDiagonalConstIso E).inv ≫
      bisimplicialDiagonalMap (leftFibrationCotensorIncl π) ≫
      leftFibrationCotensorDiagEval π = 𝟙 E := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro e
  change SSet.yonedaEquiv (_ ≫ (_ ≫ SSet.yonedaEquiv.symm e)) = e
  rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
    Equiv.apply_symm_apply]

lemma leftFibrationCotensorDiagEval_comp_proj {E B : SSet.{u}} (π : E ⟶ B) :
    leftFibrationCotensorDiagEval π ≫ π =
      bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B (leftFibrationCotensorProj π) := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
  change π.app Δ (SSet.yonedaEquiv (_ ≫ x.1.2)) = SSet.yonedaEquiv x.1.1
  rw [← SSet.yonedaEquiv_comp, Category.assoc, x.2, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- Universal property of `(leftFibrationCotensorBiSSet π).obj q`. -/
def leftFibrationCotensorHomEquiv {E B : SSet.{u}} (π : E ⟶ B)
    (q : SimplexCategoryᵒᵖ) (A : SSet.{u}) :
    (A ⟶ (leftFibrationCotensorBiSSet π).obj q) ≃
      { p : (A ⟶ B) × (A ⊗ SSet.stdSimplex.obj q.unop ⟶ E) //
        p.2 ≫ π = CartesianMonoidalCategory.fst _ _ ≫ p.1 } where
  toFun f :=
    ⟨(f ≫ (leftFibrationCotensorProj π).app q,
      { app := fun U ↦ TypeCat.ofHom fun p ↦
          ((f.app U p.1).1.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop), p.2)
        naturality := fun U V α ↦ by
          apply ConcreteCategory.hom_ext; intro p
          have hnat := ConcreteCategory.congr_hom (f.naturality α) p.1
          simp only [types_comp_apply] at hnat
          have h2 := congrArg (fun z ↦ z.1.2) hnat
          have hτ := ConcreteCategory.congr_hom ((f.app U p.1).1.2.naturality α)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 U.unop), p.2) :
              (SSet.stdSimplex.obj U.unop ⊗ SSet.stdSimplex.obj q.unop).obj U)
          simp only [types_comp_apply] at hτ
          change ((f.app V (A.map α p.1)).1.2).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop),
              (SSet.stdSimplex.obj q.unop).map α p.2) =
            E.map α (((f.app U p.1).1.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop), p.2))
          rw [h2]
          change ((f.app U p.1).1.2).app V ((SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)),
            (SSet.stdSimplex.obj q.unop).map α p.2) = _
          rw [← hτ]
          congr 2 }), by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (f.app U p.1).2 U)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 U.unop), p.2) :
          (SSet.stdSimplex.obj U.unop ⊗ SSet.stdSimplex.obj q.unop).obj U)
      simp only [NatTrans.comp_app, types_comp_apply] at hcond
      exact hcond⟩
  invFun p :=
    { app := fun U ↦ TypeCat.ofHom fun a ↦
        ⟨(SSet.yonedaEquiv.symm a ≫ p.1.1,
          (SSet.yonedaEquiv.symm a ▷ SSet.stdSimplex.obj q.unop) ≫ p.1.2), by
          rw [Category.assoc, p.2, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro a
        have hsymm : SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm a =
            SSet.yonedaEquiv.symm (A.map α a) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map α.unop) =
              (SSet.stdSimplex.obj U.unop).map α (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) := by
            apply SSet.stdSimplex.ext; intro i; rfl
          rw [h0]
          have := NatTrans.naturality_apply (SSet.yonedaEquiv.symm a) α
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
          exact this.trans (congrArg (A.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv a))
        apply Subtype.ext; apply Prod.ext
        · change SSet.yonedaEquiv.symm (A.map α a) ≫ p.1.1 = SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm a ≫ p.1.1
          rw [← Category.assoc, hsymm]
        · change (SSet.yonedaEquiv.symm (A.map α a) ▷ _) ≫ p.1.2 = (SSet.stdSimplex.map α.unop ▷ _) ≫ (SSet.yonedaEquiv.symm a ▷ _) ≫ p.1.2
          rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hsymm] }
  left_inv f := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; apply Prod.ext
    · apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ f ≫ (leftFibrationCotensorProj π).app q) =
        SSet.yonedaEquiv (f.app U a).1.1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    · apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro x
      have hnat := ConcreteCategory.congr_hom (f.naturality (SSet.stdSimplex.objEquiv x.1).op) a
      simp only [types_comp_apply] at hnat
      have h2 := congrArg (fun z ↦ z.1.2) hnat
      change ((f.app V (A.map (SSet.stdSimplex.objEquiv x.1).op a)).1.2).app V
          (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), x.2) =
        ((f.app U a).1.2).app V x
      rw [h2]
      change ((f.app U a).1.2).app V
          ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.1)).app V
            (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)), x.2) =
        ((f.app U a).1.2).app V (x.1, x.2)
      congr 2; apply SSet.stdSimplex.ext; intro i; rfl
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ p.1.1) = p.1.1.app U a
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      change p.1.2.app U ((SSet.yonedaEquiv.symm x.1).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)), x.2) =
        p.1.2.app U (x.1, x.2)
      congr 1; apply Prod.ext
      · exact Equiv.apply_symm_apply SSet.yonedaEquiv x.1
      · rfl

lemma leftFibrationCotensorHomEquiv_natural_left {E B : SSet.{u}} (π : E ⟶ B)
    (q : SimplexCategoryᵒᵖ) {A₁ A₂ : SSet.{u}} (u : A₁ ⟶ A₂)
    (f : A₂ ⟶ (leftFibrationCotensorBiSSet π).obj q) :
    (leftFibrationCotensorHomEquiv π q A₁ (u ≫ f)).1.2 =
      (u ▷ SSet.stdSimplex.obj q.unop) ≫ (leftFibrationCotensorHomEquiv π q A₂ f).1.2 := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl

lemma leftFibrationCotensorHomEquiv_evalZero {E B : SSet.{u}} (π : E ⟶ B)
    (q : SimplexCategoryᵒᵖ) {A : SSet.{u}} (f : A ⟶ (leftFibrationCotensorBiSSet π).obj q) :
    CartesianMonoidalCategory.lift (𝟙 A)
        (SSet.stdSimplex.isTerminalObj₀.from A ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ q.unop 0)) ≫
      (leftFibrationCotensorHomEquiv π q A f).1.2 =
      f ≫ leftFibrationCotensorEvalZero π q := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  change ((f.app U a).1.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop), _) =
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) _ ≫ (f.app U a).1.2)
  change ((f.app U a).1.2).app U _ = ((f.app U a).1.2).app U _
  congr 1

end LeftFibrationCotensorBiSSet

/-! ## Section 2: Trivial Kan Fibration Property of `eval_0` and `W`-Localization of `diagEval` -/

section CotensorTrivialFibrationAndDiagEval

private lemma horn10_ι_app_eq_local {U : SimplexCategoryᵒᵖ}
    (x : (Λ[1, (0 : Fin 2)] : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι.app U x =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) := by
  apply SSet.stdSimplex.ext; intro t
  obtain ⟨j, hjne, hjnot⟩ := (SSet.mem_horn_iff_notMem_range x.1 (0 : Fin 2)).1 x.2
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hval : (SSet.stdSimplex.objEquiv x.1).toOrderHom t ≠ 1 := fun ht ↦ hjnot ⟨t, ht⟩
  have h0 : (SSet.stdSimplex.objEquiv x.1).toOrderHom t = 0 := by
    generalize (SSet.stdSimplex.objEquiv x.1).toOrderHom t = v at hval ⊢
    fin_cases v
    · rfl
    · exact absurd rfl hval
  exact h0

/-- For every `m : ℕ`, `vertex_0 : Δ[0] ⟶ Δ[m]` is in `leftAnodyneExtensions`, being a retract of
`Δ[m] ◁ Λ[1, 0].ι : Δ[m] ⊗ Λ[1, 0] ⟶ Δ[m] ⊗ Δ[1]`. -/
private lemma leftAnodyneExtensions_vertexZeroIncl_local (m : ℕ) :
    leftAnodyneExtensions
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u})) := by
  have hLA : leftAnodyneExtensions ((Δ[m] : SSet.{u}) ◁ (SSet.horn.{u} 1 (0 : Fin 2)).ι) :=
    leftAnodyneExtensions_whiskerLeft (Δ[m] : SSet.{u})
      (horn_ι_mem_leftAnodyneExtensions (by decide : (0 : Fin 2) < Fin.last 1))
  let v0 : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
  let horn0 : (Δ[0] : SSet.{u}) ⟶ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (by
      rintro U _ ⟨x, rfl⟩
      apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin 2)).2
      refine ⟨1, by decide, ?_⟩
      rintro ⟨i, hi⟩
      change (0 : Fin 2) = 1 at hi
      exact absurd (congrArg Fin.val hi) (by decide))
  let i_left : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
    CartesianMonoidalCategory.lift v0 horn0
  let r_left : (Δ[m] : SSet.{u}) ⊗ (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.from _
  let stepMap : ⦋m⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ if t.1 = 0 then 0 else 1, fun a b hab ↦ by
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exact Fin.zero_le _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact le_refl _⟩
  let i_right : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map stepMap)
  let r_right : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun t ↦ if ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).1 = 0 then 0
              else (SSet.stdSimplex.objEquiv p.1).toOrderHom t,
            fun a b hab ↦ by
              dsimp only
              split_ifs with h1 h2 h2
              · exact le_refl _
              · exact Fin.zero_le _
              · exfalso
                have hle : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).1 ≤
                    ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).1 :=
                  (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
                omega
              · exact (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab⟩)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t
        rfl }
  have hret : RetractArrow v0 ((Δ[m] : SSet.{u}) ◁ (SSet.horn.{u} 1 (0 : Fin 2)).ι) :=
    { i := Arrow.homMk i_left i_right (by
        apply CartesianMonoidalCategory.hom_ext
        · simp [i_left, i_right]
        · dsimp only [Arrow.mk_hom]
          simp only [i_left, i_right, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_snd_assoc]
          rw [show horn0 ≫ (SSet.horn.{u} 1 (0 : Fin 2)).ι =
              SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) from
            SSet.Subcomplex.lift_ι _ _]
          rw [← SSet.stdSimplex.map_comp]
          congr 1)
      r := Arrow.homMk r_left r_right (by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t
        have h0 : ((SSet.stdSimplex.objEquiv
            ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U p.2)).toOrderHom t).1 = 0 := by
          rw [horn10_ι_app_eq_local]; rfl
        change (0 : Fin (m + 1)) = (if ((SSet.stdSimplex.objEquiv
            ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U p.2)).toOrderHom t).1 = 0 then (0 : Fin (m + 1))
            else (SSet.stdSimplex.objEquiv p.1).toOrderHom t)
        rw [h0]; rfl)
      retract := by
        apply Arrow.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          apply SSet.stdSimplex.ext; intro t
          change (if (if ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 = 0 then (0 : Fin 2) else 1).1 = 0
              then (0 : Fin (m + 1)) else (SSet.stdSimplex.objEquiv x).toOrderHom t) =
            (SSet.stdSimplex.objEquiv x).toOrderHom t
          by_cases h0 : ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 = 0
          · simp only [h0, ↓reduceIte]; exact (Fin.ext h0).symm
          · simp only [h0, ↓reduceIte]; rfl }
  exact MorphismProperty.of_retract hret hLA

/-- For a left fibration `π : E ⟶ B`, `leftFibrationCotensorEvalZero π q` has the right lifting
property against every boundary inclusion `∂Δ[m] ↪ Δ[m]`. -/
theorem leftFibrationCotensorEvalZero_hasLiftingProperty_boundary {E B : SSet.{u}}
    (π : E ⟶ B) [LeftFibration π] (q : SimplexCategoryᵒᵖ) (m : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} m).ι (leftFibrationCotensorEvalZero π q) := by
  constructor
  intro top bot hsq
  let v0 : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj q.unop :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ q.unop 0)
  have hv0 : leftAnodyneExtensions v0 := leftAnodyneExtensions_vertexZeroIncl_local q.unop.len
  let sq := Functor.PushoutObjObj.ofHasPushout
    (MonoidalCategory.curriedTensor SSet.{u}) (SSet.boundary.{u} m).ι v0
  have hι : leftAnodyneExtensions sq.ι := leftAnodyneExtensions_pushoutObjObjι sq hv0
  let pairTop := leftFibrationCotensorHomEquiv π q (∂Δ[m] : SSet.{u}) top
  have hcompat :
      ((∂Δ[m] : SSet.{u}) ◁ v0) ≫ pairTop.1.2 =
      ((SSet.boundary.{u} m).ι ▷ (Δ[0] : SSet.{u})) ≫
        (CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ bot) := by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hsq.w]
    have hev := leftFibrationCotensorHomEquiv_evalZero π q top
    rw [← hev]
    have hfac : CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          CartesianMonoidalCategory.lift (𝟙 (∂Δ[m] : SSet.{u}))
            (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[m] : SSet.{u}) ≫ v0) =
        ((∂Δ[m] : SSet.{u}) ◁ v0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        have hterm : CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              SSet.stdSimplex.isTerminalObj₀.from (∂Δ[m] : SSet.{u}) =
            CartesianMonoidalCategory.snd (∂Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) :=
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, hterm]
    rw [← Category.assoc, hfac]
  let α : sq.pt ⟶ E := sq.isPushout.desc
    (CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ bot)
    pairTop.1.2 hcompat.symm
  have hsq_π : CommSq α sq.ι π
      (CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj q.unop) ≫ bot ≫ π) := by
    constructor
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc, Category.assoc]
      change CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ bot ≫ π =
        ((Δ[m] : SSet.{u}) ◁ v0) ≫
          CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj q.unop) ≫ bot ≫ π
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc, pairTop.2]
      change CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{u}) (SSet.stdSimplex.obj q.unop) ≫
          top ≫ (leftFibrationCotensorProj π).app q =
        ((SSet.boundary.{u} m).ι ▷ SSet.stdSimplex.obj q.unop) ≫
          CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj q.unop) ≫ bot ≫ π
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
      congr 1
      rw [← leftFibrationCotensorEvalZero_comp_proj π q, ← Category.assoc, hsq.w, Category.assoc]
  have : HasLiftingProperty sq.ι π := hι π (LeftFibration.mem (p := π))
  let τ : (Δ[m] : SSet.{u}) ⊗ SSet.stdSimplex.obj q.unop ⟶ E := hsq_π.lift
  have hτL : sq.ι ≫ τ = α := hsq_π.fac_left
  have hτR : τ ≫ π =
      CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj q.unop) ≫ bot ≫ π :=
    hsq_π.fac_right
  let l : (Δ[m] : SSet.{u}) ⟶ (leftFibrationCotensorBiSSet π).obj q :=
    (leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u})).symm ⟨(bot ≫ π, τ), hτR⟩
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (leftFibrationCotensorHomEquiv π q (∂Δ[m] : SSet.{u})).injective
    apply Subtype.ext; apply Prod.ext
    · change (SSet.boundary.{u} m).ι ≫ l ≫ (leftFibrationCotensorProj π).app q =
        top ≫ (leftFibrationCotensorProj π).app q
      have hlproj : l ≫ (leftFibrationCotensorProj π).app q = bot ≫ π :=
        congrArg (fun z ↦ z.1.1)
          ((leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u})).apply_symm_apply
            ⟨(bot ≫ π, τ), hτR⟩)
      rw [hlproj, ← leftFibrationCotensorEvalZero_comp_proj π q, ← Category.assoc,
        ← Category.assoc, hsq.w]
    · rw [leftFibrationCotensorHomEquiv_natural_left]
      have hl2 : (leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u}) l).1.2 = τ :=
        congrArg (fun z ↦ z.1.2)
          ((leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u})).apply_symm_apply
            ⟨(bot ≫ π, τ), hτR⟩)
      rw [hl2]
      have h1 := congrArg (fun u ↦ sq.inr ≫ u) hτL
      rw [← Category.assoc, sq.inr_ι, sq.isPushout.inr_desc] at h1
      exact h1
  · rw [← leftFibrationCotensorHomEquiv_evalZero π q l]
    have hl2 : (leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u}) l).1.2 = τ :=
      congrArg (fun z ↦ z.1.2)
        ((leftFibrationCotensorHomEquiv π q (Δ[m] : SSet.{u})).apply_symm_apply
          ⟨(bot ≫ π, τ), hτR⟩)
    rw [hl2]
    have h2 := congrArg (fun u ↦ sq.inl ≫ u) hτL
    rw [← Category.assoc, sq.inl_ι, sq.isPushout.inl_desc] at h2
    change ((Δ[m] : SSet.{u}) ◁ v0) ≫ τ =
      CartesianMonoidalCategory.fst (Δ[m] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ bot at h2
    have hfac : CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ v0) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u})) ≫
          ((Δ[m] : SSet.{u}) ◁ v0) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hfac, Category.assoc, h2, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.id_comp]

/-- For a left fibration `π : E ⟶ B`, `leftFibrationCotensorEvalZero π q` is a trivial Kan
fibration (`(monomorphisms SSet.{u}).rlp`). -/
theorem leftFibrationCotensorEvalZero_mem_monomorphisms_rlp {E B : SSet.{u}}
    (π : E ⟶ B) [LeftFibration π] (q : SimplexCategoryᵒᵖ) :
    (monomorphisms SSet.{u}).rlp (leftFibrationCotensorEvalZero π q) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  exact leftFibrationCotensorEvalZero_hasLiftingProperty_boundary π q m

/-- For a left fibration `π : E ⟶ B.obj` over a quasicategory `B`, each level
`(leftFibrationCotensorBiSSet π).obj q` is a quasicategory. -/
lemma leftFibrationCotensorBiSSet_obj_quasicategory {E : SSet.{u}} {B : SSet.QCat.{u}}
    (π : E ⟶ B.obj) [LeftFibration π] (q : SimplexCategoryᵒᵖ) :
    SSet.Quasicategory ((leftFibrationCotensorBiSSet π).obj q) := by
  have : SSet.Quasicategory B.obj := B.property
  have _ : SSet.Quasicategory E := quasicategory_of_leftFibration π
  have hTriv := leftFibrationCotensorEvalZero_mem_monomorphisms_rlp π q
  refine ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  obtain ⟨τE, hτE⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ leftFibrationCotensorEvalZero π q)
  have : HasLiftingProperty (SSet.horn.{u} (n + 2) i).ι
      (leftFibrationCotensorEvalZero π q) :=
    hTriv (SSet.horn.{u} (n + 2) i).ι (monomorphisms.infer_property _)
  have hsq : CommSq σ₀ (SSet.horn.{u} (n + 2) i).ι (leftFibrationCotensorEvalZero π q) τE :=
    ⟨hτE⟩
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

/-- For every `q : SimplexCategoryᵒᵖ` and every edge marking `W` on `B.obj`, the level-`q`
inclusion `(leftFibrationCotensorIncl π).app q : E ⟶ (leftFibrationCotensorBiSSet π).obj q`
is a `W`-localization equivalence. -/
theorem leftFibrationCotensorIncl_level_isWLocalizationEquivalence
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π] (q : SimplexCategoryᵒᵖ) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        ((leftFibrationCotensorIncl π).app q)
        (fun e he ↦ by
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (fun t ↦ t.app q)
              (leftFibrationCotensorIncl_comp_proj π)) (op ⦋1⦌)) e
          simp only [NatTrans.comp_app, types_comp_apply] at hnat
          change W.marked (((leftFibrationCotensorProj π).app q).app (op ⦋1⦌)
            (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e))
          rw [hnat]
          exact he)
        Q) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration π
  have : SSet.Quasicategory ((leftFibrationCotensorBiSSet π).obj q) :=
    leftFibrationCotensorBiSSet_obj_quasicategory π q
  have : SSet.Quasicategory Q.obj := Q.property
  have hTriv := leftFibrationCotensorEvalZero_mem_monomorphisms_rlp π q
  let evQ : (⟨(leftFibrationCotensorBiSSet π).obj q, inferInstance⟩ : SSet.QCat.{u}) ⟶
      (⟨E, inferInstance⟩ : SSet.QCat.{u}) :=
    ObjectProperty.homMk (leftFibrationCotensorEvalZero π q)
  have hevBic : IsBicategoricalEquivalence evQ :=
    monoRLP_isBicategoricalEquivalence evQ hTriv
  have hevPre :
      have : SSet.Quasicategory ((ihom ((leftFibrationCotensorBiSSet π).obj q)).obj Q.obj) :=
        quasicategory_ihom
      have : SSet.Quasicategory ((ihom E).obj Q.obj) := quasicategory_ihom
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp (leftFibrationCotensorEvalZero π q) Q.obj) :
          internalHomQCat E Q.obj inferInstance ⟶
            internalHomQCat ((leftFibrationCotensorBiSSet π).obj q) Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hevBic Q
  have hevMap : ∀ e : ((leftFibrationCotensorBiSSet π).obj q) _⦋1⦌,
      (pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W).marked e →
      (pullbackEdgeMarkingAlong π W).marked ((leftFibrationCotensorEvalZero π q).app (op ⦋1⦌) e) := by
    intro e he
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (leftFibrationCotensorEvalZero_comp_proj π q) (op ⦋1⦌)) e
    simp only [NatTrans.comp_app, types_comp_apply] at hnat
    change W.marked (π.app (op ⦋1⦌) ((leftFibrationCotensorEvalZero π q).app (op ⦋1⦌) e))
    rw [hnat]
    exact he
  have hevRel : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorEvalZero π q) hevMap Q) := by
    refine isBicategoricalEquivalence_relativeInternalHomPrecomp_of_internalHomPrecomp
      (leftFibrationCotensorEvalZero π q) hevMap Q hevPre ?_
    intro g hg e he
    have he' : (pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W).marked
        (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e) := by
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun t ↦ t.app q)
          (leftFibrationCotensorIncl_comp_proj π)) (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked (((leftFibrationCotensorProj π).app q).app (op ⦋1⦌)
        (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e))
      rw [hnat]; exact he
    have hinv := hg (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e) he'
    have hedge : ((SSet.Edge.mk' e).map g).edge =
        ((SSet.Edge.mk' (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e)).map
          (leftFibrationCotensorEvalZero π q ≫ g)).edge := by
      change g.app (op ⦋1⦌) e =
        g.app (op ⦋1⦌) ((leftFibrationCotensorEvalZero π q).app (op ⦋1⦌)
          (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e))
      have hsec := ConcreteCategory.congr_hom
        (NatTrans.congr_app (leftFibrationCotensorIncl_comp_evalZero π q) (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app] at hsec
      rw [hsec]; rfl
    exact edgeIsEquivalence_of_edge_eq_local hedge hinv
  let hInclMap : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarkingAlong π W).marked e →
      (pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W).marked
        (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e) :=
    fun e he ↦ by
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun t ↦ t.app q)
          (leftFibrationCotensorIncl_comp_proj π)) (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked (((leftFibrationCotensorProj π).app q).app (op ⦋1⦌)
        (((leftFibrationCotensorIncl π).app q).app (op ⦋1⦌) e))
      rw [hnat]; exact he
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorEvalZero π q) hevMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        ((leftFibrationCotensorIncl π).app q) hInclMap Q = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking _ hevMap Q ≫
        relativeInternalHomPrecompOfMarking _ hInclMap Q ≫
          (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι
    rw [Category.id_comp, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
    have hpre : internalHomPrecomp (leftFibrationCotensorEvalZero π q) Q.obj ≫
        internalHomPrecomp ((leftFibrationCotensorIncl π).app q) Q.obj = 𝟙 _ := by
      rw [internalHomPrecomp_comp, leftFibrationCotensorIncl_comp_evalZero]
      simp [internalHomPrecomp]
    rw [hpre, Category.comp_id]
  have hcompEq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorEvalZero π q) hevMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong ((leftFibrationCotensorProj π).app q) W)
        ((leftFibrationCotensorIncl π).app q) hInclMap Q) := by
    rw [hcomp]
    exact isBicategoricalEquivalence_of_strictIso (Iso.refl _)
  exact IsBicategoricalEquivalence.of_comp_left hevRel hcompEq

/-- Diagonal inclusion `E ⟶ bisimplicialDiagonal (leftFibrationCotensorBiSSet π)` is a
`W`-localization equivalence for every edge marking `W` on `B.obj`. -/
theorem leftFibrationCotensorDiagIncl_isWLocalizationEquivalence
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π] (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        ((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π))
        (fun e he ↦ by
          have hproj : (bisimplicialDiagonalConstIso E).inv ≫
              bisimplicialDiagonalMap (leftFibrationCotensorIncl π) ≫
              bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
                (leftFibrationCotensorProj π) = π := by
            rw [← leftFibrationCotensorDiagEval_comp_proj π, ← Category.assoc,
              ← Category.assoc, Category.assoc (bisimplicialDiagonalConstIso E).inv,
              leftFibrationCotensorDiagIncl_comp_diagEval π, Category.id_comp]
          have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋1⦌)) e
          simp only [NatTrans.comp_app, types_comp_apply] at hnat
          change W.marked ((bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)).app (op ⦋1⦌)
            ((bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌)
              ((bisimplicialDiagonalConstIso E).inv.app (op ⦋1⦌) e)))
          rw [hnat]; exact he)
        Q) := by
  have hdiag := bisimplicialDiagonalMap_isWLocalizationEquivalence
    W ((Functor.const SimplexCategoryᵒᵖ).map π) (leftFibrationCotensorProj π)
    (leftFibrationCotensorIncl π) (leftFibrationCotensorIncl_comp_proj π) Q
    (fun n ↦ leftFibrationCotensorIncl_level_isWLocalizationEquivalence W π (op ⦋n⦌) Q)
  have hiso : (bisimplicialDiagonalConstIso E).inv ≫
      bisimplicialDiagonalProj (constBisimplicial E) B.obj
        ((Functor.const SimplexCategoryᵒᵖ).map π) = π := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro e; rfl
  let hDiagMap : ∀ e : (bisimplicialDiagonal (constBisimplicial E)) _⦋1⦌,
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (constBisimplicial E) B.obj
          ((Functor.const SimplexCategoryᵒᵖ).map π)) W).marked e →
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
          (leftFibrationCotensorProj π)) W).marked
        ((bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌) e) :=
    fun e he ↦ by
      have hcomm : bisimplicialDiagonalMap (leftFibrationCotensorIncl π) ≫
          bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π) =
          bisimplicialDiagonalProj (constBisimplicial E) B.obj
            ((Functor.const SimplexCategoryᵒᵖ).map π) := by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ π) = π.app Δ x
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked ((bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
        (leftFibrationCotensorProj π)).app (op ⦋1⦌)
        ((bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌) e))
      rw [hnat]; exact he
  let hIsoMap : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarkingAlong π W).marked e →
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (constBisimplicial E) B.obj
          ((Functor.const SimplexCategoryᵒᵖ).map π)) W).marked
        ((bisimplicialDiagonalConstIso E).inv.app (op ⦋1⦌) e) :=
    fun e he ↦ by
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app hiso (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked ((bisimplicialDiagonalProj (constBisimplicial E) B.obj
        ((Functor.const SimplexCategoryᵒᵖ).map π)).app (op ⦋1⦌)
        ((bisimplicialDiagonalConstIso E).inv.app (op ⦋1⦌) e))
      rw [hnat]; exact he
  let hCompMap : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarkingAlong π W).marked e →
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
          (leftFibrationCotensorProj π)) W).marked
        (((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌) e) :=
    fun e he ↦ hDiagMap _ (hIsoMap e he)
  have heq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (constBisimplicial E) B.obj
            ((Functor.const SimplexCategoryᵒᵖ).map π)) W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        (bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) hDiagMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (constBisimplicial E) B.obj
            ((Functor.const SimplexCategoryᵒᵖ).map π)) W)
        (bisimplicialDiagonalConstIso E).inv hIsoMap
        Q) := by
    refine hdiag.comp ?_
    refine isBicategoricalEquivalence_relativeInternalHomPrecomp_of_internalHomPrecomp
      (bisimplicialDiagonalConstIso E).inv hIsoMap Q ?_ ?_
    · have : SSet.Quasicategory Q.obj := Q.property
      have : SSet.Quasicategory ((ihom E).obj Q.obj) := quasicategory_ihom
      have : SSet.Quasicategory ((ihom (bisimplicialDiagonal (constBisimplicial E))).obj Q.obj) :=
        quasicategory_ihom
      let eQ : internalHomQCat (bisimplicialDiagonal (constBisimplicial E)) Q.obj inferInstance ≅
          internalHomQCat E Q.obj inferInstance :=
        { hom := ObjectProperty.homMk (internalHomPrecomp (bisimplicialDiagonalConstIso E).inv Q.obj)
          inv := ObjectProperty.homMk (internalHomPrecomp (bisimplicialDiagonalConstIso E).hom Q.obj)
          hom_inv_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp (bisimplicialDiagonalConstIso E).inv Q.obj ≫
              internalHomPrecomp (bisimplicialDiagonalConstIso E).hom Q.obj = 𝟙 _
            rw [internalHomPrecomp_comp, (bisimplicialDiagonalConstIso E).hom_inv_id]
            simp [internalHomPrecomp]
          inv_hom_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp (bisimplicialDiagonalConstIso E).hom Q.obj ≫
              internalHomPrecomp (bisimplicialDiagonalConstIso E).inv Q.obj = 𝟙 _
            rw [internalHomPrecomp_comp, (bisimplicialDiagonalConstIso E).inv_hom_id]
            simp [internalHomPrecomp] }
      exact isBicategoricalEquivalence_of_strictIso eQ
    · intro g hg e he
      have he' : (pullbackEdgeMarkingAlong π W).marked
          ((bisimplicialDiagonalConstIso E).hom.app (op ⦋1⦌) e) := he
      exact hg ((bisimplicialDiagonalConstIso E).hom.app (op ⦋1⦌) e) he'
  have hcomp_eq :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (constBisimplicial E) B.obj
            ((Functor.const SimplexCategoryᵒᵖ).map π)) W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        (bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) hDiagMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (constBisimplicial E) B.obj
            ((Functor.const SimplexCategoryᵒᵖ).map π)) W)
        (bisimplicialDiagonalConstIso E).inv hIsoMap Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        ((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) hCompMap Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking _ hDiagMap Q ≫
        relativeInternalHomPrecompOfMarking _ hIsoMap Q ≫
          (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι =
      relativeInternalHomPrecompOfMarking _ hCompMap Q ≫
        (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc,
      internalHomPrecomp_comp, relativeInternalHomPrecompOfMarking_comp_ι]
  rwa [hcomp_eq] at heq

/-- Diagonal evaluation `leftFibrationCotensorDiagEval π : diag(leftFibrationCotensorBiSSet π) ⟶ E`
is a `W`-localization equivalence for every edge marking `W` on `B.obj`. -/
theorem leftFibrationCotensorDiagEval_isWLocalizationEquivalence
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π] (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorDiagEval π)
        (fun e he ↦ by
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (leftFibrationCotensorDiagEval_comp_proj π) (op ⦋1⦌)) e
          simp only [NatTrans.comp_app, types_comp_apply] at hnat
          change W.marked (π.app (op ⦋1⦌) ((leftFibrationCotensorDiagEval π).app (op ⦋1⦌) e))
          rw [hnat]; exact he)
        Q) := by
  have hIncl := leftFibrationCotensorDiagIncl_isWLocalizationEquivalence W π Q
  let hEvalMap : ∀ e : (bisimplicialDiagonal (leftFibrationCotensorBiSSet π)) _⦋1⦌,
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
          (leftFibrationCotensorProj π)) W).marked e →
      (pullbackEdgeMarkingAlong π W).marked ((leftFibrationCotensorDiagEval π).app (op ⦋1⦌) e) :=
    fun e he ↦ by
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (leftFibrationCotensorDiagEval_comp_proj π) (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked (π.app (op ⦋1⦌) ((leftFibrationCotensorDiagEval π).app (op ⦋1⦌) e))
      rw [hnat]; exact he
  let hInclMap : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarkingAlong π W).marked e →
      (pullbackEdgeMarkingAlong
        (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
          (leftFibrationCotensorProj π)) W).marked
        (((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌) e) :=
    fun e he ↦ by
      have hproj : (bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π) ≫
          bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π) = π := by
        rw [← leftFibrationCotensorDiagEval_comp_proj π, ← Category.assoc,
          ← Category.assoc, Category.assoc (bisimplicialDiagonalConstIso E).inv,
          leftFibrationCotensorDiagIncl_comp_diagEval π, Category.id_comp]
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋1⦌)) e
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      change W.marked ((bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
        (leftFibrationCotensorProj π)).app (op ⦋1⦌)
        ((bisimplicialDiagonalMap (leftFibrationCotensorIncl π)).app (op ⦋1⦌)
          ((bisimplicialDiagonalConstIso E).inv.app (op ⦋1⦌) e)))
      rw [hnat]; exact he
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorDiagEval π) hEvalMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        ((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) hInclMap Q = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking _ hEvalMap Q ≫
        relativeInternalHomPrecompOfMarking _ hInclMap Q ≫
          (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom (pullbackEdgeMarkingAlong π W) Q.obj).ι
    rw [Category.id_comp, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
    have hpre : internalHomPrecomp (leftFibrationCotensorDiagEval π) Q.obj ≫
        internalHomPrecomp ((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) Q.obj = 𝟙 _ := by
      rw [internalHomPrecomp_comp, Category.assoc,
        leftFibrationCotensorDiagIncl_comp_diagEval π]
      simp [internalHomPrecomp]
    rw [hpre, Category.comp_id]
  have hcompEq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        (WY := pullbackEdgeMarkingAlong π W)
        (leftFibrationCotensorDiagEval π) hEvalMap Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong
          (bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
            (leftFibrationCotensorProj π)) W)
        ((bisimplicialDiagonalConstIso E).inv ≫
          bisimplicialDiagonalMap (leftFibrationCotensorIncl π)) hInclMap Q) := by
    rw [hcomp]
    exact isBicategoricalEquivalence_of_strictIso (Iso.refl _)
  exact IsBicategoricalEquivalence.of_comp_right hIncl hcompEq

end CotensorTrivialFibrationAndDiagEval

/-! ## Section 3: Bisimplicial transpose, disjoint unions (`sigmaSSet`), and row fibers -/

section BisimplicialTransposeSigmaAndRowFibers

/-- The transpose of a bisimplicial set `X : SimplexCategoryᵒᵖ ⥤ SSet.{u}`, swapping the
horizontal and vertical simplicial indices: `((bisimplicialTranspose X).obj p).obj q = (X.obj q).obj p`. -/
def bisimplicialTranspose (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj p :=
    { obj := fun q ↦ (X.obj q).obj p
      map := fun θ ↦ (X.map θ).app p
      map_id := fun q ↦ by simp
      map_comp := fun θ₁ θ₂ ↦ by simp }
  map η :=
    { app := fun q ↦ (X.obj q).map η
      naturality := fun {q₁ q₂} θ ↦ ((X.map θ).naturality η).symm }
  map_id p := by
    apply NatTrans.ext; funext q; exact (X.obj q).map_id p
  map_comp η₁ η₂ := by
    apply NatTrans.ext; funext q; exact (X.obj q).map_comp η₁ η₂

/-- Functoriality of `bisimplicialTranspose` on morphisms of bisimplicial sets. -/
def bisimplicialTransposeMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (Φ : X ⟶ Y) :
    bisimplicialTranspose X ⟶ bisimplicialTranspose Y where
  app p :=
    { app := fun q ↦ (Φ.app q).app p
      naturality := fun {q₁ q₂} θ ↦
        congrArg (fun t ↦ t.app p) (Φ.naturality θ) }
  naturality {p₁ p₂} η := by
    apply NatTrans.ext; funext q
    exact (Φ.app q).naturality η

/-- The diagonal of the transpose of a bisimplicial set is strictly isomorphic to the diagonal
of the original bisimplicial set. -/
def bisimplicialTransposeDiagIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    bisimplicialDiagonal (bisimplicialTranspose X) ≅ bisimplicialDiagonal X where
  hom :=
    { app := fun Δ ↦ 𝟙 _
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        rw [Category.comp_id, Category.id_comp]
        apply ConcreteCategory.hom_ext; intro x
        exact ConcreteCategory.congr_hom ((X.map θ).naturality θ) x }
  inv :=
    { app := fun Δ ↦ 𝟙 _
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        rw [Category.comp_id, Category.id_comp]
        apply ConcreteCategory.hom_ext; intro x
        exact ConcreteCategory.congr_hom ((X.map θ).naturality θ).symm x }
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Naturality of `bisimplicialTransposeDiagIso`. -/
lemma bisimplicialTransposeDiagIso_natural {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (Φ : X ⟶ Y) :
    bisimplicialDiagonalMap (bisimplicialTransposeMap Φ) ≫
        (bisimplicialTransposeDiagIso Y).hom =
      (bisimplicialTransposeDiagIso X).hom ≫ bisimplicialDiagonalMap Φ := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Canonical evaluation map `Δ[p] ⊗ (bisimplicialTranspose Z).obj p ⟶ bisimplicialDiagonal Z`
sending `(α : Δ ⟶ p, z : (Z.obj Δ).obj p)` to `(Z.obj Δ).map α.op z`. -/
def bisimplicialRowEval (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (p : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.obj p.unop ⊗ (bisimplicialTranspose Z).obj p ⟶ bisimplicialDiagonal Z where
  app Δ := TypeCat.ofHom fun pair ↦
    (Z.obj Δ).map (SSet.stdSimplex.objEquiv pair.1).op pair.2
  naturality {Δ₁ Δ₂} θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨α, z⟩
    change (Z.obj Δ₂).map (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.obj p.unop).map θ α)).op ((Z.map θ).app p z) =
      (Z.obj Δ₂).map θ ((Z.map θ).app Δ₁ ((Z.obj Δ₁).map (SSet.stdSimplex.objEquiv α).op z))
    have hα : SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj p.unop).map θ α) =
        θ.unop ≫ SSet.stdSimplex.objEquiv α := rfl
    rw [hα, op_comp, Functor.map_comp]
    simp only [types_comp_apply]
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.naturality (Z.map θ) (SSet.stdSimplex.objEquiv α).op) z
    simp only [types_comp_apply] at hnat
    rw [← hnat]
    rfl

/-- Naturality of `bisimplicialRowEval` in `Φ : X ⟶ Y`. -/
lemma bisimplicialRowEval_natural {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (Φ : X ⟶ Y)
    (p : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.obj p.unop ◁ (bisimplicialTransposeMap Φ).app p) ≫
        bisimplicialRowEval Y p =
      bisimplicialRowEval X p ≫ bisimplicialDiagonalMap Φ := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext
  rintro ⟨α, z⟩
  change (Y.obj Δ).map (SSet.stdSimplex.objEquiv α).op ((Φ.app Δ).app p z) =
    (Φ.app Δ).app Δ ((X.obj Δ).map (SSet.stdSimplex.objEquiv α).op z)
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.naturality (Φ.app Δ) (SSet.stdSimplex.objEquiv α).op) z
  simp only [types_comp_apply] at hnat
  exact hnat.symm

/-- Disjoint union (sigma) of a family of simplicial sets `F : I → SSet.{u}`. -/
def sigmaSSet {I : Type u} (F : I → SSet.{u}) : SSet.{u} where
  obj Δ := Sigma fun i : I ↦ (F i).obj Δ
  map θ := TypeCat.ofHom fun ⟨i, x⟩ ↦ ⟨i, (F i).map θ x⟩
  map_id Δ := by
    apply ConcreteCategory.hom_ext; rintro ⟨i, x⟩
    change (⟨i, (F i).map (𝟙 Δ) x⟩ : Sigma fun i ↦ (F i).obj Δ) = ⟨i, x⟩
    simp
  map_comp θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; rintro ⟨i, x⟩
    change (⟨i, (F i).map (θ₁ ≫ θ₂) x⟩ : Sigma fun i ↦ (F i).obj _) =
      ⟨i, (F i).map θ₂ ((F i).map θ₁ x)⟩
    simp

/-- Canonical inclusion `F i ⟶ sigmaSSet F`. -/
def sigmaSSetIncl {I : Type u} (F : I → SSet.{u}) (i : I) : F i ⟶ sigmaSSet F where
  app _ := TypeCat.ofHom fun x ↦ ⟨i, x⟩
  naturality {_ _} _ := rfl

/-- Componentwise map `sigmaSSet F ⟶ sigmaSSet G`. -/
def sigmaSSetMap {I : Type u} {F G : I → SSet.{u}} (f : ∀ i, F i ⟶ G i) :
    sigmaSSet F ⟶ sigmaSSet G where
  app Δ := TypeCat.ofHom fun ⟨i, x⟩ ↦ ⟨i, (f i).app Δ x⟩
  naturality {_ _} θ := by
    apply ConcreteCategory.hom_ext; rintro ⟨i, x⟩
    change (⟨i, (f i).app _ ((F i).map θ x)⟩ : Sigma fun i ↦ (G i).obj _) =
      ⟨i, (G i).map θ ((f i).app _ x)⟩
    rw [← NatTrans.naturality_apply]

private lemma horn_vertex_mem_local {n : ℕ} (k v : Fin (n + 3)) :
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v) ∈
      (SSet.horn.{u} (n + 2) k).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff]
  intro hsub
  have h3 : ∃ u : Fin (n + 3), u ≠ k ∧ u ≠ v := by
    by_cases h0 : (0 : Fin (n + 3)) ≠ k ∧ (0 : Fin (n + 3)) ≠ v
    · exact ⟨0, h0⟩
    · by_cases h1 : (1 : Fin (n + 3)) ≠ k ∧ (1 : Fin (n + 3)) ≠ v
      · exact ⟨1, h1⟩
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h
        · have h0v : (0 : Fin (n + 3)).val = 0 := rfl
          have h1v : (1 : Fin (n + 3)).val = 1 := rfl
          have hk : k.val = 2 := (congrArg Fin.val h).symm
          have h0' : (0 : Fin (n + 3)) = k ∨ (0 : Fin (n + 3)) = v := by tauto
          have h1' : (1 : Fin (n + 3)) = k ∨ (1 : Fin (n + 3)) = v := by tauto
          rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
            have := congrArg Fin.val h0' <;> have := congrArg Fin.val h1' <;> omega
        · have h0v : (0 : Fin (n + 3)).val = 0 := rfl
          have h1v : (1 : Fin (n + 3)).val = 1 := rfl
          have hv : v.val = 2 := (congrArg Fin.val h).symm
          have h0' : (0 : Fin (n + 3)) = k ∨ (0 : Fin (n + 3)) = v := by tauto
          have h1' : (1 : Fin (n + 3)) = k ∨ (1 : Fin (n + 3)) = v := by tauto
          rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
            have := congrArg Fin.val h0' <;> have := congrArg Fin.val h1' <;> omega
  obtain ⟨u, huk, huv⟩ := h3
  have hu : u ∈ Set.range ⇑(SSet.stdSimplex.asOrderHom
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v))) ∪ {k} := by
    rw [hsub]; trivial
  rcases hu with ⟨x, hx⟩ | hx
  · exact huv hx.symm
  · exact huk hx

private lemma horn_edge_to_apex_mem_local {n : ℕ} (k v : Fin (n + 3)) :
    ∃ e : (SSet.horn.{u} (n + 2) k) _⦋1⦌,
      ((SSet.horn.{u} (n + 2) k : SSet.{u}).δ (1 : Fin 2) e).1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (min v k)) ∧
      ((SSet.horn.{u} (n + 2) k : SSet.{u}).δ (0 : Fin 2) e).1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (max v k)) := by
  let φ : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ if (i : ℕ) = 0 then min v k else max v k, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hmem : SSet.stdSimplex.objEquiv.symm φ ∈ (SSet.horn.{u} (n + 2) k).obj (op ⦋1⦌) := by
    rw [SSet.mem_horn_iff]
    intro hsub
    have h3 : ∃ u : Fin (n + 3), u ≠ k ∧ u ≠ v := by
      by_cases h0 : (0 : Fin (n + 3)) ≠ k ∧ (0 : Fin (n + 3)) ≠ v
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : Fin (n + 3)) ≠ k ∧ (1 : Fin (n + 3)) ≠ v
        · exact ⟨1, h1⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h
          · have h0v : (0 : Fin (n + 3)).val = 0 := rfl
            have h1v : (1 : Fin (n + 3)).val = 1 := rfl
            have hk : k.val = 2 := (congrArg Fin.val h).symm
            have h0' : (0 : Fin (n + 3)) = k ∨ (0 : Fin (n + 3)) = v := by tauto
            have h1' : (1 : Fin (n + 3)) = k ∨ (1 : Fin (n + 3)) = v := by tauto
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
              have := congrArg Fin.val h0' <;> have := congrArg Fin.val h1' <;> omega
          · have h0v : (0 : Fin (n + 3)).val = 0 := rfl
            have h1v : (1 : Fin (n + 3)).val = 1 := rfl
            have hv : v.val = 2 := (congrArg Fin.val h).symm
            have h0' : (0 : Fin (n + 3)) = k ∨ (0 : Fin (n + 3)) = v := by tauto
            have h1' : (1 : Fin (n + 3)) = k ∨ (1 : Fin (n + 3)) = v := by tauto
            rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
              have := congrArg Fin.val h0' <;> have := congrArg Fin.val h1' <;> omega
    obtain ⟨u, huk, huv⟩ := h3
    have hu : u ∈ Set.range ⇑(SSet.stdSimplex.asOrderHom
        (SSet.stdSimplex.objEquiv.symm φ)) ∪ {k} := by
      rw [hsub]; trivial
    rcases hu with ⟨x, hx⟩ | hx
    · fin_cases x
      · change (if (0 : Fin 2).val = 0 then min v k else max v k) = u at hx
        simp only [Fin.val_zero, ↓reduceIte] at hx
        rcases min_choice v k with hm | hm <;> rw [hm] at hx
        · exact huv hx.symm
        · exact huk hx.symm
      · change (if (1 : Fin 2).val = 0 then min v k else max v k) = u at hx
        simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hx
        rcases max_choice v k with hm | hm <;> rw [hm] at hx
        · exact huv hx.symm
        · exact huk hx.symm
    · exact huk hx
  refine ⟨⟨SSet.stdSimplex.objEquiv.symm φ, hmem⟩, ?_, ?_⟩
  · apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  · apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl

/-- Disjoint union of quasicategories is a quasicategory. -/
lemma sigmaSSet_quasicategory {I : Type u} (F : I → SSet.{u})
    [∀ i, SSet.Quasicategory (F i)] :
    SSet.Quasicategory (sigmaSSet F) := by
  refine ⟨fun n k σ₀ h0 hn ↦ ?_⟩
  let vk : (SSet.horn.{u} (n + 2) k) _⦋0⦌ :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k),
      horn_vertex_mem_local k k⟩
  let i₀ : I := (σ₀.app (op ⦋0⦌) vk).1
  have hconst_vert : ∀ (v : Fin (n + 3)),
      (σ₀.app (op ⦋0⦌)
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v),
          horn_vertex_mem_local k v⟩).1 = i₀ := by
    intro v
    obtain ⟨e, he0, he1⟩ := horn_edge_to_apex_mem_local.{u} k v
    have hsrc := congrArg Sigma.fst
      (NatTrans.naturality_apply σ₀ (SimplexCategory.δ (1 : Fin 2)).op e)
    have htgt := congrArg Sigma.fst
      (NatTrans.naturality_apply σ₀ (SimplexCategory.δ (0 : Fin 2)).op e)
    change (σ₀.app (op ⦋0⦌) ((SSet.horn.{u} (n + 2) k : SSet.{u}).δ (1 : Fin 2) e)).1 =
      (σ₀.app (op ⦋1⦌) e).1 at hsrc
    change (σ₀.app (op ⦋0⦌) ((SSet.horn.{u} (n + 2) k : SSet.{u}).δ (0 : Fin 2) e)).1 =
      (σ₀.app (op ⦋1⦌) e).1 at htgt
    have hmin_max :
        (σ₀.app (op ⦋0⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (min v k)),
            horn_vertex_mem_local k (min v k)⟩).1 =
        (σ₀.app (op ⦋0⦌)
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (max v k)),
            horn_vertex_mem_local k (max v k)⟩).1 := by
      have h1 : (SSet.horn.{u} (n + 2) k : SSet.{u}).δ (1 : Fin 2) e =
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (min v k)),
            horn_vertex_mem_local k (min v k)⟩ := Subtype.ext he0
      have h2 : (SSet.horn.{u} (n + 2) k : SSet.{u}).δ (0 : Fin 2) e =
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (max v k)),
            horn_vertex_mem_local k (max v k)⟩ := Subtype.ext he1
      rw [← h1, ← h2, hsrc, ← htgt]
    rcases le_total v k with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hmin_max
      exact hmin_max
    · rw [min_eq_right hle, max_eq_left hle] at hmin_max
      exact hmin_max.symm
  have hconst : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (SSet.horn.{u} (n + 2) k).obj Δ),
      (σ₀.app Δ x).1 = i₀ := by
    intro Δ x
    let c0 : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop 0
    have hnat := congrArg Sigma.fst (NatTrans.naturality_apply σ₀ c0.op x)
    change (σ₀.app (op ⦋0⦌) ((SSet.horn.{u} (n + 2) k : SSet.{u}).map c0.op x)).1 =
      (σ₀.app Δ x).1 at hnat
    rw [← hnat]
    let v : Fin (n + 3) := (SSet.stdSimplex.objEquiv x.1).toOrderHom 0
    have hv : (SSet.horn.{u} (n + 2) k : SSet.{u}).map c0.op x =
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v),
          horn_vertex_mem_local k v⟩ := by
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [hv]
    exact hconst_vert v
  let σ₀' : (SSet.horn.{u} (n + 2) k : SSet.{u}) ⟶ F i₀ :=
    { app := fun Δ ↦ TypeCat.ofHom fun x ↦ cast (by rw [hconst Δ x]) (σ₀.app Δ x).2
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        have hnat := NatTrans.naturality_apply σ₀ θ x
        change σ₀.app Δ₂ ((SSet.horn.{u} (n + 2) k : SSet.{u}).map θ x) =
          (⟨(σ₀.app Δ₁ x).1, (F (σ₀.app Δ₁ x).1).map θ (σ₀.app Δ₁ x).2⟩ :
            Sigma fun i ↦ (F i).obj Δ₂) at hnat
        have h1 : (σ₀.app Δ₁ x).1 = i₀ := hconst Δ₁ x
        have h2 : (σ₀.app Δ₂ ((SSet.horn.{u} (n + 2) k : SSet.{u}).map θ x)).1 = i₀ := hconst Δ₂ _
        have hheq : HEq (cast (by rw [h2])
            (σ₀.app Δ₂ ((SSet.horn.{u} (n + 2) k : SSet.{u}).map θ x)).2)
            ((F i₀).map θ (cast (by rw [h1]) (σ₀.app Δ₁ x).2)) := by
          refine (cast_heq _ _).trans ?_
          have h2' : HEq (σ₀.app Δ₂ ((SSet.horn.{u} (n + 2) k : SSet.{u}).map θ x)).2
              ((F (σ₀.app Δ₁ x).1).map θ (σ₀.app Δ₁ x).2) := by
            rw [hnat]
          have hF : ∀ {j₁ j₂ : I} (hj : j₁ = j₂) (y : (F j₁).obj Δ₁),
              HEq ((F j₁).map θ y) ((F j₂).map θ (cast (by rw [hj]) y)) := by
            rintro j _ rfl y; rfl
          exact h2'.trans (hF h1 _)
        exact eq_of_heq hheq }
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn σ₀'
  refine ⟨τ ≫ sigmaSSetIncl F i₀, ?_⟩
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
  have hτx := ConcreteCategory.congr_hom (NatTrans.congr_app hτ Δ) x
  simp only [NatTrans.comp_app, types_comp_apply] at hτx ⊢
  change σ₀.app Δ x = ⟨i₀, τ.app Δ ((SSet.horn.{u} (n + 2) k).ι.app Δ x)⟩
  rw [← hτx]
  apply Sigma.ext (hconst Δ x)
  change HEq (σ₀.app Δ x).2 (cast (by rw [hconst Δ x]) (σ₀.app Δ x).2)
  exact (cast_heq _ _).symm

private noncomputable def homotopyOfTwoIso_local {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (α : let _ : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y; f ≅ g) :
    { H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ Y.obj //
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = f.hom ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = g.hom ∧
      ∀ x : X.obj _⦋0⦌,
        EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
            ((Δ[1] : SSet.{u}) ⊗ X.obj).obj (op ⦋1⦌)))) } := by
  let _ : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  let e := internalHomEdgeOfTwoIso α
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence α
  let H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ Y.obj :=
    (β_ (Δ[1] : SSet.{u}) X.obj).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  refine ⟨H, ?_, ?_, ?_⟩
  · have hv0 : (SSet.const stdSimplex1Vertex0 : X.obj ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom)) := by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      have hfac : (SimplexCategory.const Δ.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.const Δ.unop ⦋1⦌ 0 := by ext i; rfl
      change ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋1⦌ 0).op e.edge =
        ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom))
      rw [← hfac, op_comp, Functor.map_comp]
      simp only [types_comp_apply]
      exact congrArg (((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
        e.src_eq
    have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H =
        CartesianMonoidalCategory.lift (𝟙 X.obj)
          (SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom))) ≫
          (ihom.ev X.obj).app Y.obj := by
      dsimp only [H]
      rw [MonoidalClosed.uncurry_eq]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [hv0]
    rw [hcomp]
    have hcurry : CartesianMonoidalCategory.lift (𝟙 X.obj)
          (SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom))) =
        (ρ_ X.obj).inv ≫ (X.obj ◁ MonoidalClosed.curry' f.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.naturality (MonoidalClosed.curry' f.hom)
            (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
          PUnit.unit
        simp only [types_comp_apply] at hnat
        change ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
            ((MonoidalClosed.curry' f.hom).app (op ⦋0⦌) PUnit.unit) =
          (MonoidalClosed.curry' f.hom).app Δ ((CartesianMonoidalCategory.toUnit X.obj).app Δ x)
        rw [← hnat]
        congr 1
    have hcur : MonoidalClosed.uncurry (MonoidalClosed.curry' f.hom) = (ρ_ X.obj).hom ≫ f.hom := by
      unfold MonoidalClosed.curry'; simp
    rw [hcurry, Category.assoc, ← MonoidalClosed.uncurry_eq, hcur, Iso.inv_hom_id_assoc]
  · have hv1 : (SSet.const stdSimplex1Vertex1 : X.obj ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom)) := by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      have hfac : (SimplexCategory.const Δ.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.const Δ.unop ⦋1⦌ 1 := by ext i; rfl
      change ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋1⦌ 1).op e.edge =
        ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom))
      rw [← hfac, op_comp, Functor.map_comp]
      simp only [types_comp_apply]
      exact congrArg (((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
        e.tgt_eq
    have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H =
        CartesianMonoidalCategory.lift (𝟙 X.obj)
          (SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom))) ≫
          (ihom.ev X.obj).app Y.obj := by
      dsimp only [H]
      rw [MonoidalClosed.uncurry_eq]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [hv1]
    rw [hcomp]
    have hcurry : CartesianMonoidalCategory.lift (𝟙 X.obj)
          (SSet.const (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom))) =
        (ρ_ X.obj).inv ≫ (X.obj ◁ MonoidalClosed.curry' g.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.naturality (MonoidalClosed.curry' g.hom)
            (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
          PUnit.unit
        simp only [types_comp_apply] at hnat
        change ((ihom X.obj).obj Y.obj).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
            ((MonoidalClosed.curry' g.hom).app (op ⦋0⦌) PUnit.unit) =
          (MonoidalClosed.curry' g.hom).app Δ ((CartesianMonoidalCategory.toUnit X.obj).app Δ x)
        rw [← hnat]
        congr 1
    have hcur : MonoidalClosed.uncurry (MonoidalClosed.curry' g.hom) = (ρ_ X.obj).hom ≫ g.hom := by
      unfold MonoidalClosed.curry'; simp
    rw [hcurry, Category.assoc, ← MonoidalClosed.uncurry_eq, hcur, Iso.inv_hom_id_assoc]
  · intro x
    have : SSet.Quasicategory Y.obj := Y.property
    have happ := internalHomEdgeApp_isEquivalence e he x
    have hedge : (internalHomEdgeApp e x).edge =
        H.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
            ((Δ[1] : SSet.{u}) ⊗ X.obj).obj (op ⦋1⦌)) := by
      have h1 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e.edge := by
        exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
      have hH : H = (β_ (Δ[1] : SSet.{u}) X.obj).hom ≫
          (X.obj ◁ SSet.yonedaEquiv.symm e.edge) ≫ (ihom.ev X.obj).app Y.obj := by
        dsimp only [H]; rw [MonoidalClosed.uncurry_eq]
      rw [hH]
      change (internalHomEdgeApp e x).edge =
        ((ihom.ev X.obj).app Y.obj).app (op ⦋1⦌)
          (X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
            (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      rw [h1]
      simp only [internalHomEdgeApp, SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge,
        internalHomEvaluationAtVertex]
      rfl
    exact edgeIsEquivalence_of_edge_eq_local hedge.symm happ

/-- A componentwise bicategorical equivalence between families of quasicategories induces a
bicategorical equivalence on their disjoint union `sigmaSSet`. -/
theorem sigmaSSet_isBicategoricalEquivalence {I : Type u}
    (F G : I → SSet.{u}) [∀ i, SSet.Quasicategory (F i)] [∀ i, SSet.Quasicategory (G i)]
    (f : ∀ i, F i ⟶ G i)
    (hf : ∀ i, IsBicategoricalEquivalence
      (ObjectProperty.homMk (f i) :
        (⟨F i, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨G i, inferInstance⟩)) :
    have : SSet.Quasicategory (sigmaSSet F) := sigmaSSet_quasicategory F
    have : SSet.Quasicategory (sigmaSSet G) := sigmaSSet_quasicategory G
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (sigmaSSetMap f) :
        (⟨sigmaSSet F, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨sigmaSSet G, inferInstance⟩) := by
  have : SSet.Quasicategory (sigmaSSet F) := sigmaSSet_quasicategory F
  have : SSet.Quasicategory (sigmaSSet G) := sigmaSSet_quasicategory G
  choose e he using hf
  let g : ∀ i, G i ⟶ F i := fun i ↦ (e i).inv.hom
  let hUnit : ∀ i, _ := fun i ↦ homotopyOfTwoIso_local (e i).unit
  let hCounit : ∀ i, _ := fun i ↦ homotopyOfTwoIso_local (e i).counit
  let QF : SSet.QCat.{u} := ⟨sigmaSSet F, inferInstance⟩
  let QG : SSet.QCat.{u} := ⟨sigmaSSet G, inferInstance⟩
  let fQ : QF ⟶ QG := ObjectProperty.homMk (sigmaSSetMap f)
  let gQ : QG ⟶ QF := ObjectProperty.homMk (sigmaSSetMap g)
  let Hunit : (Δ[1] : SSet.{u}) ⊗ QF.obj ⟶ QF.obj :=
    { app := fun Δ ↦ TypeCat.ofHom fun ⟨t, ⟨i, x⟩⟩ ↦ ⟨i, (hUnit i).1.app Δ (t, x)⟩
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨i, x⟩⟩
        change (⟨i, (hUnit i).1.app Δ₂ ((Δ[1] : SSet.{u}).map θ t, (F i).map θ x)⟩ :
            Sigma fun i ↦ (F i).obj Δ₂) =
          ⟨i, (F i).map θ ((hUnit i).1.app Δ₁ (t, x))⟩
        have hnat := NatTrans.naturality_apply (hUnit i).1 θ
          ((t, x) : ((Δ[1] : SSet.{u}) ⊗ F i).obj Δ₁)
        exact congrArg (fun z ↦ (⟨i, z⟩ : Sigma fun i ↦ (F i).obj Δ₂)) hnat }
  have hU0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QF.obj) ≫ Hunit =
      (𝟙 QF : QF ⟶ QF).hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨i, x⟩
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (hUnit i).2.1 Δ) x
    change (hUnit i).1.app Δ ((SSet.const stdSimplex1Vertex0 : F i ⟶ Δ[1]).app Δ x, x) = x at hi
    change (⟨i, (hUnit i).1.app Δ
        ((SSet.const stdSimplex1Vertex0 : F i ⟶ Δ[1]).app Δ x, x)⟩ :
      Sigma fun i ↦ (F i).obj Δ) = ⟨i, x⟩
    rw [hi]
  have hU1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 QF.obj) ≫ Hunit =
      (fQ ≫ gQ).hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨i, x⟩
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (hUnit i).2.2.1 Δ) x
    have hfi : (e i).hom.hom = f i := congrArg InducedCategory.Hom.hom (he i)
    change (hUnit i).1.app Δ ((SSet.const stdSimplex1Vertex1 : F i ⟶ Δ[1]).app Δ x, x) =
      ((e i).hom.hom ≫ (e i).inv.hom).app Δ x at hi
    rw [hfi] at hi
    change (⟨i, (hUnit i).1.app Δ
        ((SSet.const stdSimplex1Vertex1 : F i ⟶ Δ[1]).app Δ x, x)⟩ :
      Sigma fun i ↦ (F i).obj Δ) = ⟨i, (g i).app Δ ((f i).app Δ x)⟩
    rw [hi]
    rfl
  have hUpt : ∀ x : QF.obj _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk' (Hunit.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          QF.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ QF.obj).obj (op ⦋1⦌)))) := by
    rintro ⟨i, x⟩
    exact edgeIsEquivalence_of_edge_eq_local rfl (((hUnit i).2.2.2 x).map (sigmaSSetIncl F i))
  let Hcounit : (Δ[1] : SSet.{u}) ⊗ QG.obj ⟶ QG.obj :=
    { app := fun Δ ↦ TypeCat.ofHom fun ⟨t, ⟨i, y⟩⟩ ↦ ⟨i, (hCounit i).1.app Δ (t, y)⟩
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨i, y⟩⟩
        change (⟨i, (hCounit i).1.app Δ₂ ((Δ[1] : SSet.{u}).map θ t, (G i).map θ y)⟩ :
            Sigma fun i ↦ (G i).obj Δ₂) =
          ⟨i, (G i).map θ ((hCounit i).1.app Δ₁ (t, y))⟩
        have hnat := NatTrans.naturality_apply (hCounit i).1 θ
          ((t, y) : ((Δ[1] : SSet.{u}) ⊗ G i).obj Δ₁)
        exact congrArg (fun z ↦ (⟨i, z⟩ : Sigma fun i ↦ (G i).obj Δ₂)) hnat }
  have hC0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QG.obj) ≫ Hcounit =
      (gQ ≫ fQ).hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨i, y⟩
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (hCounit i).2.1 Δ) y
    have hfi : (e i).hom.hom = f i := congrArg InducedCategory.Hom.hom (he i)
    change (hCounit i).1.app Δ ((SSet.const stdSimplex1Vertex0 : G i ⟶ Δ[1]).app Δ y, y) =
      ((e i).inv.hom ≫ (e i).hom.hom).app Δ y at hi
    rw [hfi] at hi
    change (⟨i, (hCounit i).1.app Δ
        ((SSet.const stdSimplex1Vertex0 : G i ⟶ Δ[1]).app Δ y, y)⟩ :
      Sigma fun i ↦ (G i).obj Δ) = ⟨i, (f i).app Δ ((g i).app Δ y)⟩
    rw [hi]
    rfl
  have hC1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 QG.obj) ≫ Hcounit =
      (𝟙 QG : QG ⟶ QG).hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨i, y⟩
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (hCounit i).2.2.1 Δ) y
    change (hCounit i).1.app Δ ((SSet.const stdSimplex1Vertex1 : G i ⟶ Δ[1]).app Δ y, y) = y at hi
    change (⟨i, (hCounit i).1.app Δ
        ((SSet.const stdSimplex1Vertex1 : G i ⟶ Δ[1]).app Δ y, y)⟩ :
      Sigma fun i ↦ (G i).obj Δ) = ⟨i, y⟩
    rw [hi]
  have hCpt : ∀ y : QG.obj _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk' (Hcounit.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          QG.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
          ((Δ[1] : SSet.{u}) ⊗ QG.obj).obj (op ⦋1⦌)))) := by
    rintro ⟨i, y⟩
    exact edgeIsEquivalence_of_edge_eq_local rfl (((hCounit i).2.2.2 y).map (sigmaSSetIncl G i))
  exact isBicategoricalEquivalence_of_twoIsos fQ gQ
    (homotopyToTwoIso Hunit hU0 hU1 hUpt)
    (homotopyToTwoIso Hcounit hC0 hC1 hCpt)

/-- Row fiber of a bisimplicial set `X` over `pB : X ⟶ constBisimplicial B` at horizontal
simplex `σ : B.obj p`: its `q`-simplices are `{ x : (X.obj q).obj p // (pB.app q).app p x = σ }`. -/
def bisimplicialRowFiber (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {B : SSet.{u}}
    (pB : X ⟶ constBisimplicial B) (p : SimplexCategoryᵒᵖ) (σ : B.obj p) : SSet.{u} where
  obj q := { x : (X.obj q).obj p // (pB.app q).app p x = σ }
  map θ := TypeCat.ofHom fun ⟨x, hx⟩ ↦
    ⟨(X.map θ).app p x, by
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (pB.naturality θ) p) x
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      exact hnat.trans hx⟩
  map_id q := by
    apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id q) p) x
  map_comp θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp θ₁ θ₂) p) x

/-- Induced map on row fibers from a bisimplicial map `Φ : X ⟶ Y` over `B`. -/
def bisimplicialRowFiberMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    {pX : X ⟶ constBisimplicial B} {pY : Y ⟶ constBisimplicial B}
    (Φ : X ⟶ Y) (hΦ : Φ ≫ pY = pX) (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    bisimplicialRowFiber X pX p σ ⟶ bisimplicialRowFiber Y pY p σ where
  app q := TypeCat.ofHom fun ⟨x, hx⟩ ↦
    ⟨(Φ.app q).app p x, by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun t ↦ t.app q) hΦ) p) x
      simp only [NatTrans.comp_app, types_comp_apply] at h
      exact h.trans hx⟩
  naturality {_ _} θ := by
    apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality θ) p) x

/-- Decomposition `(bisimplicialTranspose X).obj p ≅ sigmaSSet (fun σ ↦ bisimplicialRowFiber X pB p σ)`. -/
def bisimplicialTransposeRowSigmaIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) {B : SSet.{u}}
    (pB : X ⟶ constBisimplicial B) (p : SimplexCategoryᵒᵖ) :
    (bisimplicialTranspose X).obj p ≅
      sigmaSSet (fun σ : B.obj p ↦ bisimplicialRowFiber X pB p σ) where
  hom :=
    { app := fun q ↦ TypeCat.ofHom fun x ↦ ⟨(pB.app q).app p x, ⟨x, rfl⟩⟩
      naturality := fun {q₁ q₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (pB.naturality θ) p) x
        simp only [NatTrans.comp_app, types_comp_apply] at hnat
        change (⟨(pB.app q₂).app p ((X.map θ).app p x), ⟨(X.map θ).app p x, rfl⟩⟩ :
            Sigma fun σ : B.obj p ↦ (bisimplicialRowFiber X pB p σ).obj q₂) =
          ⟨(pB.app q₁).app p x, ⟨(X.map θ).app p x, hnat⟩⟩
        have hσ : ∀ {σ₁ σ₂ : B.obj p} (_ : σ₁ = σ₂) (y : (X.obj q₂).obj p)
            (hy₁ : (pB.app q₂).app p y = σ₁) (hy₂ : (pB.app q₂).app p y = σ₂),
            (⟨σ₁, ⟨y, hy₁⟩⟩ : Sigma fun σ ↦ (bisimplicialRowFiber X pB p σ).obj q₂) =
              ⟨σ₂, ⟨y, hy₂⟩⟩ := by
          rintro σ _ rfl y _ _; rfl
        exact hσ hnat _ _ _ }
  inv :=
    { app := fun q ↦ TypeCat.ofHom fun ⟨_, ⟨x, _⟩⟩ ↦ x
      naturality := fun {_ _} _ ↦ rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨σ, ⟨x, hx⟩⟩
    subst hx; rfl

/-- Naturality of `bisimplicialTransposeRowSigmaIso` with respect to `Φ : X ⟶ Y` over `B`. -/
lemma bisimplicialTransposeRowSigmaIso_natural
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    {pX : X ⟶ constBisimplicial B} {pY : Y ⟶ constBisimplicial B}
    (Φ : X ⟶ Y) (hΦ : Φ ≫ pY = pX) (p : SimplexCategoryᵒᵖ) :
    (bisimplicialTransposeMap Φ).app p ≫ (bisimplicialTransposeRowSigmaIso Y pY p).hom =
      (bisimplicialTransposeRowSigmaIso X pX p).hom ≫
        sigmaSSetMap (fun σ ↦ bisimplicialRowFiberMap Φ hΦ p σ) := by
  apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro x
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun t ↦ t.app q) hΦ) p) x
  simp only [NatTrans.comp_app, types_comp_apply] at h
  change (⟨(pY.app q).app p ((Φ.app q).app p x), ⟨(Φ.app q).app p x, rfl⟩⟩ :
      Sigma fun σ : B.obj p ↦ (bisimplicialRowFiber Y pY p σ).obj q) =
    ⟨(pX.app q).app p x, ⟨(Φ.app q).app p x, h⟩⟩
  have hσ : ∀ {σ₁ σ₂ : B.obj p} (_ : σ₁ = σ₂) (y : (Y.obj q).obj p)
      (hy₁ : (pY.app q).app p y = σ₁) (hy₂ : (pY.app q).app p y = σ₂),
      (⟨σ₁, ⟨y, hy₁⟩⟩ : Sigma fun σ ↦ (bisimplicialRowFiber Y pY p σ).obj q) =
        ⟨σ₂, ⟨y, hy₂⟩⟩ := by
    rintro σ _ rfl y _ _; rfl
  exact hσ h _ _ _

/-- The `0`-th vertex of a `p`-simplex `σ : B.obj p`. -/
def vertexZeroOfSimplex {B : SSet.{u}} {p : SimplexCategoryᵒᵖ} (σ : B.obj p) : B _⦋0⦌ :=
  B.map (SimplexCategory.const ⦋0⦌ p.unop 0).op σ

/-- The simplicial fiber of a map `π : E ⟶ B` over a vertex `b : B _⦋0⦌`. -/
def simplexFiber {E B : SSet.{u}} (π : E ⟶ B) (b : B _⦋0⦌) : SSet.{u} where
  obj Δ := { e : E.obj Δ // π.app Δ e = B.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op b }
  map θ := TypeCat.ofHom fun ⟨e, he⟩ ↦
    ⟨E.map θ e, by
      have hnat := NatTrans.naturality_apply π θ e
      rw [hnat, he]
      have hcomp := ConcreteCategory.congr_hom
        (B.map_comp (SimplexCategory.const _ ⦋0⦌ 0).op θ) b
      simp only [types_comp_apply] at hcomp
      rw [← hcomp]
      rfl⟩
  map_id Δ := by
    apply ConcreteCategory.hom_ext; rintro ⟨e, he⟩; apply Subtype.ext; simp
  map_comp θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; rintro ⟨e, he⟩; apply Subtype.ext; simp

/-- Canonical inclusion `simplexFiber π b ⟶ E`. -/
def simplexFiberIncl {E B : SSet.{u}} (π : E ⟶ B) (b : B _⦋0⦌) :
    simplexFiber π b ⟶ E where
  app _ := TypeCat.ofHom Subtype.val
  naturality {_ _} _ := rfl

/-- The unique terminal map `simplexFiber π b ⟶ Δ[0]` is a `LeftFibration` whenever `π` is. -/
instance simplexFiber_leftFibration {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (b : B _⦋0⦌) :
    LeftFibration (SSet.stdSimplex.isTerminalObj₀.from (simplexFiber π b)) := by
  refine ⟨?_⟩
  rintro _ _ _ h
  cases h with
  | @intro n i hi =>
  refine ⟨fun {top bot} hsq ↦ ?_⟩
  have hsqE : CommSq (top ≫ simplexFiberIncl π b) (SSet.horn.{u} (n + 1) i).ι π
      (SSet.const b) := by
    constructor
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    exact (top.app Δ x).2
  have : HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι π :=
    LeftFibration.hasLiftingProperty π hi
  let τ : (Δ[n + 1] : SSet.{u}) ⟶ E := hsqE.lift
  let l : (Δ[n + 1] : SSet.{u}) ⟶ simplexFiber π b :=
    { app := fun Δ ↦ TypeCat.ofHom fun x ↦
        ⟨τ.app Δ x, ConcreteCategory.congr_hom (NatTrans.congr_app hsqE.fac_right Δ) x⟩
      naturality := fun {_ _} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        exact NatTrans.naturality_apply τ θ x }
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hsqE.fac_left Δ) x
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The fiber `simplexFiber π b` of a left fibration `π : E ⟶ B` over any vertex `b` is a
quasicategory. -/
lemma simplexFiber_quasicategory {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π] (b : B _⦋0⦌) :
    SSet.Quasicategory (simplexFiber π b) :=
  quasicategory_of_leftFibration (SSet.stdSimplex.isTerminalObj₀.from (simplexFiber π b))

/-- Every edge in the fiber `simplexFiber π b` of a left fibration is an equivalence edge. -/
lemma simplexFiber_edgeIsEquivalence {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (b : B _⦋0⦌) {x y : (simplexFiber π b) _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  let q := SSet.stdSimplex.isTerminalObj₀.from (simplexFiber π b)
  have h0 : EdgeIsEquivalence (e.map q) := by
    have heq : (e.map q).edge =
        (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).edge :=
      Subsingleton.elim _ _
    exact edgeIsEquivalence_of_edge_eq_local heq.symm
      (edgeIsEquivalence_id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  exact LeftFibration.edgeIsEquivalence_of_map q e h0

/-- Universal property of the row fiber of `leftFibrationCotensorBiSSet π` over `σ : B.obj p`:
maps `K ⟶ bisimplicialRowFiber (leftFibrationCotensorBiSSet π) (leftFibrationCotensorProj π) p σ`
biject naturally with maps `f : Δ[p] ⊗ K ⟶ E` such that `f ≫ π = fst ≫ SSet.yonedaEquiv.symm σ`. -/
noncomputable def leftFibrationCotensorRowFiberHomEquiv {E B : SSet.{u}} (π : E ⟶ B)
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) (K : SSet.{u}) :
    (K ⟶ bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
        (leftFibrationCotensorProj π) p σ) ≃
      { f : SSet.stdSimplex.obj p.unop ⊗ K ⟶ E //
        f ≫ π = CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) K ≫
          SSet.yonedaEquiv.symm σ } where
  toFun u :=
    ⟨{ app := fun Δ ↦ TypeCat.ofHom fun pair ↦
        ((u.app Δ pair.2).1.1.2).app Δ (pair.1, SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))
       naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨α, k⟩
        have hu := congrArg Subtype.val (NatTrans.naturality_apply u θ k)
        change ((u.app Δ₂ (K.map θ k)).1.1.2).app Δ₂
            ((SSet.stdSimplex.obj p.unop).map θ α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ₂.unop)) =
          E.map θ (((u.app Δ₁ k).1.1.2).app Δ₁
            (α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop)))
        have hnat := NatTrans.naturality_apply (u.app Δ₁ k).1.1.2 θ
          ((α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop)) :
            (SSet.stdSimplex.obj p.unop ⊗ SSet.stdSimplex.obj Δ₁.unop).obj Δ₁)
        rw [← hnat]
        have hu2 : (u.app Δ₂ (K.map θ k)).1.1.2 =
            (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map θ.unop) ≫ (u.app Δ₁ k).1.1.2 :=
          congrArg (fun z ↦ z.1.2) hu
        rw [hu2]
        change ((u.app Δ₁ k).1.1.2).app Δ₂
            ((SSet.stdSimplex.obj p.unop).map θ α,
              (SSet.stdSimplex.map θ.unop).app Δ₂ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ₂.unop))) =
          ((u.app Δ₁ k).1.1.2).app Δ₂
            ((SSet.stdSimplex.obj p.unop).map θ α,
              (SSet.stdSimplex.obj Δ₁.unop).map θ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop)))
        congr 2 },
     by
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, k⟩
      have hcomp := ConcreteCategory.congr_hom
        (NatTrans.congr_app (u.app Δ k).1.2 Δ)
        ((α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)) :
          (SSet.stdSimplex.obj p.unop ⊗ SSet.stdSimplex.obj Δ.unop).obj Δ)
      simp only [NatTrans.comp_app, types_comp_apply] at hcomp
      change π.app Δ (((u.app Δ k).1.1.2).app Δ (α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))) =
        (SSet.yonedaEquiv.symm σ).app Δ α
      rw [hcomp]
      have hproj : (u.app Δ k).1.1.1 = SSet.yonedaEquiv.symm σ := by
        have hp : SSet.yonedaEquiv (u.app Δ k).1.1.1 = σ := (u.app Δ k).2
        exact SSet.yonedaEquiv.injective (hp.trans (SSet.yonedaEquiv.apply_symm_apply σ).symm)
      rw [hproj]
      rfl⟩
  invFun f :=
    { app := fun Δ ↦ TypeCat.ofHom fun k ↦
        ⟨⟨(SSet.yonedaEquiv.symm σ,
            (SSet.stdSimplex.obj p.unop ◁ SSet.yonedaEquiv.symm k) ≫ f.1), by
          rw [Category.assoc, f.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc]⟩,
         SSet.yonedaEquiv.apply_symm_apply σ⟩
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro k
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · change (SSet.stdSimplex.obj p.unop ◁ SSet.yonedaEquiv.symm (K.map θ k)) ≫ f.1 =
            (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map θ.unop) ≫
              (SSet.stdSimplex.obj p.unop ◁ SSet.yonedaEquiv.symm k) ≫ f.1
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
          congr 2
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have h1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm k) θ
            (SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop))
          have h2 : (SSet.yonedaEquiv.symm k).app Δ₁ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ₁.unop)) =
              k := Equiv.apply_symm_apply SSet.yonedaEquiv k
          rw [h2] at h1
          exact h1.symm }
  left_inv u := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro k
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · have hp : SSet.yonedaEquiv (u.app Δ k).1.1.1 = σ := (u.app Δ k).2
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply σ).trans hp.symm)
    · apply NatTrans.ext; funext Δ'; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
      let θ : Δ ⟶ Δ' := (SSet.stdSimplex.objEquiv β).op
      have hu := congrArg (fun z ↦ z.1.1.2) (NatTrans.naturality_apply u θ k)
      have hβ : (SSet.yonedaEquiv.symm k).app Δ' β = K.map θ k := by
        have h1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm k) θ
          (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))
        have h2 : (SSet.stdSimplex.obj Δ.unop).map θ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)) =
            β := by
          apply SSet.stdSimplex.objEquiv.injective
          change SSet.stdSimplex.objEquiv β ≫ 𝟙 _ = SSet.stdSimplex.objEquiv β
          exact Category.comp_id _
        have h3 : (SSet.yonedaEquiv.symm k).app Δ (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)) =
            k := Equiv.apply_symm_apply SSet.yonedaEquiv k
        rw [h2, h3] at h1
        exact h1
      change ((u.app Δ' ((SSet.yonedaEquiv.symm k).app Δ' β)).1.1.2).app Δ'
          (α, SSet.stdSimplex.objEquiv.symm (𝟙 Δ'.unop)) =
        ((u.app Δ k).1.1.2).app Δ' (α, β)
      rw [hβ]
      have hu' : (u.app Δ' (K.map θ k)).1.1.2 =
          (SSet.stdSimplex.obj p.unop ◁ SSet.stdSimplex.map θ.unop) ≫ (u.app Δ k).1.1.2 := hu
      rw [hu']
      change ((u.app Δ k).1.1.2).app Δ'
          (α, (SSet.stdSimplex.map θ.unop).app Δ' (SSet.stdSimplex.objEquiv.symm (𝟙 Δ'.unop))) =
        ((u.app Δ k).1.1.2).app Δ' (α, β)
      congr 2
      apply SSet.stdSimplex.objEquiv.injective
      change 𝟙 _ ≫ SSet.stdSimplex.objEquiv β = SSet.stdSimplex.objEquiv β
      exact Category.id_comp _
  right_inv f := by
    apply Subtype.ext
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, k⟩
    change f.1.app Δ (α, (SSet.yonedaEquiv.symm k).app Δ
        (SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))) = f.1.app Δ (α, k)
    congr 2
    exact Equiv.apply_symm_apply SSet.yonedaEquiv k

/-- Naturality of `leftFibrationCotensorRowFiberHomEquiv` in `K`. -/
lemma leftFibrationCotensorRowFiberHomEquiv_natural_left {E B : SSet.{u}} (π : E ⟶ B)
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) {K' K : SSet.{u}} (g : K' ⟶ K)
    (u : K ⟶ bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
      (leftFibrationCotensorProj π) p σ) :
    (leftFibrationCotensorRowFiberHomEquiv π p σ K' (g ≫ u)).1 =
      (SSet.stdSimplex.obj p.unop ◁ g) ≫ (leftFibrationCotensorRowFiberHomEquiv π p σ K u).1 := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, k'⟩; rfl

/-- Evaluation at the `0`-th vertex of `Δ[p]`:
`bisimplicialRowFiber (leftFibrationCotensorBiSSet π) (leftFibrationCotensorProj π) p σ ⟶ simplexFiber π (vertexZeroOfSimplex σ)`. -/
def leftFibrationCotensorRowFiberEvalZero {E B : SSet.{u}} (π : E ⟶ B)
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    bisimplicialRowFiber (leftFibrationCotensorBiSSet π) (leftFibrationCotensorProj π) p σ ⟶
      simplexFiber π (vertexZeroOfSimplex σ) where
  app q := TypeCat.ofHom fun x ↦
    ⟨(x.1.1.2).app q
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop p.unop 0),
       SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)), by
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app x.1.2 q)
        ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop p.unop 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)) :
          (SSet.stdSimplex.obj p.unop ⊗ SSet.stdSimplex.obj q.unop).obj q)
      simp only [NatTrans.comp_app, types_comp_apply] at hcomp
      rw [hcomp]
      have hproj : x.1.1.1 = SSet.yonedaEquiv.symm σ := by
        have hp : SSet.yonedaEquiv x.1.1.1 = σ := x.2
        exact SSet.yonedaEquiv.injective (hp.trans (SSet.yonedaEquiv.apply_symm_apply σ).symm)
      rw [hproj]
      change B.map (SimplexCategory.const q.unop p.unop 0).op σ =
        B.map (SimplexCategory.const q.unop ⦋0⦌ 0).op
          (B.map (SimplexCategory.const ⦋0⦌ p.unop 0).op σ)
      have hfc := ConcreteCategory.congr_hom
        (B.map_comp (SimplexCategory.const ⦋0⦌ p.unop 0).op
          (SimplexCategory.const q.unop ⦋0⦌ 0).op) σ
      simp only [types_comp_apply] at hfc
      rw [← hfc]
      rfl⟩
  naturality {q₁ q₂} θ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    have hnat := NatTrans.naturality_apply x.1.1.2 θ
      ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop p.unop 0),
        SSet.stdSimplex.objEquiv.symm (𝟙 q₁.unop)) :
        (SSet.stdSimplex.obj p.unop ⊗ SSet.stdSimplex.obj q₁.unop).obj q₁)
    change x.1.1.2.app q₂
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q₂.unop p.unop 0),
         (SSet.stdSimplex.map θ.unop).app q₂ (SSet.stdSimplex.objEquiv.symm (𝟙 q₂.unop))) =
      E.map θ (x.1.1.2.app q₁
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop p.unop 0),
         SSet.stdSimplex.objEquiv.symm (𝟙 q₁.unop)))
    rw [← hnat]
    congr 1

private lemma leftFibrationCotensorRowFiberHomEquiv_evalZero {E B : SSet.{u}} (π : E ⟶ B)
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) (K : SSet.{u})
    (u : K ⟶ bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
      (leftFibrationCotensorProj π) p σ) :
    CartesianMonoidalCategory.lift
        (SSet.stdSimplex.isTerminalObj₀.from K ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ p.unop 0))
        (𝟙 K) ≫
      (leftFibrationCotensorRowFiberHomEquiv π p σ K u).1 =
      u ≫ leftFibrationCotensorRowFiberEvalZero π p σ ≫ simplexFiberIncl π _ := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro k
  change ((u.app Δ k).1.1.2).app Δ
      ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ p.unop 0)).app Δ
        ((SSet.stdSimplex.isTerminalObj₀.from K).app Δ k),
       SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)) =
    ((u.app Δ k).1.1.2).app Δ
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const Δ.unop p.unop 0),
       SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop))
  congr 2

/-- For a left fibration `π : E ⟶ B`, `leftFibrationCotensorRowFiberEvalZero π p σ` has the
right lifting property against every boundary inclusion `∂Δ[m] ↪ Δ[m]`. -/
lemma leftFibrationCotensorRowFiberEvalZero_hasLiftingProperty_boundary
    {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) (m : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} m).ι (leftFibrationCotensorRowFiberEvalZero π p σ) := by
  refine ⟨fun {top bot} hsq ↦ ?_⟩
  let v0 : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj p.unop :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ p.unop 0)
  have hv0 : leftAnodyneExtensions v0 := leftAnodyneExtensions_vertexZeroIncl_local p.unop.len
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    v0 (SSet.boundary.{u} m).ι
  have hι : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq hv0
  let fTop := leftFibrationCotensorRowFiberHomEquiv π p σ (∂Δ[m] : SSet.{u}) top
  have hcompat :
      (v0 ▷ (∂Δ[m] : SSet.{u})) ≫ fTop.1 =
      ((Δ[0] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) ≫
        (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ≫
          bot ≫ simplexFiberIncl π _) := by
    rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, ← Category.assoc (SSet.boundary.{u} m).ι,
      ← hsq.w, Category.assoc]
    have hev := leftFibrationCotensorRowFiberHomEquiv_evalZero π p σ (∂Δ[m] : SSet.{u}) top
    rw [← hev]
    have hfac : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫
          CartesianMonoidalCategory.lift
            (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[m] : SSet.{u}) ≫ v0)
            (𝟙 (∂Δ[m] : SSet.{u})) =
        (v0 ▷ (∂Δ[m] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerRight_fst]
        have hterm : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫
              SSet.stdSimplex.isTerminalObj₀.from (∂Δ[m] : SSet.{u}) =
            CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) :=
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, hterm]
      · simp
    rw [← Category.assoc, hfac]
  let α : sq.pt ⟶ E := sq.isPushout.desc
    fTop.1
    (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ≫
      bot ≫ simplexFiberIncl π _)
    hcompat
  have hsq_π : CommSq α sq.ι π
      (CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) (Δ[m] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm σ) := by
    constructor
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc, fTop.2]
      change CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) (∂Δ[m] : SSet.{u}) ≫
          SSet.yonedaEquiv.symm σ =
        (SSet.stdSimplex.obj p.unop ◁ (SSet.boundary.{u} m).ι) ≫
          CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) (Δ[m] : SSet.{u}) ≫
          SSet.yonedaEquiv.symm σ
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
      change (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ≫
          bot ≫ simplexFiberIncl π _) ≫ π =
        (v0 ▷ (Δ[m] : SSet.{u})) ≫
          CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) (Δ[m] : SSet.{u}) ≫
          SSet.yonedaEquiv.symm σ
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
      change π.app Δ ((bot.app Δ x).1) =
        (SSet.yonedaEquiv.symm σ).app Δ (v0.app Δ t)
      rw [(bot.app Δ x).2]
      change B.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          (B.map (SimplexCategory.const ⦋0⦌ p.unop 0).op σ) =
        B.map (SSet.stdSimplex.objEquiv (v0.app Δ t)).op σ
      have hfc := ConcreteCategory.congr_hom
        (B.map_comp (SimplexCategory.const ⦋0⦌ p.unop 0).op
          (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) σ
      simp only [types_comp_apply] at hfc
      rw [← hfc]
      congr 2
  have : HasLiftingProperty sq.ι π := hι π (LeftFibration.mem (p := π))
  let τ : SSet.stdSimplex.obj p.unop ⊗ (Δ[m] : SSet.{u}) ⟶ E := hsq_π.lift
  have hτL : sq.ι ≫ τ = α := hsq_π.fac_left
  have hτR : τ ≫ π =
      CartesianMonoidalCategory.fst (SSet.stdSimplex.obj p.unop) (Δ[m] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm σ := hsq_π.fac_right
  let l : (Δ[m] : SSet.{u}) ⟶
      bisimplicialRowFiber (leftFibrationCotensorBiSSet π) (leftFibrationCotensorProj π) p σ :=
    (leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u})).symm ⟨τ, hτR⟩
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (leftFibrationCotensorRowFiberHomEquiv π p σ (∂Δ[m] : SSet.{u})).injective
    apply Subtype.ext
    rw [leftFibrationCotensorRowFiberHomEquiv_natural_left]
    have hl : (leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u}) l).1 = τ :=
      congrArg Subtype.val
        ((leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u})).apply_symm_apply
          ⟨τ, hτR⟩)
    rw [hl]
    have h1 := congrArg (fun u ↦ sq.inl ≫ u) hτL
    rw [← Category.assoc, sq.inl_ι, sq.isPushout.inl_desc] at h1
    exact h1
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    have hev := ConcreteCategory.congr_hom
      (NatTrans.congr_app (leftFibrationCotensorRowFiberHomEquiv_evalZero π p σ
        (Δ[m] : SSet.{u}) l) Δ) x
    change ((leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u}) l).1).app Δ
        ((CartesianMonoidalCategory.lift
            (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ v0)
            (𝟙 (Δ[m] : SSet.{u}))).app Δ x) =
      ((leftFibrationCotensorRowFiberEvalZero π p σ).app Δ (l.app Δ x)).1 at hev
    change ((leftFibrationCotensorRowFiberEvalZero π p σ).app Δ (l.app Δ x)).1 = (bot.app Δ x).1
    rw [← hev]
    have hl : (leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u}) l).1 = τ :=
      congrArg Subtype.val
        ((leftFibrationCotensorRowFiberHomEquiv π p σ (Δ[m] : SSet.{u})).apply_symm_apply
          ⟨τ, hτR⟩)
    have h2 := congrArg (fun u ↦ sq.inr ≫ u) hτL
    rw [← Category.assoc, sq.inr_ι, sq.isPushout.inr_desc] at h2
    change (v0 ▷ (Δ[m] : SSet.{u})) ≫ τ =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ≫
        bot ≫ simplexFiberIncl π _ at h2
    have hfac : CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ v0)
          (𝟙 (Δ[m] : SSet.{u})) =
        CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}))
          (𝟙 (Δ[m] : SSet.{u})) ≫ (v0 ▷ (Δ[m] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have heq : CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ v0)
          (𝟙 (Δ[m] : SSet.{u})) ≫ τ =
        bot ≫ simplexFiberIncl π _ := by
      rw [hfac, Category.assoc, h2, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
    rw [hl]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app heq Δ) x

/-- For a left fibration `π : E ⟶ B`, `leftFibrationCotensorRowFiberEvalZero π p σ` is a
trivial Kan fibration (`(monomorphisms SSet.{u}).rlp`). -/
theorem leftFibrationCotensorRowFiberEvalZero_mem_monomorphisms_rlp
    {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    (monomorphisms SSet.{u}).rlp (leftFibrationCotensorRowFiberEvalZero π p σ) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  exact leftFibrationCotensorRowFiberEvalZero_hasLiftingProperty_boundary π p σ m

/-- For a left fibration `π : E ⟶ B`, every row fiber of `leftFibrationCotensorBiSSet π` is
a quasicategory. -/
lemma leftFibrationCotensorRowFiber_quasicategory
    {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    SSet.Quasicategory
      (bisimplicialRowFiber (leftFibrationCotensorBiSSet π) (leftFibrationCotensorProj π) p σ) := by
  have _ : SSet.Quasicategory (simplexFiber π (vertexZeroOfSimplex σ)) :=
    simplexFiber_quasicategory π (vertexZeroOfSimplex σ)
  have hTriv := leftFibrationCotensorRowFiberEvalZero_mem_monomorphisms_rlp π p σ
  refine ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  obtain ⟨τF, hτF⟩ := SSet.Quasicategory.hornFilling h0 hn
    (σ₀ ≫ leftFibrationCotensorRowFiberEvalZero π p σ)
  have : HasLiftingProperty (SSet.horn.{u} (n + 2) i).ι
      (leftFibrationCotensorRowFiberEvalZero π p σ) :=
    hTriv (SSet.horn.{u} (n + 2) i).ι (monomorphisms.infer_property _)
  have hsq : CommSq σ₀ (SSet.horn.{u} (n + 2) i).ι
      (leftFibrationCotensorRowFiberEvalZero π p σ) τF := ⟨hτF⟩
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

/-- For a left fibration `π : E ⟶ B`, `leftFibrationCotensorRowFiberEvalZero π p σ` is a
bicategorical equivalence of quasicategories. -/
theorem leftFibrationCotensorRowFiberEvalZero_isBicategoricalEquivalence
    {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    have : SSet.Quasicategory
        (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
          (leftFibrationCotensorProj π) p σ) :=
      leftFibrationCotensorRowFiber_quasicategory π p σ
    have : SSet.Quasicategory (simplexFiber π (vertexZeroOfSimplex σ)) :=
      simplexFiber_quasicategory π (vertexZeroOfSimplex σ)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (leftFibrationCotensorRowFiberEvalZero π p σ) :
        (⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
            (leftFibrationCotensorProj π) p σ, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨simplexFiber π (vertexZeroOfSimplex σ), inferInstance⟩) := by
  have : SSet.Quasicategory
      (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
        (leftFibrationCotensorProj π) p σ) :=
    leftFibrationCotensorRowFiber_quasicategory π p σ
  have : SSet.Quasicategory (simplexFiber π (vertexZeroOfSimplex σ)) :=
    simplexFiber_quasicategory π (vertexZeroOfSimplex σ)
  let evQ : (⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
      (leftFibrationCotensorProj π) p σ, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨simplexFiber π (vertexZeroOfSimplex σ), inferInstance⟩ :=
    ObjectProperty.homMk (leftFibrationCotensorRowFiberEvalZero π p σ)
  exact monoRLP_isBicategoricalEquivalence evQ
    (leftFibrationCotensorRowFiberEvalZero_mem_monomorphisms_rlp π p σ)

/-- Every edge in a row fiber of `leftFibrationCotensorBiSSet π` is an equivalence edge. -/
lemma leftFibrationCotensorRowFiber_edgeIsEquivalence
    {E B : SSet.{u}} (π : E ⟶ B) [LeftFibration π]
    (p : SimplexCategoryᵒᵖ) (σ : B.obj p)
    {x y : (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
        (leftFibrationCotensorProj π) p σ) _⦋0⦌}
    (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  have : SSet.Quasicategory
      (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
        (leftFibrationCotensorProj π) p σ) :=
    leftFibrationCotensorRowFiber_quasicategory π p σ
  have : SSet.Quasicategory (simplexFiber π (vertexZeroOfSimplex σ)) :=
    simplexFiber_quasicategory π (vertexZeroOfSimplex σ)
  have hTriv := leftFibrationCotensorRowFiberEvalZero_mem_monomorphisms_rlp π p σ
  have hq : LeftFibration (leftFibrationCotensorRowFiberEvalZero π p σ) := by
    refine ⟨?_⟩
    rintro _ _ _ h
    cases h with
    | @intro n i _ =>
    exact hTriv _ (monomorphisms.infer_property _)
  exact LeftFibration.edgeIsEquivalence_of_map (leftFibrationCotensorRowFiberEvalZero π p σ) e
    (simplexFiber_edgeIsEquivalence π (vertexZeroOfSimplex σ)
      (e.map (leftFibrationCotensorRowFiberEvalZero π p σ)))

end BisimplicialTransposeSigmaAndRowFibers

/-! ## Section 4A: Unmarked Bisimplicial Diagonal Theorem (Categorical Equivalences) -/

section UnmarkedBisimplicialDiagonal

/-- Quasicategory morphism `Fun(Y, Q) ⟶ Fun(X, Q)` induced by precomposition with `f : X ⟶ Y`. -/
private def internalHomPrecompQCat {X Y : SSet.{u}} (f : X ⟶ Y) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    (⟨(ihom Y).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(ihom X).obj Q.obj, inferInstance⟩ :=
  ObjectProperty.homMk (internalHomPrecomp f Q.obj)

/-- For any monomorphism `i : A ⟶ B` in `SSet.{u}`, pulling back `minimalEdgeMarking B`
along `i` recovers `minimalEdgeMarking A`. -/
private lemma pullbackEdgeMarking_minimal_of_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    pullbackEdgeMarking (minimalEdgeMarking B) i = minimalEdgeMarking A := by
  apply diagonalFiltration_edgeMarking_ext
  intro e
  constructor
  · rintro ⟨b, hb⟩
    let a : A _⦋0⦌ := A.δ (1 : Fin 2) e
    have hia : i.app (op ⦋0⦌) a = b := by
      have hnat := NatTrans.naturality_apply i (SimplexCategory.δ (1 : Fin 2)).op e
      change i.app (op ⦋0⦌) a = B.δ (1 : Fin 2) (i.app (op ⦋1⦌) e) at hnat
      rw [hnat, hb]
      exact (SSet.Edge.id b).src_eq
    have heq : i.app (op ⦋1⦌) e = i.app (op ⦋1⦌) (SSet.Edge.id a).edge := by
      rw [hb]
      have hnat := NatTrans.naturality_apply i (SimplexCategory.σ (0 : Fin 1)).op a
      change i.app (op ⦋1⦌) (SSet.Edge.id a).edge = (SSet.Edge.id (i.app (op ⦋0⦌) a)).edge at hnat
      rw [hnat, hia]
    have hinj : Function.Injective (i.app (op ⦋1⦌)) := by
      have hmono : Mono (i.app (op ⦋1⦌)) := inferInstance
      exact (CategoryTheory.mono_iff_injective (i.app (op ⦋1⦌))).1 hmono
    exact ⟨a, hinj heq⟩
  · rintro ⟨a, rfl⟩
    exact ⟨i.app (op ⦋0⦌) a, by
      have hnat := NatTrans.naturality_apply i (SimplexCategory.σ (0 : Fin 1)).op a
      exact hnat⟩

/-- For any monomorphism `i : A ⟶ B` in `SSet.{u}` and quasicategory `Q`, precomposition
`internalHomPrecomp i Q.obj` is a `QCatIsofibration`. -/
private lemma internalHomPrecomp_isofibration_of_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (Q : SSet.QCat.{u}) :
    QCatIsofibration (internalHomPrecomp i Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hrel : QCatIsofibration
      (relativeInternalHomPrecompOfMarking (WX := pullbackEdgeMarking (minimalEdgeMarking B) i)
        (WY := minimalEdgeMarking B) i (fun _ h ↦ h) Q) :=
    qcatIsofibration_relativeInternalHomPrecomp_of_mono
      (WK := pullbackEdgeMarking (minimalEdgeMarking B) i)
      (WL := minimalEdgeMarking B) i (fun _ h ↦ h) Q
  have hmin : pullbackEdgeMarking (minimalEdgeMarking B) i = minimalEdgeMarking A :=
    pullbackEdgeMarking_minimal_of_mono i
  let eB := relativeInternalHomMinimalIso B Q.obj
  let eA := relativeInternalHomMinimalIso A Q.obj
  have hfac : internalHomPrecomp i Q.obj =
      eB.inv ≫
        relativeInternalHomPrecompOfMarking (WX := pullbackEdgeMarking (minimalEdgeMarking B) i)
          (WY := minimalEdgeMarking B) i (fun _ h ↦ h) Q ≫
        (subcomplexIsoOfEq (by rw [hmin] :
          relativeInternalHom (pullbackEdgeMarking (minimalEdgeMarking B) i) Q.obj =
            relativeInternalHom (minimalEdgeMarking A) Q.obj)).hom ≫
        eA.hom := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (relativeInternalHomPrecompOfMarking_comp_ι
        (WX := pullbackEdgeMarking (minimalEdgeMarking B) i)
        (WY := minimalEdgeMarking B) i (fun _ h ↦ h) Q) Δ)
      (eB.inv.app Δ x)
    simp only [NatTrans.comp_app, types_comp_apply] at h1
    exact h1.symm
  rw [hfac]
  have h1 : QCatIsofibration eB.inv :=
    qcatIsofibration_of_iso eB.symm
  have h2 : QCatIsofibration
      ((subcomplexIsoOfEq (by rw [hmin] :
        relativeInternalHom (pullbackEdgeMarking (minimalEdgeMarking B) i) Q.obj =
          relativeInternalHom (minimalEdgeMarking A) Q.obj)).hom ≫ eA.hom) :=
    qcatIsofibration_of_iso
      ((subcomplexIsoOfEq (by rw [hmin])).trans eA)
  exact qcatIsofibration_comp h1 (qcatIsofibration_comp hrel h2)

/-- Pushout gluing for unmarked categorical equivalences: a morphism of pushout squares in
`SSet.{u}` with monic left legs whose `A, B, C` components induce bicategorical equivalences on
`Fun(-, Q)` also induces a bicategorical equivalence on `Fun(D_Y, Q) ⟶ Fun(D_X, Q)`. -/
private lemma internalHomPrecomp_isBicategoricalEquivalence_of_isPushout
    {AX BX CX DX AY BY CY DY : SSet.{u}}
    {fX : AX ⟶ BX} {gX : AX ⟶ CX} {iX' : BX ⟶ DX} {gX' : CX ⟶ DX}
    {fY : AY ⟶ BY} {gY : AY ⟶ CY} {iY' : BY ⟶ DY} {gY' : CY ⟶ DY}
    [Mono fX] [Mono fY]
    (hpoX : IsPushout fX gX iX' gX') (hpoY : IsPushout fY gY iY' gY')
    (uA : AX ⟶ AY) (uB : BX ⟶ BY) (uC : CX ⟶ CY) (uD : DX ⟶ DY)
    (hAB : uA ≫ fY = fX ≫ uB) (hAC : uA ≫ gY = gX ≫ uC)
    (hBD : uB ≫ iY' = iX' ≫ uD) (hCD : uC ≫ gY' = gX' ≫ uD)
    (Q : SSet.QCat.{u})
    (hA : IsBicategoricalEquivalence (internalHomPrecompQCat uA Q))
    (hB : IsBicategoricalEquivalence (internalHomPrecompQCat uB Q))
    (hC : IsBicategoricalEquivalence (internalHomPrecompQCat uC Q)) :
    IsBicategoricalEquivalence (internalHomPrecompQCat uD Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hpbY := internalHomPrecomp_isPullback_of_isPushout hpoY Q.obj
  have hpbX := internalHomPrecomp_isPullback_of_isPushout hpoX Q.obj
  have hqY : QCatIsofibration (internalHomPrecomp fY Q.obj) :=
    internalHomPrecomp_isofibration_of_mono fY Q
  have hqX : QCatIsofibration (internalHomPrecomp fX Q.obj) :=
    internalHomPrecomp_isofibration_of_mono fX Q
  have hpbEq := isBicategoricalEquivalence_pullback_of_isofibrations hpbY hpbX hqY hqX
    (internalHomPrecomp uC Q.obj) (internalHomPrecomp uB Q.obj) (internalHomPrecomp uA Q.obj)
    (by rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hAC])
    (by rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hAB])
    hC hB hA
  have hlift : hpbX.lift
      (internalHomPrecomp gY' Q.obj ≫ internalHomPrecomp uC Q.obj)
      (internalHomPrecomp iY' Q.obj ≫ internalHomPrecomp uB Q.obj)
      (by
        rw [internalHomPrecomp_comp, internalHomPrecomp_comp,
          internalHomPrecomp_comp, internalHomPrecomp_comp,
          ← Category.assoc, ← Category.assoc, ← hAC, ← hAB,
          Category.assoc, Category.assoc, hpoY.w]) =
      internalHomPrecomp uD Q.obj := by
    apply hpbX.hom_ext
    · rw [hpbX.lift_fst, internalHomPrecomp_comp, internalHomPrecomp_comp, hCD]
    · rw [hpbX.lift_snd, internalHomPrecomp_comp, internalHomPrecomp_comp, hBD]
  have heq :
      (ObjectProperty.homMk
        (hpbX.lift
          (internalHomPrecomp gY' Q.obj ≫ internalHomPrecomp uC Q.obj)
          (internalHomPrecomp iY' Q.obj ≫ internalHomPrecomp uB Q.obj)
          (by
            rw [internalHomPrecomp_comp, internalHomPrecomp_comp,
              internalHomPrecomp_comp, internalHomPrecomp_comp,
              ← Category.assoc, ← Category.assoc, ← hAC, ← hAB,
              Category.assoc, Category.assoc, hpoY.w])) :
        (⟨(ihom DY).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom DX).obj Q.obj, inferInstance⟩) =
      internalHomPrecompQCat uD Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hlift
  exact heq ▸ hpbEq

/-- An isomorphism `e : X ≅ Y` induces a bicategorical equivalence `Fun(Y, Q) ⟶ Fun(X, Q)`. -/
private lemma internalHomPrecomp_isBicategoricalEquivalence_of_iso {X Y : SSet.{u}}
    (e : X ≅ Y) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (internalHomPrecompQCat e.hom Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let isoQ : (⟨(ihom Y).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom X).obj Q.obj, inferInstance⟩ :=
    { hom := internalHomPrecompQCat e.hom Q
      inv := internalHomPrecompQCat e.inv Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp e.hom Q.obj ≫ internalHomPrecomp e.inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, e.inv_hom_id]
        simp [internalHomPrecomp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp e.inv Q.obj ≫ internalHomPrecomp e.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, e.hom_inv_id]
        simp [internalHomPrecomp] }
  exact isBicategoricalEquivalence_of_strictIso isoQ

/-- Transport `IsBicategoricalEquivalence` of `internalHomPrecompQCat` across isomorphisms. -/
private lemma internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
    {X₁ X₂ Y₁ Y₂ : SSet.{u}} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hsq : f₁ ≫ eY.hom = eX.hom ≫ f₂)
    (Q : SSet.QCat.{u})
    (hf₁ : IsBicategoricalEquivalence (internalHomPrecompQCat f₁ Q)) :
    IsBicategoricalEquivalence (internalHomPrecompQCat f₂ Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hfac : internalHomPrecompQCat f₂ Q =
      internalHomPrecompQCat eY.hom Q ≫
        internalHomPrecompQCat f₁ Q ≫
        internalHomPrecompQCat eX.inv Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp f₂ Q.obj =
      internalHomPrecomp eY.hom Q.obj ≫
        internalHomPrecomp f₁ Q.obj ≫
        internalHomPrecomp eX.inv Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    have hf₂ : eX.inv ≫ f₁ ≫ eY.hom = f₂ := by
      rw [hsq, ← Category.assoc, eX.inv_hom_id, Category.id_comp]
    rw [Category.assoc, hf₂]
  rw [hfac]
  exact (internalHomPrecomp_isBicategoricalEquivalence_of_iso eY Q).comp
    (hf₁.comp (internalHomPrecomp_isBicategoricalEquivalence_of_iso eX.symm Q))

/-- Any morphism between empty simplicial sets induces a bicategorical equivalence on `Fun(-, Q)`. -/
private lemma internalHomPrecomp_isBicategoricalEquivalence_of_isEmpty
    {X Y : SSet.{u}} (hX : ∀ Δ, IsEmpty (X.obj Δ)) (hY : ∀ Δ, IsEmpty (Y.obj Δ))
    (f : X ⟶ Y) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (internalHomPrecompQCat f Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let e : X ≅ Y :=
    { hom := f
      inv :=
        { app := fun Δ ↦ TypeCat.ofHom fun y ↦ (hY Δ).elim y
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro y; exact (hY _).elim y }
      hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x; exact (hX Δ).elim x
      inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y; exact (hY Δ).elim y }
  exact internalHomPrecomp_isBicategoricalEquivalence_of_iso e Q

/-- If `f : X ⟶ Y` induces bicategorical equivalences `Fun(Y, Q') ⟶ Fun(X, Q')` for all
quasicategories `Q'`, then `𝟙 K ⊗ₘ f : K ⊗ X ⟶ K ⊗ Y` does too for any `K : SSet.{u}`. -/
private lemma internalHomPrecomp_whiskerLeft_isBicategoricalEquivalence
    (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ Q : SSet.QCat.{u}, IsBicategoricalEquivalence (internalHomPrecompQCat f Q))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (internalHomPrecompQCat (𝟙 K ⊗ₘ f) Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let Q' : SSet.QCat.{u} := ⟨(ihom K).obj Q.obj, inferInstance⟩
  let eX : (⟨(ihom (K ⊗ X)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom X).obj Q'.obj, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (ihomTensorIso K X Q.obj).hom
      inv := ObjectProperty.homMk (ihomTensorIso K X Q.obj).inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (ihomTensorIso K X Q.obj).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (ihomTensorIso K X Q.obj).inv_hom_id }
  let eY : (⟨(ihom (K ⊗ Y)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom Y).obj Q'.obj, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (ihomTensorIso K Y Q.obj).hom
      inv := ObjectProperty.homMk (ihomTensorIso K Y Q.obj).inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (ihomTensorIso K Y Q.obj).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (ihomTensorIso K Y Q.obj).inv_hom_id }
  have hfac : internalHomPrecompQCat (𝟙 K ⊗ₘ f) Q =
      eY.hom ≫ internalHomPrecompQCat f Q' ≫ eX.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp (𝟙 K ⊗ₘ f) Q.obj =
      (ihomTensorIso K Y Q.obj).hom ≫ internalHomPrecomp f Q'.obj ≫ (ihomTensorIso K X Q.obj).inv
    dsimp only [internalHomPrecomp, Q']
    rw [← Category.assoc, ← ihomTensorIso_natural_right K f Q.obj, Category.assoc,
      (ihomTensorIso K X Q.obj).hom_inv_id, Category.comp_id]
  rw [hfac]
  exact (isBicategoricalEquivalence_of_strictIso eY).comp
    ((hf Q').comp (isBicategoricalEquivalence_of_strictIso eX.symm))

/-- Unmarked partial latching induction: if `φ : X ⟶ Y` induces bicategorical equivalences on
`Fun(Y_n, Q) ⟶ Fun(X_n, Q)` for all `n, Q`, then so does `horizLatchingPartialMap φ n r`
for all `r ≤ n`. -/
private lemma horizLatchingPartialMap_internalHomPrecomp_isBicategoricalEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (hlevel : ∀ (n : ℕ) (Q : SSet.QCat.{u}),
      IsBicategoricalEquivalence (internalHomPrecompQCat (φ.app (op ⦋n⦌)) Q)) :
    ∀ (n r : ℕ), r ≤ n → ∀ (Q : SSet.QCat.{u}),
      IsBicategoricalEquivalence (internalHomPrecompQCat (horizLatchingPartialMap φ n r) Q) := by
  intro n
  induction n with
  | zero =>
    intro r hr Q
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    exact internalHomPrecomp_isBicategoricalEquivalence_of_isEmpty
      (X := (horizLatchingPartial X 0 0 : SSet.{u}))
      (Y := (horizLatchingPartial Y 0 0 : SSet.{u}))
      (fun _ ↦ ⟨fun x ↦ False.elim x.2⟩) (fun _ ↦ ⟨fun y ↦ False.elim y.2⟩) _ Q
  | succ m ihm =>
    intro r
    induction r with
    | zero =>
      intro _ Q
      exact internalHomPrecomp_isBicategoricalEquivalence_of_isEmpty
        (X := (horizLatchingPartial X (m + 1) 0 : SSet.{u}))
        (Y := (horizLatchingPartial Y (m + 1) 0 : SSet.{u}))
        (fun _ ↦ ⟨fun x ↦ by rcases x.2 with ⟨i, hi, _⟩; exact Nat.not_lt_zero i.1 hi⟩)
        (fun _ ↦ ⟨fun y ↦ by rcases y.2 with ⟨i, hi, _⟩; exact Nat.not_lt_zero i.1 hi⟩)
        _ Q
    | succ r ihr =>
      intro hr Q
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
          · rcases hy with ⟨j, hj, z, rfl⟩; exact ⟨j, Nat.lt_succ_of_lt hj, z, rfl⟩
          · rcases hy with ⟨z, rfl⟩; exact ⟨i, Nat.lt_succ_self r, z, rfl⟩
        · intro Δ y hy
          rcases hy with ⟨j, hj, z, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
          · exact Or.inl ⟨j, hlt, z, rfl⟩
          · have hji : j = i := Fin.ext heq; subst hji; exact Or.inr ⟨z, rfl⟩
      have hsupY : UY ⊔ VY = horizLatchingPartial Y (m + 1) (r + 1) := by
        apply le_antisymm
        · refine sup_le (fun Δ y hy ↦ ?_) (fun Δ y hy ↦ ?_)
          · rcases hy with ⟨j, hj, z, rfl⟩; exact ⟨j, Nat.lt_succ_of_lt hj, z, rfl⟩
          · rcases hy with ⟨z, rfl⟩; exact ⟨i, Nat.lt_succ_self r, z, rfl⟩
        · intro Δ y hy
          rcases hy with ⟨j, hj, z, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
          · exact Or.inl ⟨j, hlt, z, rfl⟩
          · have hji : j = i := Fin.ext heq; subst hji; exact Or.inr ⟨z, rfl⟩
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
      let φSup : ((UX ⊔ VX : (X.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) ⟶
          ((UY ⊔ VY : (Y.obj (op ⦋m + 1⦌)).Subcomplex) : SSet.{u}) :=
        SSet.Subcomplex.lift ((UX ⊔ VX).ι ≫ φ.app (op ⦋m + 1⦌)) (by
          rintro Δ _ ⟨⟨y, hy⟩, rfl⟩
          rcases hy with hyU | hyV
          · rcases hyU with ⟨j, hj, z, rfl⟩
            exact Or.inl ⟨j, hj, (φ.app (op ⦋m⦌)).app Δ z,
              ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ j).op) Δ) z⟩
          · rcases hyV with ⟨z, rfl⟩
            exact Or.inr ⟨(φ.app (op ⦋m⦌)).app Δ z,
              (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z).symm⟩)
      have hEqV : IsBicategoricalEquivalence (internalHomPrecompQCat φV Q) :=
        internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
          (horizDegeneracyImageIso X i) (horizDegeneracyImageIso Y i)
          (φ.app (op ⦋m⦌)) φV (by
            apply (cancel_mono VY.ι).1
            apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro z
            exact (ConcreteCategory.congr_hom
              (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z).symm)
          Q (hlevel m Q)
      have hEqUV : IsBicategoricalEquivalence (internalHomPrecompQCat φUV Q) :=
        internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
          (horizLatchingPartialInfIso X hrlt) (horizLatchingPartialInfIso Y hrlt)
          (horizLatchingPartialMap φ m r) φUV (by
            apply (cancel_mono (UY ⊓ VY).ι).1
            apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro z
            exact (ConcreteCategory.congr_hom
              (NatTrans.congr_app (φ.naturality (SimplexCategory.σ i).op) Δ) z.1).symm)
          Q (ihm r hrm Q)
      have hEqU : IsBicategoricalEquivalence (internalHomPrecompQCat (horizLatchingPartialMap φ (m + 1) r) Q) :=
        ihr (Nat.le_of_lt hrlt) Q
      have hEqSup : IsBicategoricalEquivalence (internalHomPrecompQCat φSup Q) :=
        internalHomPrecomp_isBicategoricalEquivalence_of_isPushout
          (isPushout_subcomplex_union UX VX) (isPushout_subcomplex_union UY VY)
          φUV (horizLatchingPartialMap φ (m + 1) r) φV φSup
          (by ext Δ x; rfl) (by ext Δ x; rfl) (by ext Δ x; rfl) (by ext Δ x; rfl)
          Q hEqUV hEqU hEqV
      exact internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
        (subcomplexIsoOfEq hsupX) (subcomplexIsoOfEq hsupY)
        φSup (horizLatchingPartialMap φ (m + 1) (r + 1)) (by ext Δ x; rfl) Q hEqSup

/-- Unmarked horizontal latching equivalence: `horizLatchingMap φ n` induces a bicategorical
equivalence on `Fun(-, Q)`. -/
private lemma horizLatchingMap_internalHomPrecomp_isBicategoricalEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (hlevel : ∀ (n : ℕ) (Q : SSet.QCat.{u}),
      IsBicategoricalEquivalence (internalHomPrecompQCat (φ.app (op ⦋n⦌)) Q))
    (n : ℕ) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (internalHomPrecompQCat (horizLatchingMap φ n) Q) :=
  internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
    (subcomplexIsoOfEq (horizLatchingPartial_eq_horizLatching X n))
    (subcomplexIsoOfEq (horizLatchingPartial_eq_horizLatching Y n))
    (horizLatchingPartialMap φ n n) (horizLatchingMap φ n)
    (by ext Δ x; rfl) Q
    (horizLatchingPartialMap_internalHomPrecomp_isBicategoricalEquivalence φ hlevel n n le_rfl Q)

/-- Unmarked horizontal skeletal induction: `horizSkMap φ n` induces a bicategorical
equivalence on `Fun(-, Q)` for every `n : ℕ`. -/
private lemma horizSkMap_internalHomPrecomp_isBicategoricalEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (hlevel : ∀ (n : ℕ) (Q : SSet.QCat.{u}),
      IsBicategoricalEquivalence (internalHomPrecompQCat (φ.app (op ⦋n⦌)) Q)) :
    ∀ (n : ℕ) (Q : SSet.QCat.{u}),
      IsBicategoricalEquivalence (internalHomPrecompQCat (horizSkMap φ n) Q) := by
  intro n
  induction n with
  | zero =>
    intro Q
    exact internalHomPrecomp_isBicategoricalEquivalence_of_isEmpty
      (fun Δ ↦ ⟨fun x ↦ by rcases x.2 with ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk⟩)
      (fun Δ ↦ ⟨fun y ↦ by rcases y.2 with ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk⟩)
      _ Q
  | succ n ih =>
    intro Q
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
    let φSup : ((BX ⊔ LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) ⟶
        ((BY ⊔ LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
      SSet.Subcomplex.lift ((BX ⊔ LX).ι ≫ (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌))) (by
        rintro Δ _ ⟨⟨p, hp⟩, rfl⟩
        rcases hp with hp1 | hp2
        · exact Or.inl hp1
        · refine Or.inr ?_
          rcases hp2 with ⟨k, hk, σ, z, hz⟩
          refine ⟨k, hk, σ, (φ.app (op ⦋k⦌)).app Δ z, ?_⟩
          change (φ.app (op ⦋n⦌)).app Δ p.2 = _
          rw [hz]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality σ.op) Δ) z)
    have hEqB : IsBicategoricalEquivalence (internalHomPrecompQCat φB Q) := by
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
      exact internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj eBX eBY
        (𝟙 (∂Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) φB (by ext Δ p; rfl) Q
        (internalHomPrecomp_whiskerLeft_isBicategoricalEquivalence (∂Δ[n] : SSet.{u})
          (φ.app (op ⦋n⦌)) (hlevel n) Q)
    have hEqL : IsBicategoricalEquivalence (internalHomPrecompQCat φL Q) := by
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
      exact internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj eLX eLY
        (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ horizLatchingMap φ n) φL (by ext Δ p; rfl) Q
        (internalHomPrecomp_whiskerLeft_isBicategoricalEquivalence (Δ[n] : SSet.{u})
          (horizLatchingMap φ n)
          (horizLatchingMap_internalHomPrecomp_isBicategoricalEquivalence φ hlevel n) Q)
    have hEqBL : IsBicategoricalEquivalence (internalHomPrecompQCat φBL Q) := by
      let eBLX : (∂Δ[n] : SSet.{u}) ⊗ (horizLatching X n : SSet.{u}) ≅
          ((BX ⊓ LX : ((Δ[n] : SSet.{u}) ⊗ X.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      let eBLY : (∂Δ[n] : SSet.{u}) ⊗ (horizLatching Y n : SSet.{u}) ≅
          ((BY ⊓ LY : ((Δ[n] : SSet.{u}) ⊗ Y.obj (op ⦋n⦌)).Subcomplex) : SSet.{u}) :=
        { hom := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩, naturality := fun _ _ _ ↦ rfl }
          inv := { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, naturality := fun _ _ _ ↦ rfl }
          hom_inv_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
          inv_hom_id := by apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl }
      exact internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj eBLX eBLY
        (𝟙 (∂Δ[n] : SSet.{u}) ⊗ₘ horizLatchingMap φ n) φBL (by ext Δ p; rfl) Q
        (internalHomPrecomp_whiskerLeft_isBicategoricalEquivalence (∂Δ[n] : SSet.{u})
          (horizLatchingMap φ n)
          (horizLatchingMap_internalHomPrecomp_isBicategoricalEquivalence φ hlevel n) Q)
    have hEqSup : IsBicategoricalEquivalence (internalHomPrecompQCat φSup Q) :=
      internalHomPrecomp_isBicategoricalEquivalence_of_isPushout
        (isPushout_subcomplex_union BX LX) (isPushout_subcomplex_union BY LY)
        φBL φB φL φSup
        (by ext Δ p; rfl) (by ext Δ p; rfl) (by ext Δ p; rfl) (by ext Δ p; rfl)
        Q hEqBL hEqB hEqL
    have hEqU : IsBicategoricalEquivalence (internalHomPrecompQCat φU Q) :=
      internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
        (subcomplexIsoOfEq hsupX) (subcomplexIsoOfEq hsupY)
        φSup φU (by ext Δ p; rfl) Q hEqSup
    have hcell : IsBicategoricalEquivalence
        (internalHomPrecompQCat (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) Q) :=
      internalHomPrecomp_whiskerLeft_isBicategoricalEquivalence (Δ[n] : SSet.{u})
        (φ.app (op ⦋n⦌)) (hlevel n) Q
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
    exact internalHomPrecomp_isBicategoricalEquivalence_of_isPushout
      (horizSk_isPushout X n) (horizSk_isPushout Y n)
      φU (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ φ.app (op ⦋n⦌)) (horizSkMap φ n) (horizSkMap φ (n + 1))
      hAB hAC hBD hCD Q hEqU hcell (ih Q)

/-- The sequential tower `n ↦ Fun(horizSk X n, Q)` in `SSet.QCat.{u}`. -/
private def horizSkHomTower (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u}) :
    ℕᵒᵖ ⥤ SSet.QCat.{u} where
  obj j :=
    have : SSet.Quasicategory Q.obj := Q.property
    ⟨(ihom (horizSk X j.unop : SSet.{u})).obj Q.obj, inferInstance⟩
  map {j₁ j₂} f :=
    internalHomPrecompQCat (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop))) Q
  map_id j := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom (𝟙 j).unop))) Q.obj = 𝟙 _
    have hid : SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom (𝟙 j).unop)) =
        𝟙 (horizSk X j.unop : SSet.{u}) := by ext Δ x; rfl
    rw [hid]
    simp [internalHomPrecomp]
  map_comp {j₁ j₂ j₃} f g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj = internalHomPrecomp _ Q.obj ≫ internalHomPrecomp _ Q.obj
    rw [internalHomPrecomp_comp]
    rfl

private lemma horizSkHomTower_isofibration (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u})
    (n : ℕ) :
    QCatIsofibration (((horizSkHomTower X Q).map (homOfLE (Nat.le_succ n)).op).hom) :=
  internalHomPrecomp_isofibration_of_mono
    (SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n))) Q

private def horizSkHomTowerMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (Q : SSet.QCat.{u}) :
    horizSkHomTower Y Q ⟶ horizSkHomTower X Q where
  app j := internalHomPrecompQCat (horizSkMap φ j.unop) Q
  naturality {j₁ j₂} f := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj ≫ internalHomPrecomp _ Q.obj =
      internalHomPrecomp _ Q.obj ≫ internalHomPrecomp _ Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    rfl

private def horizSkHomDiagCone (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u}) :
    Cone (horizSkHomTower X Q ⋙ ObjectProperty.ι SSet.Quasicategory) where
  pt := (ihom (bisimplicialDiag X)).obj Q.obj
  π :=
    { app := fun j ↦ internalHomPrecomp (horizSk X j.unop).ι Q.obj
      naturality := fun j₁ j₂ f ↦ by
        dsimp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
          Functor.comp_map, Category.id_comp]
        change internalHomPrecomp (horizSk X j₂.unop).ι Q.obj =
          internalHomPrecomp (horizSk X j₁.unop).ι Q.obj ≫
            internalHomPrecomp (SSet.Subcomplex.homOfLE ((horizSk X).monotone (leOfHom f.unop))) Q.obj
        rw [internalHomPrecomp_comp, SSet.Subcomplex.homOfLE_ι] }

private lemma horizSkHomDiag_uncurry_indep (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u})
    (s : Cone (horizSkHomTower X Q ⋙ ObjectProperty.ι SSet.Quasicategory))
    (Δ : SimplexCategoryᵒᵖ) (x : (bisimplicialDiag X).obj Δ) (t : s.pt.obj Δ)
    {n m : ℕ} (hn : x ∈ (horizSk X n).obj Δ) (hm : x ∈ (horizSk X m).obj Δ) :
    (MonoidalClosed.uncurry (s.π.app (op n))).app Δ (⟨x, hn⟩, t) =
      (MonoidalClosed.uncurry (s.π.app (op m))).app Δ (⟨x, hm⟩, t) := by
  suffices hle : ∀ {a b : ℕ} (hab : a ≤ b) (ha : x ∈ (horizSk X a).obj Δ)
      (hb : x ∈ (horizSk X b).obj Δ),
      (MonoidalClosed.uncurry (s.π.app (op a))).app Δ (⟨x, ha⟩, t) =
        (MonoidalClosed.uncurry (s.π.app (op b))).app Δ (⟨x, hb⟩, t) by
    rcases le_total n m with hnm | hmn
    · exact hle hnm hn hm
    · exact (hle hmn hm hn).symm
  intro a b hab ha hb
  have hw := s.w (homOfLE hab).op
  dsimp only [Functor.comp_map, horizSkHomTower] at hw
  have huncurry : ((SSet.Subcomplex.homOfLE ((horizSk X).monotone hab)) ▷ s.pt) ≫
      MonoidalClosed.uncurry (s.π.app (op b)) =
      MonoidalClosed.uncurry (s.π.app (op a)) := by
    rw [← MonoidalClosed.uncurry_pre_app]
    exact congrArg MonoidalClosed.uncurry hw
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app huncurry Δ)
    ((⟨x, ha⟩, t) : ((horizSk X a : SSet.{u}) ⊗ s.pt).obj Δ)).symm

private lemma mem_horizSk_len_succ' (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Δ : SimplexCategoryᵒᵖ)
    (x : (bisimplicialDiag X).obj Δ) :
    x ∈ (horizSk X (Δ.unop.len + 1)).obj Δ :=
  ⟨Δ.unop.len, Nat.lt_succ_self _, 𝟙 Δ.unop, x, by simp⟩

private def horizSkHomDiag_uDiag (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u})
    (s : Cone (horizSkHomTower X Q ⋙ ObjectProperty.ι SSet.Quasicategory)) :
    bisimplicialDiag X ⊗ s.pt ⟶ Q.obj where
  app Δ := TypeCat.ofHom fun p ↦
    (MonoidalClosed.uncurry (s.π.app (op (Δ.unop.len + 1)))).app Δ
      ((⟨p.1, mem_horizSk_len_succ' X Δ p.1⟩, p.2) :
        ((horizSk X (Δ.unop.len + 1) : SSet.{u}) ⊗ s.pt).obj Δ)
  naturality Δ₁ Δ₂ θ := by
    apply ConcreteCategory.hom_ext; intro p
    let M := max (Δ₁.unop.len + 1) (Δ₂.unop.len + 1)
    have hx1M : p.1 ∈ (horizSk X M).obj Δ₁ :=
      (horizSk X).monotone (le_max_left _ _) Δ₁ (mem_horizSk_len_succ' X Δ₁ p.1)
    have hx2M : (bisimplicialDiag X).map θ p.1 ∈ (horizSk X M).obj Δ₂ :=
      (horizSk X).monotone (le_max_right _ _) Δ₂
        (mem_horizSk_len_succ' X Δ₂ ((bisimplicialDiag X).map θ p.1))
    have h1 := horizSkHomDiag_uncurry_indep X Q s Δ₁ p.1 p.2
      (mem_horizSk_len_succ' X Δ₁ p.1) hx1M
    have h2 := horizSkHomDiag_uncurry_indep X Q s Δ₂
      ((bisimplicialDiag X).map θ p.1) (s.pt.map θ p.2)
      (mem_horizSk_len_succ' X Δ₂ ((bisimplicialDiag X).map θ p.1)) hx2M
    change (MonoidalClosed.uncurry (s.π.app (op (Δ₂.unop.len + 1)))).app Δ₂
        (⟨(bisimplicialDiag X).map θ p.1,
          mem_horizSk_len_succ' X Δ₂ ((bisimplicialDiag X).map θ p.1)⟩, s.pt.map θ p.2) =
      Q.obj.map θ ((MonoidalClosed.uncurry (s.π.app (op (Δ₁.unop.len + 1)))).app Δ₁
        (⟨p.1, mem_horizSk_len_succ' X Δ₁ p.1⟩, p.2))
    rw [h1, h2]
    exact NatTrans.naturality_apply (MonoidalClosed.uncurry (s.π.app (op M))) θ
      ((⟨p.1, hx1M⟩, p.2) : ((horizSk X M : SSet.{u}) ⊗ s.pt).obj Δ₁)

private def horizSkHomDiagConeIsLimit (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u}) :
    IsLimit (horizSkHomDiagCone X Q) where
  lift s := MonoidalClosed.curry (horizSkHomDiag_uDiag X Q s)
  fac s j := by
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry
        (MonoidalClosed.curry (horizSkHomDiag_uDiag X Q s) ≫
          (MonoidalClosed.pre (horizSk X j.unop).ι).app Q.obj) = _
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    exact horizSkHomDiag_uncurry_indep X Q s Δ p.1.1 p.2
      (mem_horizSk_len_succ' X Δ p.1.1) p.1.2
  uniq s m hm := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    let n := Δ.unop.len + 1
    have hmn := hm (op n)
    dsimp only [horizSkHomDiagCone] at hmn
    have huncurry : ((horizSk X n).ι ▷ s.pt) ≫ MonoidalClosed.uncurry m =
        MonoidalClosed.uncurry (s.π.app (op n)) := by
      rw [← MonoidalClosed.uncurry_pre_app]
      exact congrArg MonoidalClosed.uncurry hmn
    exact ConcreteCategory.congr_hom (NatTrans.congr_app huncurry Δ)
      ((⟨p.1, mem_horizSk_len_succ' X Δ p.1⟩, p.2) : ((horizSk X n : SSet.{u}) ⊗ s.pt).obj Δ)

private noncomputable def horizSkHomLimitIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    (⟨(ihom (bisimplicialDiagonal X)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      qcatTowerLimit (horizSkHomTower X Q) (horizSkHomTower_isofibration X Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let eDiagSSet : (ihom (bisimplicialDiag X)).obj Q.obj ≅
      (qcatTowerLimit (horizSkHomTower X Q) (horizSkHomTower_isofibration X Q)).obj :=
    IsLimit.conePointUniqueUpToIso (horizSkHomDiagConeIsLimit X Q)
      (limit.isLimit (horizSkHomTower X Q ⋙ ObjectProperty.ι SSet.Quasicategory))
  let eDiagQCat :
      (⟨(ihom (bisimplicialDiag X)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      qcatTowerLimit (horizSkHomTower X Q) (horizSkHomTower_isofibration X Q) :=
    { hom := ObjectProperty.homMk eDiagSSet.hom
      inv := ObjectProperty.homMk eDiagSSet.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eDiagSSet.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eDiagSSet.inv_hom_id }
  let eIso :
      (⟨(ihom (bisimplicialDiagonal X)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom (bisimplicialDiag X)).obj Q.obj, inferInstance⟩ :=
    { hom := internalHomPrecompQCat (bisimplicialDiagIso X).hom Q
      inv := internalHomPrecompQCat (bisimplicialDiagIso X).inv Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (bisimplicialDiagIso X).hom Q.obj ≫
          internalHomPrecomp (bisimplicialDiagIso X).inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, (bisimplicialDiagIso X).inv_hom_id]
        simp [internalHomPrecomp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (bisimplicialDiagIso X).inv Q.obj ≫
          internalHomPrecomp (bisimplicialDiagIso X).hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, (bisimplicialDiagIso X).hom_inv_id]
        simp [internalHomPrecomp] }
  exact eIso ≪≫ eDiagQCat

private lemma horizSkHomLimitIso_natural {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (Q : SSet.QCat.{u}) :
    internalHomPrecompQCat (bisimplicialDiagonalMap φ) Q ≫ (horizSkHomLimitIso X Q).hom =
      (horizSkHomLimitIso Y Q).hom ≫
        qcatTowerLimitMap (horizSkHomTowerMap φ Q)
          (horizSkHomTower_isofibration Y Q) (horizSkHomTower_isofibration X Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply limit.hom_ext
  intro j
  have hXπ : (IsLimit.conePointUniqueUpToIso (horizSkHomDiagConeIsLimit X Q)
        (limit.isLimit _)).hom ≫ limit.π _ j =
      (horizSkHomDiagCone X Q).π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp (horizSkHomDiagConeIsLimit X Q)
      (limit.isLimit _) j
  have hYπ : (IsLimit.conePointUniqueUpToIso (horizSkHomDiagConeIsLimit Y Q)
        (limit.isLimit _)).hom ≫ limit.π _ j =
      (horizSkHomDiagCone Y Q).π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp (horizSkHomDiagConeIsLimit Y Q)
      (limit.isLimit _) j
  have hlim : (qcatTowerLimitMap (horizSkHomTowerMap φ Q)
        (horizSkHomTower_isofibration Y Q) (horizSkHomTower_isofibration X Q)).hom ≫
      limit.π _ j =
      limit.π _ j ≫ internalHomPrecomp (horizSkMap φ j.unop) Q.obj :=
    limit.lift_π _ j
  change (internalHomPrecomp (bisimplicialDiagonalMap φ) Q.obj ≫
      (internalHomPrecomp (bisimplicialDiagIso X).hom Q.obj ≫
        (IsLimit.conePointUniqueUpToIso (horizSkHomDiagConeIsLimit X Q)
          (limit.isLimit _)).hom)) ≫ limit.π _ j =
    ((internalHomPrecomp (bisimplicialDiagIso Y).hom Q.obj ≫
        (IsLimit.conePointUniqueUpToIso (horizSkHomDiagConeIsLimit Y Q)
          (limit.isLimit _)).hom) ≫
      (qcatTowerLimitMap (horizSkHomTowerMap φ Q)
        (horizSkHomTower_isofibration Y Q) (horizSkHomTower_isofibration X Q)).hom) ≫
      limit.π _ j
  rw [Category.assoc, Category.assoc, hXπ, Category.assoc, hlim, ← Category.assoc _ (limit.π _ j),
    Category.assoc (internalHomPrecomp (bisimplicialDiagIso Y).hom Q.obj), hYπ]
  dsimp only [horizSkHomDiagCone]
  rw [internalHomPrecomp_comp, internalHomPrecomp_comp, internalHomPrecomp_comp,
    internalHomPrecomp_comp]
  rfl

/-- **Unmarked Bisimplicial Diagonal Theorem (Categorical Equivalences)**: if a morphism of
bisimplicial sets `φ : X ⟶ Y` induces bicategorical equivalences
`Fun(Y_n, Q) ⟶ Fun(X_n, Q)` for every `n : ℕ` and every quasicategory `Q : SSet.QCat.{u}`,
then its diagonal `bisimplicialDiagonalMap φ : diag(X) ⟶ diag(Y)` induces a bicategorical
equivalence `Fun(diag(Y), Q) ⟶ Fun(diag(X), Q)` for every quasicategory `Q`. -/
theorem bisimplicialDiagonalMap_internalHomPrecomp_isBicategoricalEquivalence
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y)
    (hlevel : ∀ (n : ℕ) (Q : SSet.QCat.{u}),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp (φ.app (op ⦋n⦌)) Q.obj) :
          (⟨(ihom (Y.obj (op ⦋n⦌))).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨(ihom (X.obj (op ⦋n⦌))).obj Q.obj, inferInstance⟩))
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (bisimplicialDiagonalMap φ) Q.obj) :
        (⟨(ihom (bisimplicialDiagonal Y)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom (bisimplicialDiagonal X)).obj Q.obj, inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hLimEq : IsBicategoricalEquivalence
      (qcatTowerLimitMap (horizSkHomTowerMap φ Q)
        (horizSkHomTower_isofibration Y Q) (horizSkHomTower_isofibration X Q)) :=
    qcatIsofibrationTowerEquivHypothesis _ _ _ _ _
      (fun n ↦ horizSkMap_internalHomPrecomp_isBicategoricalEquivalence φ hlevel n Q)
  have hfac : internalHomPrecompQCat (bisimplicialDiagonalMap φ) Q =
      (horizSkHomLimitIso Y Q).hom ≫
        qcatTowerLimitMap (horizSkHomTowerMap φ Q)
          (horizSkHomTower_isofibration Y Q) (horizSkHomTower_isofibration X Q) ≫
        (horizSkHomLimitIso X Q).inv := by
    rw [← Category.assoc, ← horizSkHomLimitIso_natural φ Q,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change IsBicategoricalEquivalence (internalHomPrecompQCat (bisimplicialDiagonalMap φ) Q)
  rw [hfac]
  exact (isBicategoricalEquivalence_of_strictIso (horizSkHomLimitIso Y Q)).comp
    (hLimEq.comp (isBicategoricalEquivalence_of_strictIso (horizSkHomLimitIso X Q).symm))

end UnmarkedBisimplicialDiagonal

/-! ## Section 4B: General Bisimplicial Left-Fibration Fiberwise Localization Bridge -/

section BisimplicialLeftFibrationFiberwiseBridge

/-- Canonical inclusion of a row fiber into the transposed bisimplicial level. -/
private def bisimplicialRowFiberIncl {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    (pX : X ⟶ constBisimplicial B) (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    bisimplicialRowFiber X pX p σ ⟶ (bisimplicialTranspose X).obj p where
  app _ := TypeCat.ofHom fun x ↦ x.1
  naturality {_ _} _ := rfl

/-- Restricted row evaluation `Δ[p] ⊗ rowFiber(X, p, σ) ⟶ diag(X)`. -/
private def bisimplicialRowFiberEval {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    (pX : X ⟶ constBisimplicial B) (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    SSet.stdSimplex.obj p.unop ⊗ bisimplicialRowFiber X pX p σ ⟶ bisimplicialDiagonal X :=
  (SSet.stdSimplex.obj p.unop ◁ bisimplicialRowFiberIncl pX p σ) ≫ bisimplicialRowEval X p

private lemma bisimplicialRowFiberEval_natural {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    {pX : X ⟶ constBisimplicial B} {pY : Y ⟶ constBisimplicial B}
    (Φ : X ⟶ Y) (hΦ : Φ ≫ pY = pX) (p : SimplexCategoryᵒᵖ) (σ : B.obj p) :
    (SSet.stdSimplex.obj p.unop ◁ bisimplicialRowFiberMap Φ hΦ p σ) ≫
        bisimplicialRowFiberEval pY p σ =
      bisimplicialRowFiberEval pX p σ ≫ bisimplicialDiagonalMap Φ := by
  dsimp only [bisimplicialRowFiberEval]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hincl : bisimplicialRowFiberMap Φ hΦ p σ ≫ bisimplicialRowFiberIncl pY p σ =
      bisimplicialRowFiberIncl pX p σ ≫ (bisimplicialTransposeMap Φ).app p := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩; rfl
  rw [hincl, MonoidalCategory.whiskerLeft_comp, Category.assoc, bisimplicialRowEval_natural,
    ← Category.assoc]

/-- For a square `H : Δ[1] ⊗ Δ[1] ⟶ Q` in a quasicategory `Q` whose top edge, left edge, and
right edge are equivalences, the bottom edge is also an equivalence. -/
private lemma square_bottom_edgeIsEquivalence {Q : SSet.{u}} [SSet.Quasicategory Q]
    (H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q)
    (hTop : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)))))
    (hLeft : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    (hRight : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) :
    EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)))) := by
  let σLow : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
  let σHigh : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)))
  let τLow : Q _⦋2⦌ := H.app (op ⦋2⦌) σLow
  let τHigh : Q _⦋2⦌ := H.app (op ⦋2⦌) σHigh
  have hd2Low : Q.δ (2 : Fin 3) τLow = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op σLow
    change Q.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) σLow) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  have hd0Low : Q.δ (0 : Fin 3) τLow = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op σLow
    change Q.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) σLow) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  have hd1Low : Q.δ (1 : Fin 3) τLow = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op σLow
    change Q.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) σLow) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  have hDiag : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
    rw [← hd1Low]
    exact edgeIsEquivalence_simplex_comp_local τLow
      (by rw [hd2Low]; exact hTop)
      (by rw [hd0Low]; exact hRight)
  have hd2High : Q.δ (2 : Fin 3) τHigh = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op σHigh
    change Q.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) σHigh) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  have hd1High : Q.δ (1 : Fin 3) τHigh = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op σHigh
    change Q.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) σHigh) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  have hd0High : Q.δ (0 : Fin 3) τHigh = H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op σHigh
    change Q.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) σHigh) = _
    rw [← hnat]
    congr 1; apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      (ext a; fin_cases a <;> rfl)
  rw [← hd0High]
  exact edgeIsEquivalence_simplex_cancel_left_local τHigh
    (by rw [hd2High]; exact hLeft)
    (by rw [hd1High]; exact hDiag)

private lemma edgeIsEquivalence_mk'_of_edge_eq
    {Q : SSet.{u}} [SSet.Quasicategory Q] {a : Q _⦋1⦌}
    {x y : Q _⦋0⦌} {e' : SSet.Edge x y}
    (he' : EdgeIsEquivalence e') (h : a = e'.edge) :
    EdgeIsEquivalence (SSet.Edge.mk' a) :=
  edgeIsEquivalence_of_edge_eq_local (e := SSet.Edge.mk' a) (e' := e') h he'

private def bisimplicialRowFiberEvalConst
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    (pX : X ⟶ constBisimplicial B) (p : SimplexCategoryᵒᵖ) (σ : B.obj p)
    (c : Fin (p.unop.len + 1)) :
    bisimplicialRowFiber X pX p σ ⟶ bisimplicialDiagonal X where
  app Δ := TypeCat.ofHom fun z ↦
    (X.obj Δ).map (SimplexCategory.const Δ.unop p.unop c).op z.1
  naturality Δ Δ' f := by
    ext z
    change (X.obj Δ').map (SimplexCategory.const Δ'.unop p.unop c).op ((X.map f).app p z.1) =
      (X.obj Δ').map f ((X.map f).app Δ
        ((X.obj Δ).map (SimplexCategory.const Δ.unop p.unop c).op z.1))
    have hnat := ConcreteCategory.congr_hom
      ((X.map f).naturality (SimplexCategory.const Δ.unop p.unop c).op) z.1
    simp only [types_comp_apply] at hnat
    rw [hnat, ← Functor.map_comp_apply]
    have hcomp : (SimplexCategory.const Δ'.unop p.unop c).op =
        (SimplexCategory.const Δ.unop p.unop c).op ≫ f := by
      apply Quiver.Hom.unop_inj
      ext a; rfl
    rw [hcomp]

/-- Reflection of `InvertsMarkedEdges` along `bisimplicialDiagonalMap Φ` when every row fiber map
over `1`-simplices of `B` is a bicategorical equivalence. -/
theorem invertsMarkedEdges_reflect_of_bisimplicial_fiberwise
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π]
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (pX : X ⟶ constBisimplicial B.obj)
    (Φ : X ⟶ leftFibrationCotensorBiSSet π)
    (hΦp : Φ ≫ leftFibrationCotensorProj π = pX)
    (hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      SSet.Quasicategory (bisimplicialRowFiber X pX p σ))
    (hRowFiber : ∀ (b : B.obj _⦋1⦌),
      have : SSet.Quasicategory (bisimplicialRowFiber X pX (op ⦋1⦌) b) := hXfib (op ⦋1⦌) b
      have : SSet.Quasicategory
          (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
            (leftFibrationCotensorProj π) (op ⦋1⦌) b) :=
        leftFibrationCotensorRowFiber_quasicategory π (op ⦋1⦌) b
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap Φ hΦp (op ⦋1⦌) b) :
          (⟨bisimplicialRowFiber X pX (op ⦋1⦌) b, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
              (leftFibrationCotensorProj π) (op ⦋1⦌) b, inferInstance⟩))
    (Q : SSet.QCat.{u})
    (g : bisimplicialDiagonal (leftFibrationCotensorBiSSet π) ⟶ Q.obj)
    (hg : InvertsMarkedEdges (bisimplicialDiagonalMarking X B.obj W pX)
      (bisimplicialDiagonalMap Φ ≫ g)) :
    InvertsMarkedEdges
      (bisimplicialDiagonalMarking (leftFibrationCotensorBiSSet π) B.obj W
        (leftFibrationCotensorProj π)) g := by
  have : SSet.Quasicategory Q.obj := Q.property
  let Y := leftFibrationCotensorBiSSet π
  let pY := leftFibrationCotensorProj π
  intro e he
  let b : B.obj _⦋1⦌ := (bisimplicialDiagonalProj Y B.obj pY).app (op ⦋1⦌) e
  have hb : W.marked b := he
  have : SSet.Quasicategory (bisimplicialRowFiber X pX (op ⦋1⦌) b) := hXfib (op ⦋1⦌) b
  have : SSet.Quasicategory (bisimplicialRowFiber Y pY (op ⦋1⦌) b) :=
    leftFibrationCotensorRowFiber_quasicategory π (op ⦋1⦌) b
  let Xb : SSet.QCat.{u} := ⟨bisimplicialRowFiber X pX (op ⦋1⦌) b, inferInstance⟩
  let Yb : SSet.QCat.{u} := ⟨bisimplicialRowFiber Y pY (op ⦋1⦌) b, inferInstance⟩
  let eF : Yb.obj _⦋1⦌ := ⟨e, rfl⟩
  let evalY : (Δ[1] : SSet.{u}) ⊗ Yb.obj ⟶ bisimplicialDiagonal Y :=
    bisimplicialRowFiberEval pY (op ⦋1⦌) b
  let evalX : (Δ[1] : SSet.{u}) ⊗ Xb.obj ⟶ bisimplicialDiagonal X :=
    bisimplicialRowFiberEval pX (op ⦋1⦌) b
  -- Build the square `S : Δ[1] ⊗ Δ[1] ⟶ Q.obj` from `eF` and take its lower-left 2-simplex `τ`.
  let S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm eF) ≫ evalY ≫ g
  let σLow : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
  let τ : Q.obj _⦋2⦌ := S.app (op ⦋2⦌) σLow
  -- Step 1: `d_1 τ = g(e)`.
  have hd1 : Q.obj.δ (1 : Fin 3) τ = g.app (op ⦋1⦌) e := by
    have hnat := NatTrans.naturality_apply S (SimplexCategory.δ (1 : Fin 3)).op σLow
    change Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op (S.app (op ⦋2⦌) σLow) = _
    rw [← hnat]
    have hσ1 : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 3)).op σLow =
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
        (ext a; fin_cases a <;> rfl)
    rw [hσ1]
    change g.app (op ⦋1⦌) ((Y.obj (op ⦋1⦌)).map (𝟙 ⦋1⦌).op ((Y.map (𝟙 (op ⦋1⦌))).app (op ⦋1⦌) e)) =
      g.app (op ⦋1⦌) e
    simp
  -- Step 2: `d_0 τ` lies in the image of `bisimplicialRowFiber Y pY (op ⦋0⦌) b₁`, hence is an equivalence.
  have hd0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) τ)) := by
    let b₁ : B.obj _⦋0⦌ := B.obj.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op b
    let e1 : (Y.obj (op ⦋1⦌)) _⦋0⦌ := (Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e
    have he1 : (pY.app (op ⦋1⦌)).app (op ⦋0⦌) e1 = b₁ := by
      have hnat := NatTrans.naturality_apply (pY.app (op ⦋1⦌))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e
      exact hnat
    let e1F : (bisimplicialRowFiber Y pY (op ⦋0⦌) b₁) _⦋1⦌ := ⟨e1, he1⟩
    have he1Eq : EdgeIsEquivalence (SSet.Edge.mk' e1F) :=
      leftFibrationCotensorRowFiber_edgeIsEquivalence π (op ⦋0⦌) b₁ (SSet.Edge.mk' e1F)
    let eval0 : bisimplicialRowFiber Y pY (op ⦋0⦌) b₁ ⟶ bisimplicialDiagonal Y :=
      bisimplicialRowFiberEvalConst pY (op ⦋0⦌) b₁ 0
    have hd0_eq : Q.obj.δ (0 : Fin 3) τ = (eval0 ≫ g).app (op ⦋1⦌) e1F := by
      have hnat := NatTrans.naturality_apply S (SimplexCategory.δ (0 : Fin 3)).op σLow
      change Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op (S.app (op ⦋2⦌) σLow) = _
      rw [← hnat]
      have hσ0 : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.δ (0 : Fin 3)).op σLow =
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1),
           SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
          (ext a; fin_cases a <;> rfl)
      rw [hσ0]
      change g.app (op ⦋1⦌)
          ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op
            ((Y.map (𝟙 (op ⦋1⦌))).app (op ⦋1⦌) e)) =
        g.app (op ⦋1⦌)
          ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e))
      congr 1
      rw [Y.map_id]
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 2
    exact edgeIsEquivalence_mk'_of_edge_eq (he1Eq.map (eval0 ≫ g)) hd0_eq
  -- Step 3: `d_2 τ` is equivalent via `Φ_b` to a `W`-marked edge from `X`, hence is an equivalence.
  have hd2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) τ)) := by
    let y₀ : Yb.obj _⦋0⦌ := Yb.obj.δ (1 : Fin 2) eF
    obtain ⟨eΦ, heΦ⟩ := hRowFiber b
    let x₀ : Xb.obj _⦋0⦌ := eΦ.inv.hom.app (op ⦋0⦌) y₀
    let ε := internalHomEdgeOfTwoIso eΦ.counit
    have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence eΦ.counit
    let α := internalHomEdgeApp ε y₀
    have hα : EdgeIsEquivalence α := internalHomEdgeApp_isEquivalence ε hε y₀
    let H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm α.edge) ≫ evalY ≫ g
    have hα_src : Yb.obj.δ (1 : Fin 2) α.edge =
        (bisimplicialRowFiberMap Φ hΦp (op ⦋1⦌) b).app (op ⦋0⦌) x₀ := by
      have hs := α.src_eq
      change Yb.obj.δ (1 : Fin 2) α.edge = (eΦ.inv ≫ eΦ.hom).hom.app (op ⦋0⦌) y₀ at hs
      rw [hs, heΦ]
      rfl
    have hα_tgt : Yb.obj.δ (0 : Fin 2) α.edge = y₀ := α.tgt_eq
    -- Top edge of `H` comes from `(𝟙 ⦋1⦌, s_0(x₀))` in `X` over `b ∈ W`.
    have hTop : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)))) := by
      let eX : (bisimplicialDiagonal X) _⦋1⦌ :=
        evalX.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (SSet.Edge.id x₀).edge)
      have heX_marked : (bisimplicialDiagonalMarking X B.obj W pX).marked eX := by
        change W.marked ((pX.app (op ⦋1⦌)).app (op ⦋1⦌)
          ((X.obj (op ⦋1⦌)).map (𝟙 ⦋1⦌).op ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋1⦌) x₀.1)))
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pX.naturality (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋1⦌)) x₀.1
        simp only [NatTrans.comp_app, types_comp_apply, constBisimplicial] at hnat
        rw [op_id, (X.obj (op ⦋1⦌)).map_id]
        have hEq : (pX.app (op ⦋1⦌)).app (op ⦋1⦌)
            ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋1⦌) x₀.1) = b :=
          hnat.trans x₀.2
        change W.marked ((pX.app (op ⦋1⦌)).app (op ⦋1⦌)
          ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋1⦌) x₀.1))
        rw [hEq]
        exact hb
      have hTop_eq : H.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
          (bisimplicialDiagonalMap Φ ≫ g).app (op ⦋1⦌) eX := by
        have hconst : (SSet.yonedaEquiv.symm α.edge).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
            (bisimplicialRowFiberMap Φ hΦp (op ⦋1⦌) b).app (op ⦋1⦌) (SSet.Edge.id x₀).edge := by
          have hfac : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
              SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
            ext a; fin_cases a <;> rfl
          change Yb.obj.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op α.edge = _
          rw [hfac, op_comp, Functor.map_comp_apply]
          change Yb.obj.map (SimplexCategory.σ (0 : Fin 1)).op (Yb.obj.δ (1 : Fin 2) α.edge) = _
          rw [hα_src]
          exact (NatTrans.naturality_apply (bisimplicialRowFiberMap Φ hΦp (op ⦋1⦌) b)
            (SimplexCategory.σ (0 : Fin 1)).op x₀).symm
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (bisimplicialRowFiberEval_natural Φ hΦp (op ⦋1⦌) b) (op ⦋1⦌))
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (SSet.Edge.id x₀).edge) :
            ((Δ[1] : SSet.{u}) ⊗ bisimplicialRowFiber X pX (op ⦋1⦌) b) _⦋1⦌)
        simp only [NatTrans.comp_app, types_comp_apply] at hnat
        change g.app (op ⦋1⦌) (evalY.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           (SSet.yonedaEquiv.symm α.edge).app (op ⦋1⦌)
             (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)))) =
          g.app (op ⦋1⦌) ((bisimplicialDiagonalMap Φ).app (op ⦋1⦌) eX)
        rw [hconst]
        exact congrArg (g.app (op ⦋1⦌)) hnat
      exact edgeIsEquivalence_mk'_of_edge_eq (hg eX heX_marked) hTop_eq
    -- Left vertical edge of `H` is the image of `α` along `y ↦ evalY (const 0, y) ≫ g`.
    have hLeft : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
         SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
      let v0 : Yb.obj ⟶ Q.obj :=
        bisimplicialRowFiberEvalConst pY (op ⦋1⦌) b 0 ≫ g
      have hL : H.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
           SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = v0.app (op ⦋1⦌) α.edge := by
        change g.app (op ⦋1⦌) ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op
          ((Y.map (𝟙 (op ⦋1⦌))).app (op ⦋1⦌) α.edge.1)) =
          g.app (op ⦋1⦌) ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op α.edge.1)
        rw [Y.map_id]; rfl
      exact edgeIsEquivalence_mk'_of_edge_eq (hα.map v0) hL
    -- Right vertical edge of `H` is the image of `α` along `y ↦ evalY (const 1, y) ≫ g`.
    have hRight : EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1),
         SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
      let v1 : Yb.obj ⟶ Q.obj :=
        bisimplicialRowFiberEvalConst pY (op ⦋1⦌) b 1 ≫ g
      have hR : H.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1),
           SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = v1.app (op ⦋1⦌) α.edge := by
        change g.app (op ⦋1⦌) ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op
          ((Y.map (𝟙 (op ⦋1⦌))).app (op ⦋1⦌) α.edge.1)) =
          g.app (op ⦋1⦌) ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op α.edge.1)
        rw [Y.map_id]; rfl
      exact edgeIsEquivalence_mk'_of_edge_eq (hα.map v1) hR
    -- Bottom edge of `H` is `d_2 τ`.
    have hBot := square_bottom_edgeIsEquivalence H hTop hLeft hRight
    have hd2_eq : Q.obj.δ (2 : Fin 3) τ = H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
      have hnat := NatTrans.naturality_apply S (SimplexCategory.δ (2 : Fin 3)).op σLow
      change Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op (S.app (op ⦋2⦌) σLow) = _
      rw [← hnat]
      have hσ2 : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.δ (2 : Fin 3)).op σLow =
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
        apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
          (ext a; fin_cases a <;> rfl)
      rw [hσ2]
      have hsub :
          (SSet.yonedaEquiv.symm eF).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
          (SSet.yonedaEquiv.symm α.edge).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
        change Yb.obj.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op eF =
          Yb.obj.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op α.edge
        have h0 : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          ext a; fin_cases a <;> rfl
        have h1 : SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext a; fin_cases a <;> rfl
        rw [h0, h1, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        change Yb.obj.map (SimplexCategory.σ (0 : Fin 1)).op y₀ =
          Yb.obj.map (SimplexCategory.σ (0 : Fin 1)).op (Yb.obj.δ (0 : Fin 2) α.edge)
        rw [hα_tgt]
      exact congrArg (fun z ↦ g.app (op ⦋1⦌) (evalY.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z))) hsub
    rw [hd2_eq]
    exact hBot
  -- Combine `d_2 τ` and `d_0 τ` to conclude `d_1 τ = g(e)` is an equivalence.
  exact edgeIsEquivalence_of_edge_eq_local
    (e := (SSet.Edge.mk' e).map g) (e' := SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) τ))
    hd1.symm (edgeIsEquivalence_simplex_comp_local τ hd2 hd0)

/-- **Bisimplicial Left-Fibration Fiberwise Localization Bridge (for `diag Φ`)**:
if `Φ : X ⟶ leftFibrationCotensorBiSSet π` over `B` induces bicategorical equivalences on all
row fibers `bisimplicialRowFiber X pX p σ ⟶ bisimplicialRowFiber (leftFibrationCotensorBiSSet π) _ p σ`,
then `bisimplicialDiagonalMap Φ` induces a `W`-localization equivalence for every `Q : SSet.QCat.{u}`. -/
theorem isWLocalizationEquivalence_diagPhi_of_leftFibration_bisimplicial_fiberwise
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π]
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (pX : X ⟶ constBisimplicial B.obj)
    (Φ : X ⟶ leftFibrationCotensorBiSSet π)
    (hΦp : Φ ≫ leftFibrationCotensorProj π = pX)
    (hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      SSet.Quasicategory (bisimplicialRowFiber X pX p σ))
    (hRowFiber : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      have : SSet.Quasicategory (bisimplicialRowFiber X pX p σ) := hXfib p σ
      have : SSet.Quasicategory
          (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
            (leftFibrationCotensorProj π) p σ) :=
        leftFibrationCotensorRowFiber_quasicategory π p σ
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap Φ hΦp p σ) :
          (⟨bisimplicialRowFiber X pX p σ, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
              (leftFibrationCotensorProj π) p σ, inferInstance⟩))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X B.obj W pX)
        (WY := bisimplicialDiagonalMarking (leftFibrationCotensorBiSSet π) B.obj W
          (leftFibrationCotensorProj π))
        (bisimplicialDiagonalMap Φ)
        (fun e he ↦ by
          change W.marked
            ((bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
                (leftFibrationCotensorProj π)).app (op ⦋1⦌) e)
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj π) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q) := by
  let Y := leftFibrationCotensorBiSSet π
  let pY := leftFibrationCotensorProj π
  have hlevelT : ∀ (n : ℕ) (Q' : SSet.QCat.{u}),
      have : SSet.Quasicategory Q'.obj := Q'.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp ((bisimplicialTransposeMap Φ).app (op ⦋n⦌)) Q'.obj) :
          (⟨(ihom ((bisimplicialTranspose Y).obj (op ⦋n⦌))).obj Q'.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨(ihom ((bisimplicialTranspose X).obj (op ⦋n⦌))).obj Q'.obj, inferInstance⟩) := by
    intro n Q'
    have : SSet.Quasicategory Q'.obj := Q'.property
    have : ∀ σ : B.obj _⦋n⦌, SSet.Quasicategory (bisimplicialRowFiber X pX (op ⦋n⦌) σ) :=
      fun σ ↦ hXfib (op ⦋n⦌) σ
    have : ∀ σ : B.obj _⦋n⦌, SSet.Quasicategory (bisimplicialRowFiber Y pY (op ⦋n⦌) σ) :=
      fun σ ↦ leftFibrationCotensorRowFiber_quasicategory π (op ⦋n⦌) σ
    have hXsig : SSet.Quasicategory (sigmaSSet (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiber X pX (op ⦋n⦌) σ)) :=
      sigmaSSet_quasicategory (fun σ ↦ bisimplicialRowFiber X pX (op ⦋n⦌) σ)
    have hYsig : SSet.Quasicategory (sigmaSSet (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiber Y pY (op ⦋n⦌) σ)) :=
      sigmaSSet_quasicategory (fun σ ↦ bisimplicialRowFiber Y pY (op ⦋n⦌) σ)
    have hSigEq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (sigmaSSetMap (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ)) :
          (⟨sigmaSSet (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiber X pX (op ⦋n⦌) σ), hXsig⟩ : SSet.QCat.{u}) ⟶
            ⟨sigmaSSet (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiber Y pY (op ⦋n⦌) σ), hYsig⟩) :=
      sigmaSSet_isBicategoricalEquivalence
        (fun σ ↦ bisimplicialRowFiber X pX (op ⦋n⦌) σ)
        (fun σ ↦ bisimplicialRowFiber Y pY (op ⦋n⦌) σ)
        (fun σ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ)
        (fun σ ↦ hRowFiber (op ⦋n⦌) σ)
    have hSigPre : IsBicategoricalEquivalence
        (internalHomPrecompQCat (sigmaSSetMap (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ)) Q') :=
      internalHomPrecomp_isBicategoricalEquivalence hSigEq Q'
    exact internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
      (bisimplicialTransposeRowSigmaIso X pX (op ⦋n⦌)).symm
      (bisimplicialTransposeRowSigmaIso Y pY (op ⦋n⦌)).symm
      (sigmaSSetMap (fun σ : B.obj _⦋n⦌ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ))
      ((bisimplicialTransposeMap Φ).app (op ⦋n⦌))
      (by
        rw [Iso.symm_hom, Iso.symm_hom]
        have hnat := bisimplicialTransposeRowSigmaIso_natural Φ hΦp (op ⦋n⦌)
        calc
          sigmaSSetMap (fun σ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ) ≫
              (bisimplicialTransposeRowSigmaIso Y pY (op ⦋n⦌)).inv
            = (bisimplicialTransposeRowSigmaIso X pX (op ⦋n⦌)).inv ≫
                ((bisimplicialTransposeRowSigmaIso X pX (op ⦋n⦌)).hom ≫
                  sigmaSSetMap (fun σ ↦ bisimplicialRowFiberMap Φ hΦp (op ⦋n⦌) σ)) ≫
                (bisimplicialTransposeRowSigmaIso Y pY (op ⦋n⦌)).inv := by
              simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = (bisimplicialTransposeRowSigmaIso X pX (op ⦋n⦌)).inv ≫
                (bisimplicialTransposeMap Φ).app (op ⦋n⦌) := by
              rw [← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      Q' hSigPre
  have hDiagT := bisimplicialDiagonalMap_internalHomPrecomp_isBicategoricalEquivalence
    (bisimplicialTransposeMap Φ) hlevelT Q
  have hAmb :
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (internalHomPrecompQCat (bisimplicialDiagonalMap Φ) Q) :=
    internalHomPrecomp_isBicategoricalEquivalence_of_iso_conj
      (bisimplicialTransposeDiagIso X)
      (bisimplicialTransposeDiagIso Y)
      (bisimplicialDiagonalMap (bisimplicialTransposeMap Φ))
      (bisimplicialDiagonalMap Φ)
      (bisimplicialTransposeDiagIso_natural Φ)
      Q hDiagT
  exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_internalHomPrecomp
    (bisimplicialDiagonalMap Φ) _ Q hAmb
    (invertsMarkedEdges_reflect_of_bisimplicial_fiberwise W π pX Φ hΦp hXfib
      (fun b ↦ hRowFiber (op ⦋1⦌) b) Q)

/-- **Bisimplicial Left-Fibration Fiberwise Localization Bridge (composite to `E`)**:
under the fiberwise equivalence hypotheses of
`isWLocalizationEquivalence_diagPhi_of_leftFibration_bisimplicial_fiberwise`, the composite
`bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π : diag(X) ⟶ E` induces a
`W`-localization equivalence for every quasicategory `Q : SSet.QCat.{u}`. -/
theorem isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π]
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (pX : X ⟶ constBisimplicial B.obj)
    (Φ : X ⟶ leftFibrationCotensorBiSSet π)
    (hΦp : Φ ≫ leftFibrationCotensorProj π = pX)
    (hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      SSet.Quasicategory (bisimplicialRowFiber X pX p σ))
    (hRowFiber : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      have : SSet.Quasicategory (bisimplicialRowFiber X pX p σ) := hXfib p σ
      have : SSet.Quasicategory
          (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
            (leftFibrationCotensorProj π) p σ) :=
        leftFibrationCotensorRowFiber_quasicategory π p σ
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap Φ hΦp p σ) :
          (⟨bisimplicialRowFiber X pX p σ, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
              (leftFibrationCotensorProj π) p σ, inferInstance⟩))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X B.obj W pX)
        (WY := pullbackEdgeMarking W π)
        (bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π)
        (fun e he ↦ by
          change W.marked (((bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π) ≫ π).app (op ⦋1⦌) e)
          rw [Category.assoc, leftFibrationCotensorDiagEval_comp_proj]
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj π) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q) := by
  have hPhi := isWLocalizationEquivalence_diagPhi_of_leftFibration_bisimplicial_fiberwise
    W π pX Φ hΦp hXfib hRowFiber Q
  have hEv := leftFibrationCotensorDiagEval_isWLocalizationEquivalence W π Q
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X B.obj W pX)
        (WY := pullbackEdgeMarking W π)
        (bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π)
        (fun e he ↦ by
          change W.marked (((bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π) ≫ π).app (op ⦋1⦌) e)
          rw [Category.assoc, leftFibrationCotensorDiagEval_comp_proj]
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj π) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking (leftFibrationCotensorBiSSet π) B.obj W
          (leftFibrationCotensorProj π))
        (WY := pullbackEdgeMarking W π)
        (leftFibrationCotensorDiagEval π)
        (fun e he ↦ by
          change W.marked ((leftFibrationCotensorDiagEval π ≫ π).app (op ⦋1⦌) e)
          rw [leftFibrationCotensorDiagEval_comp_proj]; exact he) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X B.obj W pX)
        (WY := bisimplicialDiagonalMarking (leftFibrationCotensorBiSSet π) B.obj W
          (leftFibrationCotensorProj π))
        (bisimplicialDiagonalMap Φ)
        (fun e he ↦ by
          change W.marked
            ((bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalProj (leftFibrationCotensorBiSSet π) B.obj
                (leftFibrationCotensorProj π)).app (op ⦋1⦌) e)
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj π) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q := by
    exact (relativeInternalHomPrecompQCatOfMarking_comp _ _ _ _ Q).symm
  rw [hcomp]
  exact hEv.comp hPhi

/-- **Bisimplicial Left-Fibration Fiberwise Localization Bridge (for any factored diagonal map `ψ`)**:
if `ψ : bisimplicialDiagonal X ⟶ E` equals `bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π`
where `Φ : X ⟶ leftFibrationCotensorBiSSet π` induces bicategorical equivalences on all row fibers
over `B`, then `ψ` induces a `W`-localization equivalence for every quasicategory `Q : SSet.QCat.{u}`. -/
theorem isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise_evalZero
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (π : E ⟶ B.obj) [LeftFibration π]
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (pX : X ⟶ constBisimplicial B.obj)
    (Φ : X ⟶ leftFibrationCotensorBiSSet π)
    (hΦp : Φ ≫ leftFibrationCotensorProj π = pX)
    (ψ : bisimplicialDiagonal X ⟶ E)
    (hψ : ψ = bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π)
    (hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      SSet.Quasicategory (bisimplicialRowFiber X pX p σ))
    (hRowFiber : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      have : SSet.Quasicategory (bisimplicialRowFiber X pX p σ) := hXfib p σ
      have : SSet.Quasicategory
          (bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
            (leftFibrationCotensorProj π) p σ) :=
        leftFibrationCotensorRowFiber_quasicategory π p σ
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap Φ hΦp p σ) :
          (⟨bisimplicialRowFiber X pX p σ, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨bisimplicialRowFiber (leftFibrationCotensorBiSSet π)
              (leftFibrationCotensorProj π) p σ, inferInstance⟩))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X B.obj W pX)
        (WY := pullbackEdgeMarking W π)
        ψ
        (fun e he ↦ by
          subst hψ
          change W.marked (((bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval π) ≫ π).app (op ⦋1⦌) e)
          rw [Category.assoc, leftFibrationCotensorDiagEval_comp_proj]
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj π) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q) := by
  subst hψ
  exact isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise
    W π pX Φ hΦp hXfib hRowFiber Q

end BisimplicialLeftFibrationFiberwiseBridge

end Infinity
end LeanLCAExactChallenge
