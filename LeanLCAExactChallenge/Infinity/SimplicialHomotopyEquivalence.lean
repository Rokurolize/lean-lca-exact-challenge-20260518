/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointMappingSpaceEdges
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! # Simplicial homotopy equivalences of Kan complexes

An explicit simplicial homotopy inverse between Kan complexes determines an adjoint equivalence
in mathlib's strict bicategory of quasicategories.  This file supplies the bridge from the
ordinary simplicial-homotopy data to the internal-Hom edges used by that bicategory.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-- The zero endpoint of a simplicial homotopy represents its source map in the internal Hom. -/
lemma homotopyInternalHomVertexZero
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    internalHomVertexMap X Y
      ((MonoidalClosed.curry H.h).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = f := by
  rw [internalHomVertexMap, unitHomEquiv_symm_natural]
  simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  calc
    _ = SSet.ι₀ ≫ H.h := by rfl
    _ = f := H.h₀

/-- The one endpoint of a simplicial homotopy represents its target map in the internal Hom. -/
lemma homotopyInternalHomVertexOne
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    internalHomVertexMap X Y
      ((MonoidalClosed.curry H.h).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = g := by
  rw [internalHomVertexMap, unitHomEquiv_symm_natural]
  simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  calc
    _ = SSet.ι₁ ≫ H.h := by rfl
    _ = g := H.h₁

/-- Exact zero-endpoint identification in the vertex presentation of the internal Hom. -/
lemma homotopyInternalHomVertexZero_eq
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (MonoidalClosed.curry H.h).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f) := by
  apply internalHomVertexMap_injective
  rw [homotopyInternalHomVertexZero H]
  unfold internalHomVertexMap
  rw [Equiv.symm_apply_apply]
  exact MonoidalClosed.uncurry'_curry' f

/-- Exact one-endpoint identification in the vertex presentation of the internal Hom. -/
lemma homotopyInternalHomVertexOne_eq
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (MonoidalClosed.curry H.h).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g) := by
  apply internalHomVertexMap_injective
  rw [homotopyInternalHomVertexOne H]
  unfold internalHomVertexMap
  rw [Equiv.symm_apply_apply]
  exact MonoidalClosed.uncurry'_curry' g

/-- The internal-Hom edge represented by a simplicial homotopy. -/
noncomputable def homotopyInternalHomEdge
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Edge
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g)) := by
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom X).obj Y := MonoidalClosed.curry H.h
  let s := SSet.yonedaEquiv a
  refine SSet.Edge.mk s ?_ ?_
  · calc
      ((ihom X).obj Y).δ 1 s =
          a.app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) := by
            exact (SSet.δ_naturality_apply a 1
              (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm
      _ = a.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        rw [SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
      _ = _ := homotopyInternalHomVertexZero_eq H
  · calc
      ((ihom X).obj Y).δ 0 s =
          a.app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) := by
            exact (SSet.δ_naturality_apply a 0
              (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm
      _ = a.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        rw [SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      _ = _ := homotopyInternalHomVertexOne_eq H

/-- The internal-Hom edge represented by a simplicial homotopy is an equivalence whenever the
target is Kan. -/
theorem homotopyInternalHomEdge_isEquivalence
    {X Y : SSet.{u}} [SSet.KanComplex Y] {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) :
    EdgeIsEquivalence (homotopyInternalHomEdge H) :=
  edgeIsEquivalence_of_kan ((ihom X).obj Y) (homotopyInternalHomEdge H)

/-- A simplicial homotopy into a Kan quasicategory gives an invertible QCat `2`-cell. -/
noncomputable def twoIsoOfSimplicialHomotopy
    {X Y : SSet.QCat.{u}} [SSet.KanComplex Y.obj] {f g : X ⟶ Y}
    (H : SSet.Homotopy f.hom g.hom) :
    @Iso (X ⟶ Y) (SSet.QCat.bicategory.homCategory X Y) f g :=
  twoIsoOfInternalHomEquivalenceEdge
    (homotopyInternalHomEdge H)
    (homotopyInternalHomEdge_isEquivalence H)

/-- Explicit simplicial homotopy-inverse data for a map of simplicial sets. -/
structure SimplicialHomotopyEquivalenceData
    {X Y : SSet.{u}} (f : X ⟶ Y) where
  inverse : Y ⟶ X
  unit : SSet.Homotopy (𝟙 X) (f ≫ inverse)
  counit : SSet.Homotopy (inverse ≫ f) (𝟙 Y)

/-- Explicit simplicial homotopy-inverse data between Kan complexes gives an adjoint
equivalence in the strict bicategory of quasicategories. -/
noncomputable def bicategoricalEquivalenceOfSimplicialHomotopyEquivalence
    {X Y : SSet.QCat.{u}} [SSet.KanComplex X.obj] [SSet.KanComplex Y.obj]
    (f : X ⟶ Y) (d : SimplicialHomotopyEquivalenceData f.hom) :
    Bicategory.Equivalence X Y := by
  let g : Y ⟶ X := ObjectProperty.homMk d.inverse
  let unit : 𝟙 X ≅ f ≫ g := twoIsoOfSimplicialHomotopy d.unit
  let counit : g ≫ f ≅ 𝟙 Y := twoIsoOfSimplicialHomotopy d.counit
  exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit

/-- A map of Kan complexes with an explicit simplicial homotopy inverse is a bicategorical
equivalence. -/
theorem simplicialHomotopyEquivalence_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} [SSet.KanComplex X.obj] [SSet.KanComplex Y.obj]
    (f : X ⟶ Y) (d : SimplicialHomotopyEquivalenceData f.hom) :
    IsBicategoricalEquivalence f :=
  ⟨bicategoricalEquivalenceOfSimplicialHomotopyEquivalence f d, rfl⟩

end LeanLCAExactChallenge.Infinity
