/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.NerveRetractInternalHom
import LeanLCAExactChallenge.Infinity.SimplicialHomotopyEquivalence

/-! # Simplicial homotopies from categorical natural transformations

The nerve of an ordinary natural transformation gives an edge in the internal Hom.  This file
uncurries such edges back to ordinary simplicial homotopies and supplies elementary whiskering
operations for those homotopies.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped MonoidalCategory MonoidalClosed

/-- An edge in an internal Hom with prescribed map vertices uncurries to a simplicial homotopy. -/
noncomputable def homotopyOfInternalHomEdge
    {X Y : SSet.{u}} {f g : X ⟶ Y}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g))) :
    SSet.Homotopy f g where
  h := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  h₀ := by
    change SSet.ι₀ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) = f
    change internalHomVertexMap X Y (((ihom X).obj Y).δ 1 e.edge) = f
    rw [e.src_eq]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f
  h₁ := by
    change SSet.ι₁ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) = g
    change internalHomVertexMap X Y (((ihom X).obj Y).δ 0 e.edge) = g
    rw [e.tgt_eq]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' g
  rel := by
    ext U x
    exact x.1.2.elim

/-- An ordinary natural transformation yields a simplicial homotopy between the induced nerve
maps. -/
noncomputable def nerveNatTransHomotopy
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.Homotopy (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) :=
  homotopyOfInternalHomEdge (nerveNatTransInternalHomEdge α)

/-- Postcompose a simplicial homotopy. -/
noncomputable def simplicialHomotopyPostcomp
    {X Y Z : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (k : Y ⟶ Z) :
    SSet.Homotopy (f ≫ k) (g ≫ k) where
  h := H.h ≫ k
  h₀ := by
    change SSet.ι₀ ≫ (H.h ≫ k) = f ≫ k
    rw [← Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ (H.h ≫ k) = g ≫ k
    rw [← Category.assoc, H.h₁]
  rel := by
    ext U x
    exact x.1.2.elim

/-- Precompose a simplicial homotopy. -/
noncomputable def simplicialHomotopyPrecomp
    {W X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (k : W ⟶ X) :
    SSet.Homotopy (k ≫ f) (k ≫ g) where
  h := k ▷ (Δ[1] : SSet.{u}) ≫ H.h
  h₀ := by
    change SSet.ι₀ ≫ (k ▷ (Δ[1] : SSet.{u}) ≫ H.h) = k ≫ f
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ (k ▷ (Δ[1] : SSet.{u}) ≫ H.h) = k ≫ g
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁]
  rel := by
    ext U x
    exact x.1.2.elim

end LeanLCAExactChallenge.Infinity
