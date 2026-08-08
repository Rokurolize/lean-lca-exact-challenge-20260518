/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-! # Generalized singular complexes

For a cosimplicial simplicial set `A` and a simplicial set `K`, the generalized singular
complex has `n`-simplices the simplicial maps `A.obj ⦋n⦌ ⟶ K`.  The standard cosimplicial
simplex recovers `K` by Yoneda.
-/

set_option autoImplicit false

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory Opposite Simplicial

/-- The generalized singular complex governed by a cosimplicial simplicial set. -/
def generalizedSingular (A : CosimplicialObject SSet.{u}) (K : SSet.{u}) : SSet.{u} where
  obj U := A.obj U.unop ⟶ K
  map {U V} f := ↾fun g ↦ A.map f.unop ≫ g
  map_id U := by
    ext g
    simp
  map_comp {U V W} f g := by
    ext h
    simp [Category.assoc]

/-- A map of governing cosimplicial objects acts by precomposition. -/
def generalizedSingularPrecomp
    {A B : CosimplicialObject SSet.{u}} (α : A ⟶ B) (K : SSet.{u}) :
    generalizedSingular B K ⟶ generalizedSingular A K where
  app U := ↾fun g ↦ α.app U.unop ≫ g
  naturality {U V} f := by
    ext g
    dsimp [generalizedSingular]
    rw [← Category.assoc, ← Category.assoc, α.naturality]

/-- A map of targets acts by postcomposition. -/
def generalizedSingularPostcomp
    (A : CosimplicialObject SSet.{u}) {K L : SSet.{u}} (f : K ⟶ L) :
    generalizedSingular A K ⟶ generalizedSingular A L where
  app _ := ↾fun g ↦ g ≫ f
  naturality {U V} g := by
    ext g
    simp [generalizedSingular, Category.assoc]

@[simp]
theorem generalizedSingularPrecomp_id
    (A : CosimplicialObject SSet.{u}) (K : SSet.{u}) :
    generalizedSingularPrecomp (𝟙 A) K = 𝟙 (generalizedSingular A K) := by
  ext U g
  simp [generalizedSingularPrecomp]

@[reassoc]
theorem generalizedSingularPrecomp_comp
    {A B D : CosimplicialObject SSet.{u}}
    (α : A ⟶ B) (β : B ⟶ D) (K : SSet.{u}) :
    generalizedSingularPrecomp β K ≫ generalizedSingularPrecomp α K =
      generalizedSingularPrecomp (α ≫ β) K := by
  ext U g
  simp [generalizedSingularPrecomp, Category.assoc]

@[simp]
theorem generalizedSingularPostcomp_id
    (A : CosimplicialObject SSet.{u}) (K : SSet.{u}) :
    generalizedSingularPostcomp A (𝟙 K) = 𝟙 (generalizedSingular A K) := by
  ext U g
  simp [generalizedSingularPostcomp]

@[reassoc]
theorem generalizedSingularPostcomp_comp
    (A : CosimplicialObject SSet.{u}) {K L M : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) :
    generalizedSingularPostcomp A f ≫ generalizedSingularPostcomp A g =
      generalizedSingularPostcomp A (f ≫ g) := by
  ext U h
  simp [generalizedSingularPostcomp, Category.assoc]

/-- Generalized singular precomposition commutes with postcomposition in the target. -/
theorem generalizedSingularPrecomp_natural_target
    {A B : CosimplicialObject SSet.{u}} (α : A ⟶ B)
    {K L : SSet.{u}} (f : K ⟶ L) :
    generalizedSingularPrecomp α K ≫ generalizedSingularPostcomp A f =
      generalizedSingularPostcomp B f ≫ generalizedSingularPrecomp α L := by
  ext U g
  simp [generalizedSingularPrecomp, generalizedSingularPostcomp, Category.assoc]

/-- The standard cosimplicial simplex gives the ordinary singular presentation of a
simplicial set. -/
def generalizedSingularStdSimplexIso (K : SSet.{u}) :
    generalizedSingular SSet.stdSimplex K ≅ K where
  hom :=
    { app := fun _ ↦ ↾fun g ↦ SSet.yonedaEquiv g
      naturality := by
        intro U V f
        ext g
        change SSet.yonedaEquiv (SSet.stdSimplex.map f.unop ≫ g) =
          K.map f (SSet.yonedaEquiv g)
        exact (SSet.yonedaEquiv_naturality f.unop g).symm }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ SSet.yonedaEquiv.symm x
      naturality := by
        intro U V f
        ext x
        change SSet.yonedaEquiv.symm (K.map f x) =
          SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x
        exact (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm }
  hom_inv_id := by
    ext U x
    exact SSet.yonedaEquiv.symm_apply_apply x
  inv_hom_id := by
    ext U g
    exact SSet.yonedaEquiv.apply_symm_apply g

/-- The generalized singular comparison induced by a cosimplicial map to the standard
simplex. -/
def standardToGeneralizedSingular
    {A : CosimplicialObject SSet.{u}} (α : A ⟶ SSet.stdSimplex)
    (K : SSet.{u}) : K ⟶ generalizedSingular A K :=
  (generalizedSingularStdSimplexIso K).inv ≫
    generalizedSingularPrecomp α K

@[simp]
theorem standardToGeneralizedSingular_app
    {A : CosimplicialObject SSet.{u}} (α : A ⟶ SSet.stdSimplex)
    (K : SSet.{u}) (U : SimplexCategoryᵒᵖ) (x : K.obj U) :
    (standardToGeneralizedSingular α K).app U x =
      α.app U.unop ≫ SSet.yonedaEquiv.symm x := by
  change α.app U.unop ≫ SSet.yonedaEquiv.symm x = _
  rfl

end LeanLCAExactChallenge.Infinity
