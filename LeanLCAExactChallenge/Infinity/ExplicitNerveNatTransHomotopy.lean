/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNervePathFiltration
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! # Explicit nerve homotopies from natural transformations

An ordinary natural transformation determines a functor on the product with the walking
interval.  Taking its nerve gives a model of the associated simplicial homotopy whose
functoriality is visible before passing through an internal-Hom comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory Opposite Simplicial
open scoped MonoidalCategory Simplicial

/-- A natural transformation, regarded as a functor into composable arrows of length one. -/
def natTransComposableArrowFunctor
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) : C ⥤ ComposableArrows D 1 where
  obj X := ComposableArrows.mk₁ (α.app X)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (α.naturality f).symm
  map_id X := by
    apply ComposableArrows.hom_ext₁
    · exact F.map_id X
    · exact G.map_id X
  map_comp f g := by
    apply ComposableArrows.hom_ext₁
    · exact F.map_comp f g
    · exact G.map_comp f g

/-- The lifted walking interval maps to the ordinary two-element ordinal. -/
def liftedIntervalToFinTwo : ULift.{u} (Fin 2) ⥤ Fin 2 :=
  ULift.orderIso.monotone.functor

/-- The product-cylinder functor represented by a natural transformation. -/
def natTransCylinderFunctor
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) : C × ULift.{u} (Fin 2) ⥤ D :=
  Functor.uncurry.obj
    (natTransComposableArrowFunctor α ⋙
      (Functor.whiskeringLeft (ULift.{u} (Fin 2)) (Fin 2) D).obj
        liftedIntervalToFinTwo)

/-- The explicit simplicial cylinder map of the nerve of a natural transformation. -/
def explicitNerveNatTransHomotopyMap
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    CategoryTheory.nerve C ⊗ (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve D :=
  (𝟙 (CategoryTheory.nerve C) ⊗ₘ (SSet.stdSimplex.isoNerve 1).hom) ≫
    (CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit C
      (ULift.{u} (Fin 2))).inv ≫
    CategoryTheory.nerveMap (natTransCylinderFunctor α)

/-- The zero endpoint of the explicit cylinder is the source functor. -/
theorem explicitNerveNatTransHomotopyMap_zero
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.ι₀ ≫ explicitNerveNatTransHomotopyMap α =
      CategoryTheory.nerveMap F := by
  ext U x
  apply CategoryTheory.Functor.hext
    (h_obj := fun i ↦ by rfl)
    (h_map := fun i j f ↦ by
      apply heq_of_eq
      change F.map (x.map f) ≫ 𝟙 _ = F.map (x.map f)
      simp)

/-- The one endpoint of the explicit cylinder is the target functor. -/
theorem explicitNerveNatTransHomotopyMap_one
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.ι₁ ≫ explicitNerveNatTransHomotopyMap α =
      CategoryTheory.nerveMap G := by
  ext U x
  apply CategoryTheory.Functor.hext
    (h_obj := fun i ↦ by rfl)
    (h_map := fun i j f ↦ by
      apply heq_of_eq
      change G.map (x.map f) ≫ 𝟙 _ = G.map (x.map f)
      simp)

/-- For a thin target, the explicit cylinder is natural under precomposition. -/
theorem explicitNerveNatTransHomotopyMap_precomp_of_subsingleton
    {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [∀ X Y : D, Subsingleton (X ⟶ Y)]
    {F G : C ⥤ D} (α : F ⟶ G) (K : E ⥤ C) :
    CategoryTheory.nerveMap K ▷ (Δ[1] : SSet.{u}) ≫
        explicitNerveNatTransHomotopyMap α =
      explicitNerveNatTransHomotopyMap (Functor.whiskerLeft K α) := by
  ext U x i
  rfl

/-- The explicit cylinder of the identity natural transformation is the constant cylinder. -/
theorem explicitNerveNatTransHomotopyMap_id
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    [∀ X Y : D, Subsingleton (X ⟶ Y)]
    (F : C ⥤ D) :
    explicitNerveNatTransHomotopyMap (𝟙 F) =
      CartesianMonoidalCategory.fst
          (CategoryTheory.nerve C) (Δ[1] : SSet.{u}) ≫
        CategoryTheory.nerveMap F := by
  ext U x i
  dsimp [explicitNerveNatTransHomotopyMap, natTransCylinderFunctor,
    natTransComposableArrowFunctor, liftedIntervalToFinTwo,
    CategoryTheory.nerveMap,
    CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit]
  simp only [CategoryTheory.Functor.mapComposableArrows_obj_obj,
    CategoryTheory.Functor.prod'_obj, CategoryTheory.Functor.uncurry_obj_obj,
    CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.whiskeringLeft_obj_obj]
  dsimp [liftedIntervalToFinTwo, natTransComposableArrowFunctor]
  let t : Fin 2 := ULift.orderIso
    ((((𝟙 (CategoryTheory.nerve C)) ⊗ₘ (SSet.stdSimplex.isoNerve 1).hom).app U x).2.obj i)
  change (ComposableArrows.mk₁ (𝟙 (F.obj (x.1.obj i)))).obj t = F.obj (x.1.obj i)
  refine Fin.cases ?_ (fun j ↦ ?_) t
  · rfl
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl

/-- For a thin target, the explicit cylinder is natural under postcomposition. -/
theorem explicitNerveNatTransHomotopyMap_postcomp_of_subsingleton
    {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [∀ X Y : E, Subsingleton (X ⟶ Y)]
    {F G : C ⥤ D} (α : F ⟶ G) (K : D ⥤ E) :
    explicitNerveNatTransHomotopyMap α ≫ CategoryTheory.nerveMap K =
      explicitNerveNatTransHomotopyMap (Functor.whiskerRight α K) := by
  ext U x i
  change K.obj
      ((ComposableArrows.mk₁ (α.app (x.1.obj i))).obj
        (SSet.stdSimplex.objEquiv x.2 i)) =
    (ComposableArrows.mk₁ (K.map (α.app (x.1.obj i)))).obj
      (SSet.stdSimplex.objEquiv x.2 i)
  generalize SSet.stdSimplex.objEquiv x.2 i = t
  fin_cases t <;> rfl

/-- The explicit cylinder map packaged as a simplicial homotopy. -/
def explicitNerveNatTransHomotopy
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.Homotopy (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) where
  h := explicitNerveNatTransHomotopyMap α
  h₀ := explicitNerveNatTransHomotopyMap_zero α
  h₁ := explicitNerveNatTransHomotopyMap_one α
  rel := by
    ext U x
    exact x.1.2.elim

end LeanLCAExactChallenge.Infinity
