/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.StableFiniteShapeGluing

/-!
# Finite ∞-bicompleteness gluing for `correctedQuotientDGQCat`

This file builds the finite-shape limit and colimit gluing pipeline for quasicategories and
specializes it to `correctedQuotientDGQCat`:

1. **Standard simplex limits and colimits**: every quasicategory `Q` has `Δ[d]`-shaped limits
   (computed by evaluation at vertex `0`) and `Δ[d]`-shaped colimits (computed by evaluation at
   vertex `d`), for every `d : ℕ`.
2. **Shape isomorphism invariance and `QCat` product adjunctions**: `HasLimitsOfShape` and
   `HasColimitsOfShape` are invariant under isomorphisms of shapes, and the Cartesian product
   of two bicategorical adjunctions in `SSet.QCat` is again a bicategorical adjunction
   (using the monoidal structure on `SSet.hoFunctor`).
3. **Binary and finite coproduct closure**: from empty limits/colimits and binary
   products/coproducts (`BinaryDiscreteShape`), limits and colimits are closed under all finite
   coproducts of shapes, yielding unconditional finite discrete and cell-attachment-cell
   limits/colimits for `correctedQuotientDGQCat`.
4. **Skeletal induction for finite simplicial sets**: using `SSet.relativeCellComplexOfMono.isPushout`
   and `SSet.hasDimensionLT_of_finite`, `HasFiniteInfinityLimits Q` and
   `HasFiniteInfinityColimits Q` reduce directly to empty limits/colimits, binary
   products/coproducts, and pushout gluing along monomorphisms.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

universe u

/-! ### Part 1: Standard simplex limits and colimits for every quasicategory -/

section StdSimplexLimitsColimits

/-- The initial vertex `0` of `Δ[d]`, as a map `𝟙_ SSet ⟶ Δ[d]`. -/
def stdSimplexInitialVertex (d : ℕ) : (𝟙_ SSet.{u}) ⟶ (Δ[d] : SSet.{u}) where
  app m := ↾fun _ ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun _ ↦ (0 : Fin (d + 1)), fun _ _ _ ↦ le_rfl⟩)
  naturality _ _ _ := by
    ext _
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    rfl

/-- The terminal vertex `d` of `Δ[d]`, as a map `𝟙_ SSet ⟶ Δ[d]`. -/
def stdSimplexTerminalVertex (d : ℕ) : (𝟙_ SSet.{u}) ⟶ (Δ[d] : SSet.{u}) where
  app m := ↾fun _ ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun _ ↦ Fin.last d, fun _ _ _ ↦ le_rfl⟩)
  naturality _ _ _ := by
    ext _
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    rfl

/-- Contracting homotopy `Δ[d] ⊗ Δ[1] ⟶ Δ[d]` from vertex `0` to `𝟙 Δ[d]`. -/
def stdSimplexInitialHomotopy (d : ℕ) :
    (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) where
  app m := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then (0 : Fin (d + 1))
      else (SSet.stdSimplex.objEquiv p.1).toOrderHom a,
     fun a b hab ↦ by
      dsimp only
      have hmono2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
      have hmono1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso
        have ha1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 := by
          apply Fin.ext
          have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).isLt
          have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≠ 0 :=
            fun hv ↦ ha (Fin.ext hv)
          change _ < 2 at hlt
          change _ = 1
          omega
        simp [ha1, hb] at hmono2
      · exact hmono1⟩)
  naturality _ _ _ := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    rfl

private theorem stdSimplexInitialHomotopy_zero (d : ℕ) :
    (ρ_ (Δ[d] : SSet.{u})).inv ≫
        ((Δ[d] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
        stdSimplexInitialHomotopy.{u} d =
      CartesianMonoidalCategory.toUnit (Δ[d] : SSet.{u}) ≫ stdSimplexInitialVertex.{u} d := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0
    then (0 : Fin (d + 1)) else (SSet.stdSimplex.objEquiv x).toOrderHom a) = (0 : Fin (d + 1))
  have hz : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0 :=
    rfl
  rw [hz]
  rfl

private theorem stdSimplexInitialHomotopy_one (d : ℕ) :
    (ρ_ (Δ[d] : SSet.{u})).inv ≫
        ((Δ[d] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
        stdSimplexInitialHomotopy.{u} d =
      𝟙 (Δ[d] : SSet.{u}) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 0
    then (0 : Fin (d + 1)) else (SSet.stdSimplex.objEquiv x).toOrderHom a) =
    (SSet.stdSimplex.objEquiv x).toOrderHom a
  have ho : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 1 :=
    rfl
  rw [ho]
  rfl

private theorem stdSimplexInitialHomotopy_vertex (d : ℕ) :
    (stdSimplexInitialVertex.{u} d ▷ (Δ[1] : SSet.{u})) ≫ stdSimplexInitialHomotopy.{u} d =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫
        stdSimplexInitialVertex.{u} d := by
  ext m p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0
    then (0 : Fin (d + 1)) else (0 : Fin (d + 1))) = (0 : Fin (d + 1))
  simp

/-- Contracting homotopy `Δ[d] ⊗ Δ[1] ⟶ Δ[d]` from `𝟙 Δ[d]` to vertex `d`. -/
def stdSimplexTerminalHomotopy (d : ℕ) :
    (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) where
  app m := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0
      then (SSet.stdSimplex.objEquiv p.1).toOrderHom a else Fin.last d,
     fun a b hab ↦ by
      dsimp only
      have hmono2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
      have hmono1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
      split_ifs with ha hb hb
      · exact hmono1
      · exact Fin.le_last _
      · exfalso
        have ha1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 := by
          apply Fin.ext
          have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).isLt
          have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≠ 0 :=
            fun hv ↦ ha (Fin.ext hv)
          change _ < 2 at hlt
          change _ = 1
          omega
        simp [ha1, hb] at hmono2
      · exact le_rfl⟩)
  naturality _ _ _ := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    rfl

private theorem stdSimplexTerminalHomotopy_zero (d : ℕ) :
    (ρ_ (Δ[d] : SSet.{u})).inv ≫
        ((Δ[d] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
        stdSimplexTerminalHomotopy.{u} d =
      𝟙 (Δ[d] : SSet.{u}) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0
    then (SSet.stdSimplex.objEquiv x).toOrderHom a else Fin.last d) =
    (SSet.stdSimplex.objEquiv x).toOrderHom a
  have hz : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0 :=
    rfl
  rw [hz]
  rfl

private theorem stdSimplexTerminalHomotopy_one (d : ℕ) :
    (ρ_ (Δ[d] : SSet.{u})).inv ≫
        ((Δ[d] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
        stdSimplexTerminalHomotopy.{u} d =
      CartesianMonoidalCategory.toUnit (Δ[d] : SSet.{u}) ≫ stdSimplexTerminalVertex.{u} d := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 0
    then (SSet.stdSimplex.objEquiv x).toOrderHom a else Fin.last d) = Fin.last d
  have ho : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 1 :=
    rfl
  rw [ho]
  rfl

private theorem stdSimplexTerminalHomotopy_vertex (d : ℕ) :
    (stdSimplexTerminalVertex.{u} d ▷ (Δ[1] : SSet.{u})) ≫ stdSimplexTerminalHomotopy.{u} d =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫
        stdSimplexTerminalVertex.{u} d := by
  ext m p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0
    then Fin.last d else Fin.last d) = Fin.last d
  simp

/-- Every quasicategory `Q` has `Δ[d]`-shaped limits (computed by evaluation at vertex `0`). -/
theorem stdSimplex_hasLimits (d : ℕ) (Q : SSet.QCat.{u}) :
    HasLimitsOfShape (Δ[d] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[d] : SSet.{u}) Q) :=
  Bicategory.IsLeftAdjoint.mk <|
    constantDiagram_adj_eval_of_initialHomotopy
      (stdSimplexInitialVertex.{u} d)
      (stdSimplexInitialHomotopy.{u} d)
      (stdSimplexInitialHomotopy_zero.{u} d)
      (stdSimplexInitialHomotopy_one.{u} d)
      (stdSimplexInitialHomotopy_vertex.{u} d)
      Q

/-- Every quasicategory `Q` has `Δ[d]`-shaped colimits (computed by evaluation at vertex `d`). -/
theorem stdSimplex_hasColimits (d : ℕ) (Q : SSet.QCat.{u}) :
    HasColimitsOfShape (Δ[d] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[d] : SSet.{u}) Q) :=
  Bicategory.IsRightAdjoint.mk <|
    eval_adj_constantDiagram_of_terminalHomotopy
      (stdSimplexTerminalVertex.{u} d)
      (stdSimplexTerminalHomotopy.{u} d)
      (stdSimplexTerminalHomotopy_zero.{u} d)
      (stdSimplexTerminalHomotopy_one.{u} d)
      (stdSimplexTerminalHomotopy_vertex.{u} d)
      Q

end StdSimplexLimitsColimits

/-! ### Part 2: Shape isomorphism invariance -/

section ShapeIsoInvariance

/-- An isomorphism of simplicial shapes `K ≅ L` induces an isomorphism of functor
quasicategories `functorQCat L Q ≅ functorQCat K Q`. -/
def functorQCatIsoOfShapeIso {K L : SSet.{u}} (e : K ≅ L) (Q : SSet.QCat.{u}) :
    functorQCat L Q (canonicalFunctorQuasicategory L Q) ≅
      functorQCat K Q (canonicalFunctorQuasicategory K Q) where
  hom := functorQCatRestriction e.hom Q
  inv := functorQCatRestriction e.inv Q
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre e.hom).app Q.obj ≫ (MonoidalClosed.pre e.inv).app Q.obj = 𝟙 _
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      e.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalClosed.uncurry_id_eq_ev]
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre e.inv).app Q.obj ≫ (MonoidalClosed.pre e.hom).app Q.obj = 𝟙 _
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      e.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalClosed.uncurry_id_eq_ev]

/-- Existence of `K`-shaped limits is invariant under shape isomorphism `K ≅ L`. -/
theorem hasLimitsOfShape_of_iso {K L : SSet.{u}} (e : K ≅ L) (Q : SSet.QCat.{u})
    (hK : HasLimitsOfShape K Q (canonicalFunctorQuasicategory K Q)) :
    HasLimitsOfShape L Q (canonicalFunctorQuasicategory L Q) := by
  let : Bicategory.IsLeftAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) := hK
  have hAdj := (Bicategory.Adjunction.ofIsLeftAdjoint
    (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).comp
    (bicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso (functorQCatIsoOfShapeIso e Q).symm))
  have heq : constantDiagram L Q (canonicalFunctorQuasicategory L Q) =
      constantDiagram K Q (canonicalFunctorQuasicategory K Q) ≫
        (functorQCatIsoOfShapeIso e Q).inv :=
    (constantDiagram_comp_restriction e.inv Q).symm
  exact Bicategory.IsLeftAdjoint.mk (hAdj.ofIsoLeft (eqToIso heq))

/-- Existence of `K`-shaped colimits is invariant under shape isomorphism `K ≅ L`. -/
theorem hasColimitsOfShape_of_iso {K L : SSet.{u}} (e : K ≅ L) (Q : SSet.QCat.{u})
    (hK : HasColimitsOfShape K Q (canonicalFunctorQuasicategory K Q)) :
    HasColimitsOfShape L Q (canonicalFunctorQuasicategory L Q) := by
  let : Bicategory.IsRightAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) := hK
  have hAdj := (reverseBicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatIsoOfShapeIso e Q).symm)).comp
    (Bicategory.Adjunction.ofIsRightAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
  have heq : constantDiagram L Q (canonicalFunctorQuasicategory L Q) =
      constantDiagram K Q (canonicalFunctorQuasicategory K Q) ≫
        (functorQCatIsoOfShapeIso e Q).inv :=
    (constantDiagram_comp_restriction e.inv Q).symm
  exact Bicategory.IsRightAdjoint.mk (hAdj.ofIsoRight (eqToIso heq))

end ShapeIsoInvariance

/-! ### Part 3: Cartesian product of `QCat` adjunctions and finite coproduct shape closure -/

section QCatProductAdjunction

local instance qcatFinBicompleteHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The Cartesian product of two quasicategories in `SSet.QCat`. -/
def qcatTensor (X Y : SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨X.obj ⊗ Y.obj, @quasicategory_tensor X.obj Y.obj X.property Y.property⟩

/-- The Cartesian product of two `1`-morphisms in `SSet.QCat`. -/
def qcatTensorMap {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    qcatTensor X₁ X₂ ⟶ qcatTensor Y₁ Y₂ :=
  ObjectProperty.homMk (f.hom ⊗ₘ g.hom)

private theorem qcatTensorMap_id (X₁ X₂ : SSet.QCat.{u}) :
    qcatTensorMap (𝟙 X₁) (𝟙 X₂) = 𝟙 (qcatTensor X₁ X₂) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact MonoidalCategory.id_tensorHom_id X₁.obj X₂.obj

private theorem qcatTensorMap_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.QCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    qcatTensorMap (f₁ ≫ g₁) (f₂ ≫ g₂) = qcatTensorMap f₁ f₂ ≫ qcatTensorMap g₁ g₂ := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom).symm

/-- Simplicial external tensor map `(X₁ ⟹ Y₁) ⊗ (X₂ ⟹ Y₂) ⟶ (X₁ ⊗ X₂ ⟹ Y₁ ⊗ Y₂)`. -/
def tensorIhomMap (X₁ Y₁ X₂ Y₂ : SSet.{u}) :
    ((ihom X₁).obj Y₁) ⊗ ((ihom X₂).obj Y₂) ⟶
      (ihom (X₁ ⊗ X₂)).obj (Y₁ ⊗ Y₂) :=
  MonoidalClosed.curry
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst X₁ X₂)
        (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst _ _) ≫
        (ihom.ev X₁).app Y₁)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd X₁ X₂)
        (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd _ _) ≫
        (ihom.ev X₂).app Y₂))

/-- The functor on homotopy categories induced by `tensorIhomMap`. -/
def tensorIhomHoFunctor (X₁ Y₁ X₂ Y₂ : SSet.{u}) :
    SSet.hoFunctor.obj ((ihom X₁).obj Y₁) × SSet.hoFunctor.obj ((ihom X₂).obj Y₂) ⥤
      SSet.hoFunctor.obj ((ihom (X₁ ⊗ X₂)).obj (Y₁ ⊗ Y₂)) :=
  ((Functor.LaxMonoidal.μ SSet.hoFunctor ((ihom X₁).obj Y₁) ((ihom X₂).obj Y₂)) ≫
    SSet.hoFunctor.map (tensorIhomMap X₁ Y₁ X₂ Y₂)).toFunctor

private theorem tensorIhomMap_vertex {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    (tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom X₁.obj).obj Y₁.obj) (MonoidalClosed.curry' f₁.hom),
         SSet.unitHomEquiv ((ihom X₂.obj).obj Y₂.obj) (MonoidalClosed.curry' f₂.hom)) =
      SSet.unitHomEquiv ((ihom (X₁.obj ⊗ X₂.obj)).obj (Y₁.obj ⊗ Y₂.obj))
        (MonoidalClosed.curry' (qcatTensorMap f₁ f₂).hom) := by
  apply EnrichedMappingCylinder.internalHomVertexMap_injective
  apply CartesianMonoidalCategory.hom_ext
  · change ((ρ_ (X₁.obj ⊗ X₂.obj)).inv ≫
      ((X₁.obj ⊗ X₂.obj) ◁ (SSet.unitHomEquiv _).symm
        ((tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj).app (op ⦋0⦌) _)) ≫
      (ihom.ev (X₁.obj ⊗ X₂.obj)).app (Y₁.obj ⊗ Y₂.obj)) ≫
        CartesianMonoidalCategory.fst Y₁.obj Y₂.obj =
      (f₁.hom ⊗ₘ f₂.hom) ≫ CartesianMonoidalCategory.fst Y₁.obj Y₂.obj
    have hpair :
        (SSet.unitHomEquiv _).symm
          ((tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj).app (op ⦋0⦌)
            (SSet.unitHomEquiv ((ihom X₁.obj).obj Y₁.obj) (MonoidalClosed.curry' f₁.hom),
             SSet.unitHomEquiv ((ihom X₂.obj).obj Y₂.obj) (MonoidalClosed.curry' f₂.hom))) =
        CartesianMonoidalCategory.lift (MonoidalClosed.curry' f₁.hom)
          (MonoidalClosed.curry' f₂.hom) ≫ tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hpair]
    unfold tensorIhomMap
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc ((X₁.obj ⊗ X₂.obj) ◁ curry _),
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_fst, ← Category.assoc]
    have harg :
        (ρ_ (X₁.obj ⊗ X₂.obj)).inv ≫
          ((X₁.obj ⊗ X₂.obj) ◁ CartesianMonoidalCategory.lift (MonoidalClosed.curry' f₁.hom)
            (MonoidalClosed.curry' f₂.hom)) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁.obj ⊗ X₂.obj) _ ≫
              CartesianMonoidalCategory.fst X₁.obj X₂.obj)
            (CartesianMonoidalCategory.snd (X₁.obj ⊗ X₂.obj) _ ≫
              CartesianMonoidalCategory.fst _ _) =
        CartesianMonoidalCategory.fst X₁.obj X₂.obj ≫ (ρ_ X₁.obj).inv ≫
          (X₁.obj ◁ MonoidalClosed.curry' f₁.hom) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    have harg' := congrArg (fun φ ↦ φ ≫ (ihom.ev X₁.obj).app Y₁.obj) harg
    simp only [Category.assoc] at harg' ⊢
    rw [harg', MonoidalClosed.curry', ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.tensorHom_fst]
    simp
  · change ((ρ_ (X₁.obj ⊗ X₂.obj)).inv ≫
      ((X₁.obj ⊗ X₂.obj) ◁ (SSet.unitHomEquiv _).symm
        ((tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj).app (op ⦋0⦌) _)) ≫
      (ihom.ev (X₁.obj ⊗ X₂.obj)).app (Y₁.obj ⊗ Y₂.obj)) ≫
        CartesianMonoidalCategory.snd Y₁.obj Y₂.obj =
      (f₁.hom ⊗ₘ f₂.hom) ≫ CartesianMonoidalCategory.snd Y₁.obj Y₂.obj
    have hpair :
        (SSet.unitHomEquiv _).symm
          ((tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj).app (op ⦋0⦌)
            (SSet.unitHomEquiv ((ihom X₁.obj).obj Y₁.obj) (MonoidalClosed.curry' f₁.hom),
             SSet.unitHomEquiv ((ihom X₂.obj).obj Y₂.obj) (MonoidalClosed.curry' f₂.hom))) =
        CartesianMonoidalCategory.lift (MonoidalClosed.curry' f₁.hom)
          (MonoidalClosed.curry' f₂.hom) ≫ tensorIhomMap X₁.obj Y₁.obj X₂.obj Y₂.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hpair]
    unfold tensorIhomMap
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc ((X₁.obj ⊗ X₂.obj) ◁ curry _),
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_snd, ← Category.assoc]
    have harg :
        (ρ_ (X₁.obj ⊗ X₂.obj)).inv ≫
          ((X₁.obj ⊗ X₂.obj) ◁ CartesianMonoidalCategory.lift (MonoidalClosed.curry' f₁.hom)
            (MonoidalClosed.curry' f₂.hom)) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁.obj ⊗ X₂.obj) _ ≫
              CartesianMonoidalCategory.snd X₁.obj X₂.obj)
            (CartesianMonoidalCategory.snd (X₁.obj ⊗ X₂.obj) _ ≫
              CartesianMonoidalCategory.snd _ _) =
        CartesianMonoidalCategory.snd X₁.obj X₂.obj ≫ (ρ_ X₂.obj).inv ≫
          (X₂.obj ◁ MonoidalClosed.curry' f₂.hom) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    have harg' := congrArg (fun φ ↦ φ ≫ (ihom.ev X₂.obj).app Y₂.obj) harg
    simp only [Category.assoc] at harg' ⊢
    rw [harg', MonoidalClosed.curry', ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.tensorHom_snd]
    simp

private theorem tensorIhomHoFunctor_obj {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    (tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).obj
        (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
         CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) =
      CategoryTheory.CatEnrichedOrdinary.homEquiv (qcatTensorMap f₁ f₂) := by
  exact congrArg
    (SSet.Truncated.HomotopyCategory.mk
      (V := (SSet.truncation 2).obj ((ihom (X₁.obj ⊗ X₂.obj)).obj (Y₁.obj ⊗ Y₂.obj))))
    (tensorIhomMap_vertex f₁ f₂)

/-- The Cartesian product of two `2`-cells in `SSet.QCat`. -/
def qcatTensorTwoCell {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂) :
    qcatTensorMap f₁ f₂ ⟶ qcatTensorMap g₁ g₂ :=
  CategoryTheory.CatEnrichedOrdinary.Hom.mk
    (eqToHom (tensorIhomHoFunctor_obj f₁ f₂).symm ≫
      (tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
        (CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
         CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) ≫
      eqToHom (tensorIhomHoFunctor_obj g₁ g₂))

private theorem qcatTensorTwoCell_id {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    qcatTensorTwoCell (𝟙 f₁) (𝟙 f₂) = 𝟙 (qcatTensorMap f₁ f₂) := by
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  dsimp only [qcatTensorTwoCell]
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_id,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_id,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_id]
  have hid :
      (tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
        ((𝟙 (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁),
          𝟙 (CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) :
          (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
          (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) =
      𝟙 _ :=
    (tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map_id
      (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
       CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)
  rw [hid]
  simp

private theorem qcatTensorTwoCell_comp {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {f₁ g₁ h₁ : X₁ ⟶ Y₁} {f₂ g₂ h₂ : X₂ ⟶ Y₂}
    (α₁ : f₁ ⟶ g₁) (β₁ : g₁ ⟶ h₁) (α₂ : f₂ ⟶ g₂) (β₂ : g₂ ⟶ h₂) :
    qcatTensorTwoCell (α₁ ≫ β₁) (α₂ ≫ β₂) =
      qcatTensorTwoCell α₁ α₂ ≫ qcatTensorTwoCell β₁ β₂ := by
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  dsimp only [qcatTensorTwoCell]
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_comp,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_comp,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_comp]
  change eqToHom _ ≫ (tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
      (((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
          CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
          (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
          (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)) ≫
       ((CategoryTheory.CatEnrichedOrdinary.Hom.base β₁,
          CategoryTheory.CatEnrichedOrdinary.Hom.base β₂) :
          (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv g₂) ⟶
          (CategoryTheory.CatEnrichedOrdinary.homEquiv h₁,
            CategoryTheory.CatEnrichedOrdinary.homEquiv h₂))) ≫ eqToHom _ = _
  rw [Functor.map_comp]
  simp

private theorem tensorIhomMap_pre {W₁ X₁ Y₁ W₂ X₂ Y₂ : SSet.{u}}
    (k₁ : W₁ ⟶ X₁) (k₂ : W₂ ⟶ X₂) :
    ((MonoidalClosed.pre k₁).app Y₁ ⊗ₘ (MonoidalClosed.pre k₂).app Y₂) ≫
        tensorIhomMap W₁ Y₁ W₂ Y₂ =
      tensorIhomMap X₁ Y₁ X₂ Y₂ ≫ (MonoidalClosed.pre (k₁ ⊗ₘ k₂)).app (Y₁ ⊗ Y₂) := by
  apply MonoidalClosed.uncurry_injective
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_pre]
    unfold tensorIhomMap
    rw [MonoidalClosed.uncurry_curry]
    simp only [Category.assoc]
    rw [← Category.assoc ((W₁ ⊗ W₂) ◁ curry _),
      MonoidalCategory.whisker_exchange, Category.assoc,
      ← Category.assoc ((X₁ ⊗ X₂) ◁ curry _),
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst]
    have hL :
        ((W₁ ⊗ W₂) ◁ ((MonoidalClosed.pre k₁).app Y₁ ⊗ₘ (MonoidalClosed.pre k₂).app Y₂)) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst W₁ W₂)
            (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst W₁ W₂)
          (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst _ _) ≫
          (W₁ ◁ (MonoidalClosed.pre k₁).app Y₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    have hR :
        ((k₁ ⊗ₘ k₂) ▷ (((ihom X₁).obj Y₁) ⊗ ((ihom X₂).obj Y₂))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst X₁ X₂)
            (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst W₁ W₂)
          (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.fst _ _) ≫
          (k₁ ▷ (ihom X₁).obj Y₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [← Category.assoc _ _ ((ihom.ev W₁).app Y₁), hL, Category.assoc,
      ← Category.assoc _ _ ((ihom.ev X₁).app Y₁), hR, Category.assoc]
    simp
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_pre]
    unfold tensorIhomMap
    rw [MonoidalClosed.uncurry_curry]
    simp only [Category.assoc]
    rw [← Category.assoc ((W₁ ⊗ W₂) ◁ curry _),
      MonoidalCategory.whisker_exchange, Category.assoc,
      ← Category.assoc ((X₁ ⊗ X₂) ◁ curry _),
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]
    have hL :
        ((W₁ ⊗ W₂) ◁ ((MonoidalClosed.pre k₁).app Y₁ ⊗ₘ (MonoidalClosed.pre k₂).app Y₂)) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd W₁ W₂)
            (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd W₁ W₂)
          (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd _ _) ≫
          (W₂ ◁ (MonoidalClosed.pre k₂).app Y₂) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    have hR :
        ((k₁ ⊗ₘ k₂) ▷ (((ihom X₁).obj Y₁) ⊗ ((ihom X₂).obj Y₂))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd X₁ X₂)
            (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd W₁ W₂)
          (CartesianMonoidalCategory.snd (W₁ ⊗ W₂) _ ≫ CartesianMonoidalCategory.snd _ _) ≫
          (k₂ ▷ (ihom X₂).obj Y₂) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [← Category.assoc _ _ ((ihom.ev W₂).app Y₂), hL, Category.assoc,
      ← Category.assoc _ _ ((ihom.ev X₂).app Y₂), hR, Category.assoc]
    simp

private theorem tensorIhomMap_post {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}}
    (r₁ : Y₁ ⟶ Z₁) (r₂ : Y₂ ⟶ Z₂) :
    (((ihom X₁).map r₁) ⊗ₘ ((ihom X₂).map r₂)) ≫ tensorIhomMap X₁ Z₁ X₂ Z₂ =
      tensorIhomMap X₁ Y₁ X₂ Y₂ ≫ (ihom (X₁ ⊗ X₂)).map (r₁ ⊗ₘ r₂) := by
  apply MonoidalClosed.uncurry_injective
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
    unfold tensorIhomMap
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      ← Category.assoc _ _ r₁, CartesianMonoidalCategory.lift_fst]
    have hL :
        ((X₁ ⊗ X₂) ◁ (((ihom X₁).map r₁) ⊗ₘ ((ihom X₂).map r₂))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst X₁ X₂)
            (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst X₁ X₂)
          (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.fst _ _) ≫
          (X₁ ◁ (ihom X₁).map r₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [← Category.assoc _ _ ((ihom.ev X₁).app Z₁), hL, Category.assoc]
    simp [Category.assoc]
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
    unfold tensorIhomMap
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      ← Category.assoc _ _ r₂, CartesianMonoidalCategory.lift_snd]
    have hL :
        ((X₁ ⊗ X₂) ◁ (((ihom X₁).map r₁) ⊗ₘ ((ihom X₂).map r₂))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd X₁ X₂)
            (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd _ _) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd X₁ X₂)
          (CartesianMonoidalCategory.snd (X₁ ⊗ X₂) _ ≫ CartesianMonoidalCategory.snd _ _) ≫
          (X₂ ◁ (ihom X₂).map r₂) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [← Category.assoc _ _ ((ihom.ev X₂).app Z₂), hL, Category.assoc]
    simp [Category.assoc]

private theorem qcatTensorTwoCell_eqToHom {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂} (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) :
    qcatTensorTwoCell (eqToHom h₁) (eqToHom h₂) =
      eqToHom (by rw [h₁, h₂]) := by
  subst h₁
  subst h₂
  simpa using qcatTensorTwoCell_id f₁ f₂

private theorem prod_hom_heq {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {a₁ b₁ a₁' b₁' : C₁} {a₂ b₂ a₂' b₂' : C₂}
    {f₁ : a₁ ⟶ b₁} {g₁ : a₁' ⟶ b₁'} {f₂ : a₂ ⟶ b₂} {g₂ : a₂' ⟶ b₂'}
    (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
    (h₁ : HEq f₁ g₁) (h₂ : HEq f₂ g₂) :
    HEq ((f₁, f₂) : (a₁, a₂) ⟶ (b₁, b₂)) ((g₁, g₂) : (a₁', a₂') ⟶ (b₁', b₂')) := by
  subst ha₁; subst hb₁; subst ha₂; subst hb₂
  cases eq_of_heq h₁; cases eq_of_heq h₂; rfl

private theorem functor_map_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst ha; subst hb; cases eq_of_heq h; rfl

private theorem qcatTensorTwoCell_whiskerLeft {W₁ X₁ Y₁ W₂ X₂ Y₂ : SSet.QCat.{u}}
    (k₁ : W₁ ⟶ X₁) (k₂ : W₂ ⟶ X₂)
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂) :
    qcatTensorMap k₁ k₂ ◁ qcatTensorTwoCell α₁ α₂ =
      eqToHom (qcatTensorMap_comp k₁ f₁ k₂ f₂).symm ≫
        qcatTensorTwoCell (k₁ ◁ α₁) (k₂ ◁ α₂) ≫
        eqToHom (qcatTensorMap_comp k₁ g₁ k₂ g₂) := by
  have hfun :
      ((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.prod
          (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor) ⋙
        tensorIhomHoFunctor W₁.obj Y₁.obj W₂.obj Y₂.obj =
      tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj ⋙
        (SSet.hoFunctor.map ((MonoidalClosed.pre (k₁.hom ⊗ₘ k₂.hom)).app (Y₁.obj ⊗ Y₂.obj))).toFunctor := by
    have hμ := Functor.LaxMonoidal.μ_natural SSet.hoFunctor
      ((MonoidalClosed.pre k₁.hom).app Y₁.obj) ((MonoidalClosed.pre k₂.hom).app Y₂.obj)
    have h1 := congrArg (fun φ ↦ φ ≫ SSet.hoFunctor.map (tensorIhomMap W₁.obj Y₁.obj W₂.obj Y₂.obj)) hμ
    simp only [Category.assoc, ← Functor.map_comp] at h1
    rw [tensorIhomMap_pre, Functor.map_comp, ← Category.assoc] at h1
    exact congrArg Cat.Hom.toFunctor h1
  have hbase_eq : ∀ {A B : SSet.QCat.{u}} {u v : A ⟶ B} (h : u = v),
      CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom h) =
        eqToHom (congrArg CategoryTheory.CatEnrichedOrdinary.homEquiv h) := by
    intro A B u v h
    subst h
    rw [eqToHom_refl, eqToHom_refl]
    exact CategoryTheory.CatEnrichedOrdinary.Hom.base_id u
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_comp,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_comp, hbase_eq, hbase_eq]
  dsimp only [qcatTensorTwoCell]
  have hL : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (qcatTensorMap k₁ k₂ ◁ qcatTensorTwoCell α₁ α₂))
      ((SSet.hoFunctor.map ((MonoidalClosed.pre (k₁.hom ⊗ₘ k₂.hom)).app
        (Y₁.obj ⊗ Y₂.obj))).toFunctor.map
        ((tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
          ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
            CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
            (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
              CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
            (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
              CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    refine (qcat_base_whiskerLeft_heq (qcatTensorMap k₁ k₂) (qcatTensorTwoCell α₁ α₂)).trans ?_
    dsimp only [qcatTensorTwoCell, internalHomPrecomp]
    change (SSet.hoFunctor.map ((MonoidalClosed.pre (k₁.hom ⊗ₘ k₂.hom)).app
      (Y₁.obj ⊗ Y₂.obj))).toFunctor.map (eqToHom _ ≫ _ ≫ eqToHom _) ≍ _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact HEq.rfl
  have hR : HEq ((tensorIhomHoFunctor W₁.obj Y₁.obj W₂.obj Y₂.obj).map
        ((CategoryTheory.CatEnrichedOrdinary.Hom.base (k₁ ◁ α₁),
          CategoryTheory.CatEnrichedOrdinary.Hom.base (k₂ ◁ α₂)) :
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (k₁ ≫ f₁),
            CategoryTheory.CatEnrichedOrdinary.homEquiv (k₂ ≫ f₂)) ⟶
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (k₁ ≫ g₁),
            CategoryTheory.CatEnrichedOrdinary.homEquiv (k₂ ≫ g₂))))
      ((tensorIhomHoFunctor W₁.obj Y₁.obj W₂.obj Y₂.obj).map
        (((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.map
            (CategoryTheory.CatEnrichedOrdinary.Hom.base α₁),
          (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.map
            (CategoryTheory.CatEnrichedOrdinary.Hom.base α₂)) :
          ((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁),
           (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) ⟶
          ((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁),
           (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    have h1 := qcat_base_whiskerLeft_heq k₁ α₁
    have h2 := qcat_base_whiskerLeft_heq k₂ α₂
    dsimp only [internalHomPrecomp] at h1 h2
    have hpre_obj : ∀ {A B C : SSet.QCat.{u}} (k : A ⟶ B) (f : B ⟶ C),
        CategoryTheory.CatEnrichedOrdinary.homEquiv (k ≫ f) =
          (SSet.hoFunctor.map ((MonoidalClosed.pre k.hom).app C.obj)).toFunctor.obj
            (CategoryTheory.CatEnrichedOrdinary.homEquiv f) := by
      intro A B C k f
      exact congrArg (SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj ((ihom A.obj).obj C.obj))) (by
          apply EnrichedMappingCylinder.internalHomVertexMap_injective
          change ((MonoidalCategory.rightUnitor A.obj).inv ≫
            (A.obj ◁ (SSet.unitHomEquiv _).symm
              ((SSet.unitHomEquiv _) (MonoidalClosed.curry' (k.hom ≫ f.hom)))) ≫
            (ihom.ev A.obj).app C.obj) =
            ((MonoidalCategory.rightUnitor A.obj).inv ≫
            (A.obj ◁ (SSet.unitHomEquiv _).symm
              (((MonoidalClosed.pre k.hom).app C.obj).app (op ⦋0⦌)
                ((SSet.unitHomEquiv _) (MonoidalClosed.curry' f.hom)))) ≫
            (ihom.ev A.obj).app C.obj)
          have hp : (SSet.unitHomEquiv _).symm
              (((MonoidalClosed.pre k.hom).app C.obj).app (op ⦋0⦌)
                ((SSet.unitHomEquiv _) (MonoidalClosed.curry' f.hom))) =
              MonoidalClosed.curry' f.hom ≫ (MonoidalClosed.pre k.hom).app C.obj := by
            apply (SSet.unitHomEquiv _).injective
            rw [Equiv.apply_symm_apply]; rfl
          rw [Equiv.symm_apply_apply, hp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            MonoidalClosed.curry', MonoidalClosed.curry',
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
            ← Category.assoc (A.obj ◁ MonoidalClosed.curry _),
            MonoidalCategory.whisker_exchange, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          simp)
    exact functor_map_heq (tensorIhomHoFunctor W₁.obj Y₁.obj W₂.obj Y₂.obj)
      (Prod.ext (hpre_obj k₁ f₁) (hpre_obj k₂ f₂))
      (Prod.ext (hpre_obj k₁ g₁) (hpre_obj k₂ g₂))
      (prod_hom_heq (hpre_obj k₁ f₁) (hpre_obj k₁ g₁) (hpre_obj k₂ f₂) (hpre_obj k₂ g₂) h1 h2)
  have hcomp_heq :
      HEq ((tensorIhomHoFunctor W₁.obj Y₁.obj W₂.obj Y₂.obj).map
            (((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.map
                (CategoryTheory.CatEnrichedOrdinary.Hom.base α₁),
              (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.map
                (CategoryTheory.CatEnrichedOrdinary.Hom.base α₂)) :
              ((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁),
               (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) ⟶
              ((SSet.hoFunctor.map ((MonoidalClosed.pre k₁.hom).app Y₁.obj)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁),
               (SSet.hoFunctor.map ((MonoidalClosed.pre k₂.hom).app Y₂.obj)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv g₂))))
          ((SSet.hoFunctor.map ((MonoidalClosed.pre (k₁.hom ⊗ₘ k₂.hom)).app
              (Y₁.obj ⊗ Y₂.obj))).toFunctor.map
            ((tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
              ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
                CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
                (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
                  CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
                (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
                  CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    have h := Functor.congr_hom hfun
      (f := ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
              CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
                CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
                CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))
    simp only [Functor.comp_map, Functor.prod_map] at h
    rw [h]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact HEq.rfl
  apply eq_of_heq
  refine hL.trans (hcomp_heq.symm.trans (hR.symm.trans ?_))
  change HEq _ (eqToHom _ ≫ (eqToHom _ ≫ _ ≫ eqToHom _) ≫ eqToHom _)
  simp only [Category.assoc, eqToHom_trans, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

private theorem qcatTensorTwoCell_whiskerRight {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.QCat.{u}}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂)
    (r₁ : Y₁ ⟶ Z₁) (r₂ : Y₂ ⟶ Z₂) :
    qcatTensorTwoCell α₁ α₂ ▷ qcatTensorMap r₁ r₂ =
      eqToHom (qcatTensorMap_comp f₁ r₁ f₂ r₂).symm ≫
        qcatTensorTwoCell (α₁ ▷ r₁) (α₂ ▷ r₂) ≫
        eqToHom (qcatTensorMap_comp g₁ r₁ g₂ r₂) := by
  have hfun :
      ((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.prod
          (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor) ⋙
        tensorIhomHoFunctor X₁.obj Z₁.obj X₂.obj Z₂.obj =
      tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj ⋙
        (SSet.hoFunctor.map ((ihom (X₁.obj ⊗ X₂.obj)).map (r₁.hom ⊗ₘ r₂.hom))).toFunctor := by
    have hμ := Functor.LaxMonoidal.μ_natural SSet.hoFunctor
      ((ihom X₁.obj).map r₁.hom) ((ihom X₂.obj).map r₂.hom)
    have h1 := congrArg (fun φ ↦ φ ≫ SSet.hoFunctor.map (tensorIhomMap X₁.obj Z₁.obj X₂.obj Z₂.obj)) hμ
    simp only [Category.assoc, ← Functor.map_comp] at h1
    rw [tensorIhomMap_post, Functor.map_comp, ← Category.assoc] at h1
    exact congrArg Cat.Hom.toFunctor h1
  have hbase_eq : ∀ {A B : SSet.QCat.{u}} {u v : A ⟶ B} (h : u = v),
      CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom h) =
        eqToHom (congrArg CategoryTheory.CatEnrichedOrdinary.homEquiv h) := by
    intro A B u v h
    subst h
    rw [eqToHom_refl, eqToHom_refl]
    exact CategoryTheory.CatEnrichedOrdinary.Hom.base_id u
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_comp,
    CategoryTheory.CatEnrichedOrdinary.Hom.base_comp, hbase_eq, hbase_eq]
  dsimp only [qcatTensorTwoCell]
  have hL : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (qcatTensorTwoCell α₁ α₂ ▷ qcatTensorMap r₁ r₂))
      ((SSet.hoFunctor.map ((ihom (X₁.obj ⊗ X₂.obj)).map (r₁.hom ⊗ₘ r₂.hom))).toFunctor.map
        ((tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
          ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
            CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
            (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
              CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
            (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
              CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    refine (qcat_base_whiskerRight_heq (qcatTensorTwoCell α₁ α₂) (qcatTensorMap r₁ r₂)).trans ?_
    dsimp only [qcatTensorTwoCell]
    change (SSet.hoFunctor.map ((ihom (X₁.obj ⊗ X₂.obj)).map
      (r₁.hom ⊗ₘ r₂.hom))).toFunctor.map (eqToHom _ ≫ _ ≫ eqToHom _) ≍ _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact HEq.rfl
  have hR : HEq ((tensorIhomHoFunctor X₁.obj Z₁.obj X₂.obj Z₂.obj).map
        ((CategoryTheory.CatEnrichedOrdinary.Hom.base (α₁ ▷ r₁),
          CategoryTheory.CatEnrichedOrdinary.Hom.base (α₂ ▷ r₂)) :
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (f₁ ≫ r₁),
            CategoryTheory.CatEnrichedOrdinary.homEquiv (f₂ ≫ r₂)) ⟶
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (g₁ ≫ r₁),
            CategoryTheory.CatEnrichedOrdinary.homEquiv (g₂ ≫ r₂))))
      ((tensorIhomHoFunctor X₁.obj Z₁.obj X₂.obj Z₂.obj).map
        (((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.map
            (CategoryTheory.CatEnrichedOrdinary.Hom.base α₁),
          (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.map
            (CategoryTheory.CatEnrichedOrdinary.Hom.base α₂)) :
          ((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁),
           (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) ⟶
          ((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁),
           (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.obj
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    have h1 := qcat_base_whiskerRight_heq α₁ r₁
    have h2 := qcat_base_whiskerRight_heq α₂ r₂
    have hpost_obj : ∀ {A B C : SSet.QCat.{u}} (f : A ⟶ B) (r : B ⟶ C),
        CategoryTheory.CatEnrichedOrdinary.homEquiv (f ≫ r) =
          (SSet.hoFunctor.map ((ihom A.obj).map r.hom)).toFunctor.obj
            (CategoryTheory.CatEnrichedOrdinary.homEquiv f) := by
      intro A B C f r
      exact congrArg (SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj ((ihom A.obj).obj C.obj))) (by
          apply EnrichedMappingCylinder.internalHomVertexMap_injective
          change ((MonoidalCategory.rightUnitor A.obj).inv ≫
            (A.obj ◁ (SSet.unitHomEquiv _).symm
              ((SSet.unitHomEquiv _) (MonoidalClosed.curry' (f.hom ≫ r.hom)))) ≫
            (ihom.ev A.obj).app C.obj) =
            ((MonoidalCategory.rightUnitor A.obj).inv ≫
            (A.obj ◁ (SSet.unitHomEquiv _).symm
              (((ihom A.obj).map r.hom).app (op ⦋0⦌)
                ((SSet.unitHomEquiv _) (MonoidalClosed.curry' f.hom)))) ≫
            (ihom.ev A.obj).app C.obj)
          have hp : (SSet.unitHomEquiv _).symm
              (((ihom A.obj).map r.hom).app (op ⦋0⦌)
                ((SSet.unitHomEquiv _) (MonoidalClosed.curry' f.hom))) =
              MonoidalClosed.curry' f.hom ≫ (ihom A.obj).map r.hom := by
            apply (SSet.unitHomEquiv _).injective
            rw [Equiv.apply_symm_apply]; rfl
          rw [Equiv.symm_apply_apply, hp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            MonoidalClosed.curry', MonoidalClosed.curry',
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
            ihom.ev_naturality, ← Category.assoc (A.obj ◁ MonoidalClosed.curry _),
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          simp)
    exact functor_map_heq (tensorIhomHoFunctor X₁.obj Z₁.obj X₂.obj Z₂.obj)
      (Prod.ext (hpost_obj f₁ r₁) (hpost_obj f₂ r₂))
      (Prod.ext (hpost_obj g₁ r₁) (hpost_obj g₂ r₂))
      (prod_hom_heq (hpost_obj f₁ r₁) (hpost_obj g₁ r₁) (hpost_obj f₂ r₂) (hpost_obj g₂ r₂) h1 h2)
  have hcomp_heq :
      HEq ((tensorIhomHoFunctor X₁.obj Z₁.obj X₂.obj Z₂.obj).map
            (((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.map
                (CategoryTheory.CatEnrichedOrdinary.Hom.base α₁),
              (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.map
                (CategoryTheory.CatEnrichedOrdinary.Hom.base α₂)) :
              ((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁),
               (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv f₂)) ⟶
              ((SSet.hoFunctor.map ((ihom X₁.obj).map r₁.hom)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁),
               (SSet.hoFunctor.map ((ihom X₂.obj).map r₂.hom)).toFunctor.obj
                  (CategoryTheory.CatEnrichedOrdinary.homEquiv g₂))))
          ((SSet.hoFunctor.map ((ihom (X₁.obj ⊗ X₂.obj)).map
              (r₁.hom ⊗ₘ r₂.hom))).toFunctor.map
            ((tensorIhomHoFunctor X₁.obj Y₁.obj X₂.obj Y₂.obj).map
              ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
                CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
                (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
                  CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
                (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
                  CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))) := by
    have h := Functor.congr_hom hfun
      (f := ((CategoryTheory.CatEnrichedOrdinary.Hom.base α₁,
              CategoryTheory.CatEnrichedOrdinary.Hom.base α₂) :
              (CategoryTheory.CatEnrichedOrdinary.homEquiv f₁,
                CategoryTheory.CatEnrichedOrdinary.homEquiv f₂) ⟶
              (CategoryTheory.CatEnrichedOrdinary.homEquiv g₁,
                CategoryTheory.CatEnrichedOrdinary.homEquiv g₂)))
    simp only [Functor.comp_map, Functor.prod_map] at h
    rw [h]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact HEq.rfl
  apply eq_of_heq
  refine hL.trans (hcomp_heq.symm.trans (hR.symm.trans ?_))
  change HEq _ (eqToHom _ ≫ (eqToHom _ ≫ _ ≫ eqToHom _) ≫ eqToHom _)
  simp only [Category.assoc, eqToHom_trans, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

/-- The Cartesian product of two bicategorical adjunctions in `SSet.QCat` is a bicategorical
adjunction. -/
def qcatAdjunction_prod {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {F₁ : X₁ ⟶ Y₁} {G₁ : Y₁ ⟶ X₁} (adj₁ : Bicategory.Adjunction F₁ G₁)
    {F₂ : X₂ ⟶ Y₂} {G₂ : Y₂ ⟶ X₂} (adj₂ : Bicategory.Adjunction F₂ G₂) :
    Bicategory.Adjunction (qcatTensorMap F₁ F₂) (qcatTensorMap G₁ G₂) where
  unit := eqToHom (qcatTensorMap_id X₁ X₂).symm ≫
    qcatTensorTwoCell adj₁.unit adj₂.unit ≫
    eqToHom (qcatTensorMap_comp F₁ G₁ F₂ G₂)
  counit := eqToHom (qcatTensorMap_comp G₁ F₁ G₂ F₂).symm ≫
    qcatTensorTwoCell adj₁.counit adj₂.counit ≫
    eqToHom (qcatTensorMap_id Y₁ Y₂)
  left_triangle := by
    let F := qcatTensorMap F₁ F₂
    let G := qcatTensorMap G₁ G₂
    have hlt₁ : (adj₁.unit ▷ F₁) ≫
        eqToHom (Category.assoc F₁ G₁ F₁) ≫ (F₁ ◁ adj₁.counit) =
        eqToHom (by simp : 𝟙 X₁ ≫ F₁ = F₁ ≫ 𝟙 Y₁) := by
      have h := adj₁.left_triangle
      dsimp only [Bicategory.leftZigzag] at h
      rw [bicategoricalComp] at h
      have hbic : (BicategoricalCoherence.iso (f := (F₁ ≫ G₁) ≫ F₁) (g := F₁ ≫ G₁ ≫ F₁)).hom =
          eqToHom (Category.assoc F₁ G₁ F₁) := by
        change (α_ F₁ G₁ F₁).hom = _
        exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F₁ G₁ F₁)
      rw [hbic] at h
      simpa only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
    have hlt₂ : (adj₂.unit ▷ F₂) ≫
        eqToHom (Category.assoc F₂ G₂ F₂) ≫ (F₂ ◁ adj₂.counit) =
        eqToHom (by simp : 𝟙 X₂ ≫ F₂ = F₂ ≫ 𝟙 Y₂) := by
      have h := adj₂.left_triangle
      dsimp only [Bicategory.leftZigzag] at h
      rw [bicategoricalComp] at h
      have hbic : (BicategoricalCoherence.iso (f := (F₂ ≫ G₂) ≫ F₂) (g := F₂ ≫ G₂ ≫ F₂)).hom =
          eqToHom (Category.assoc F₂ G₂ F₂) := by
        change (α_ F₂ G₂ F₂).hom = _
        exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F₂ G₂ F₂)
      rw [hbic] at h
      simpa only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := (F ≫ G) ≫ F) (g := F ≫ G ≫ F)).hom =
        eqToHom (Category.assoc F G F) := by
      change (α_ F G F).hom = _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F)
    rw [hbic]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]
    have hWR_eq : ∀ {A B C : SSet.QCat.{u}} {u v : A ⟶ B} (h : u = v) (R : B ⟶ C),
        eqToHom h ▷ R = eqToHom (congrArg (fun k ↦ k ≫ R) h) := by
      intro _ _ _ _ _ h _; subst h; simp
    have hWL_eq : ∀ {A B C : SSet.QCat.{u}} (L : A ⟶ B) {u v : B ⟶ C} (h : u = v),
        L ◁ eqToHom h = eqToHom (congrArg (fun k ↦ L ≫ k) h) := by
      intro _ _ _ _ _ _ h; subst h; simp
    rw [hWR_eq, hWR_eq, hWL_eq, hWL_eq,
      qcatTensorTwoCell_whiskerRight, qcatTensorTwoCell_whiskerLeft]
    have hmid :
        qcatTensorTwoCell (adj₁.unit ▷ F₁) (adj₂.unit ▷ F₂) ≫
          eqToHom (by rw [qcatTensorMap_comp, qcatTensorMap_comp, qcatTensorMap_comp,
            qcatTensorMap_comp, Category.assoc]) ≫
          qcatTensorTwoCell (F₁ ◁ adj₁.counit) (F₂ ◁ adj₂.counit) =
        eqToHom (by simp) := by
      have h1 := congrArg₂ qcatTensorTwoCell hlt₁ hlt₂
      rw [qcatTensorTwoCell_comp, qcatTensorTwoCell_comp, qcatTensorTwoCell_eqToHom,
        qcatTensorTwoCell_eqToHom] at h1
      exact h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hmid ⊢
    have hmid_wrap := congrArg (fun x ↦
      eqToHom (by simp [F] :
        𝟙 (qcatTensor X₁ X₂) ≫ F = qcatTensorMap (𝟙 X₁ ≫ F₁) (𝟙 X₂ ≫ F₂)) ≫
      x ≫
      eqToHom (by simp [F] :
        qcatTensorMap (F₁ ≫ 𝟙 Y₁) (F₂ ≫ 𝟙 Y₂) = F ≫ 𝟙 (qcatTensor Y₁ Y₂))) hmid
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hmid_wrap
  right_triangle := by
    let F := qcatTensorMap F₁ F₂
    let G := qcatTensorMap G₁ G₂
    have hrt₁ : (G₁ ◁ adj₁.unit) ≫
        eqToHom (Category.assoc G₁ F₁ G₁).symm ≫ (adj₁.counit ▷ G₁) =
        eqToHom (by simp : G₁ ≫ 𝟙 X₁ = 𝟙 Y₁ ≫ G₁) := by
      have h := adj₁.right_triangle
      dsimp only [Bicategory.rightZigzag] at h
      rw [bicategoricalComp] at h
      have hbic : (BicategoricalCoherence.iso (f := G₁ ≫ F₁ ≫ G₁) (g := (G₁ ≫ F₁) ≫ G₁)).hom =
          eqToHom (Category.assoc G₁ F₁ G₁).symm := by
        change (α_ G₁ F₁ G₁).inv = _
        exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G₁ F₁ G₁)
      rw [hbic] at h
      simpa only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
    have hrt₂ : (G₂ ◁ adj₂.unit) ≫
        eqToHom (Category.assoc G₂ F₂ G₂).symm ≫ (adj₂.counit ▷ G₂) =
        eqToHom (by simp : G₂ ≫ 𝟙 X₂ = 𝟙 Y₂ ≫ G₂) := by
      have h := adj₂.right_triangle
      dsimp only [Bicategory.rightZigzag] at h
      rw [bicategoricalComp] at h
      have hbic : (BicategoricalCoherence.iso (f := G₂ ≫ F₂ ≫ G₂) (g := (G₂ ≫ F₂) ≫ G₂)).hom =
          eqToHom (Category.assoc G₂ F₂ G₂).symm := by
        change (α_ G₂ F₂ G₂).inv = _
        exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G₂ F₂ G₂)
      rw [hbic] at h
      simpa only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := G ≫ F ≫ G) (g := (G ≫ F) ≫ G)).hom =
        eqToHom (Category.assoc G F G).symm := by
      change (α_ G F G).inv = _
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G)
    rw [hbic]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]
    have hWR_eq : ∀ {A B C : SSet.QCat.{u}} {u v : A ⟶ B} (h : u = v) (R : B ⟶ C),
        eqToHom h ▷ R = eqToHom (congrArg (fun k ↦ k ≫ R) h) := by
      intro _ _ _ _ _ h _; subst h; simp
    have hWL_eq : ∀ {A B C : SSet.QCat.{u}} (L : A ⟶ B) {u v : B ⟶ C} (h : u = v),
        L ◁ eqToHom h = eqToHom (congrArg (fun k ↦ L ≫ k) h) := by
      intro _ _ _ _ _ _ h; subst h; simp
    rw [hWR_eq, hWR_eq, hWL_eq, hWL_eq,
      qcatTensorTwoCell_whiskerLeft, qcatTensorTwoCell_whiskerRight]
    have hmid :
        qcatTensorTwoCell (G₁ ◁ adj₁.unit) (G₂ ◁ adj₂.unit) ≫
          eqToHom (by rw [qcatTensorMap_comp, qcatTensorMap_comp, qcatTensorMap_comp,
            qcatTensorMap_comp, Category.assoc]) ≫
          qcatTensorTwoCell (adj₁.counit ▷ G₁) (adj₂.counit ▷ G₂) =
        eqToHom (by simp) := by
      have h1 := congrArg₂ qcatTensorTwoCell hrt₁ hrt₂
      rw [qcatTensorTwoCell_comp, qcatTensorTwoCell_comp, qcatTensorTwoCell_eqToHom,
        qcatTensorTwoCell_eqToHom] at h1
      exact h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hmid ⊢
    have hmid_wrap := congrArg (fun x ↦
      eqToHom (by simp [G] :
        G ≫ 𝟙 (qcatTensor X₁ X₂) = qcatTensorMap (G₁ ≫ 𝟙 X₁) (G₂ ≫ 𝟙 X₂)) ≫
      x ≫
      eqToHom (by simp [G] :
        qcatTensorMap (𝟙 Y₁ ≫ G₁) (𝟙 Y₂ ≫ G₂) = 𝟙 (qcatTensor Y₁ Y₂) ≫ G)) hmid
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hmid_wrap

end QCatProductAdjunction

/-! ### Part 4: Binary and finite coproduct shape closure -/

section FiniteCoproductShapeClosure

local instance qcatFinCoprodHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- For any two shapes `K, L` and quasicategory `Q`, `Q^(K ⨿ L) ≅ Q^K ⊗ Q^L` in `SSet.QCat`. -/
def functorQCatCoprodIso (K L : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCat (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q) ≅
      qcatTensor
        (functorQCat K Q (canonicalFunctorQuasicategory K Q))
        (functorQCat L Q (canonicalFunctorQuasicategory L Q)) := by
  let P : SSet.{u} := ((ihom K).obj Q.obj) ⊗ ((ihom L).obj Q.obj)
  let dist (X : SSet.{u}) : (K ⊗ X) ⨿ (L ⊗ X) ≅ (K ⨿ L) ⊗ X :=
    asIso (Limits.coprodComparison (MonoidalCategory.tensorRight X) K L)
  have hinl : ∀ (X : SSet.{u}), Limits.coprod.inl ≫ (dist X).hom = Limits.coprod.inl ▷ X := by
    intro X; simp [dist, Limits.coprodComparison]
  have hinr : ∀ (X : SSet.{u}), Limits.coprod.inr ≫ (dist X).hom = Limits.coprod.inr ▷ X := by
    intro X; simp [dist, Limits.coprodComparison]
  have hinl_inv : ∀ (X : SSet.{u}), (Limits.coprod.inl ▷ X) ≫ (dist X).inv = Limits.coprod.inl := by
    intro X; rw [← hinl X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinr_inv : ∀ (X : SSet.{u}), (Limits.coprod.inr ▷ X) ≫ (dist X).inv = Limits.coprod.inr := by
    intro X; rw [← hinr X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let fK : K ⊗ P ⟶ Q.obj :=
    (K ◁ CartesianMonoidalCategory.fst _ _) ≫ (ihom.ev K).app Q.obj
  let fL : L ⊗ P ⟶ Q.obj :=
    (L ◁ CartesianMonoidalCategory.snd _ _) ≫ (ihom.ev L).app Q.obj
  let invSSet : P ⟶ (ihom (K ⨿ L)).obj Q.obj :=
    MonoidalClosed.curry ((dist P).inv ≫ Limits.coprod.desc fK fL)
  let homSSet : (ihom (K ⨿ L)).obj Q.obj ⟶ P :=
    CartesianMonoidalCategory.lift
      ((MonoidalClosed.pre Limits.coprod.inl).app Q.obj)
      ((MonoidalClosed.pre Limits.coprod.inr).app Q.obj)
  have hhom_inv : homSSet ≫ invSSet = 𝟙 ((ihom (K ⨿ L)).obj Q.obj) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
    dsimp only [invSSet]
    rw [MonoidalClosed.uncurry_curry]
    rw [← Iso.cancel_iso_hom_left (dist ((ihom (K ⨿ L)).obj Q.obj))]
    apply Limits.coprod.hom_ext
    · rw [← Category.assoc, hinl, ← Category.assoc, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc, Category.assoc,
        ← Category.assoc (Limits.coprod.inl ▷ P), hinl_inv,
        Limits.coprod.inl_desc]
      dsimp only [fK]
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      have hfst : homSSet ≫ CartesianMonoidalCategory.fst _ _ =
          (MonoidalClosed.pre Limits.coprod.inl).app Q.obj :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [hfst, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre, ← Category.assoc, hinl]
    · rw [← Category.assoc, hinr, ← Category.assoc, ← Category.assoc,
        ← MonoidalCategory.whisker_exchange, Category.assoc, Category.assoc,
        ← Category.assoc (Limits.coprod.inr ▷ P), hinr_inv,
        Limits.coprod.inr_desc]
      dsimp only [fL]
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      have hsnd : homSSet ≫ CartesianMonoidalCategory.snd _ _ =
          (MonoidalClosed.pre Limits.coprod.inr).app Q.obj :=
        CartesianMonoidalCategory.lift_snd _ _
      rw [hsnd, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre, ← Category.assoc, hinr]
  have hinv_hom : invSSet ≫ homSSet = 𝟙 P := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.id_comp]
      dsimp only [homSSet]
      rw [CartesianMonoidalCategory.lift_fst]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
      dsimp only [invSSet]
      rw [MonoidalClosed.uncurry_curry, ← Category.assoc, hinl_inv, Limits.coprod.inl_desc]
      exact (MonoidalClosed.uncurry_natural_left (CartesianMonoidalCategory.fst _ _)
        (𝟙 ((ihom K).obj Q.obj))).symm.trans (by simp)
    · rw [Category.assoc, Category.id_comp]
      dsimp only [homSSet]
      rw [CartesianMonoidalCategory.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
      dsimp only [invSSet]
      rw [MonoidalClosed.uncurry_curry, ← Category.assoc, hinr_inv, Limits.coprod.inr_desc]
      exact (MonoidalClosed.uncurry_natural_left (CartesianMonoidalCategory.snd _ _)
        (𝟙 ((ihom L).obj Q.obj))).symm.trans (by simp)
  exact
    { hom := ObjectProperty.homMk homSSet
      inv := ObjectProperty.homMk invSSet
      hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory hhom_inv
      inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory hinv_hom }

/-- Tensor product of two isomorphisms in `SSet.QCat`. -/
def qcatTensorIso {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    qcatTensor X₁ X₂ ≅ qcatTensor Y₁ Y₂ where
  hom := qcatTensorMap e₁.hom e₂.hom
  inv := qcatTensorMap e₁.inv e₂.inv
  hom_inv_id := by
    rw [← qcatTensorMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, qcatTensorMap_id]
  inv_hom_id := by
    rw [← qcatTensorMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, qcatTensorMap_id]

/-- The canonical `SSet.QCat` isomorphism `Q^{BinaryDiscreteShape} ≅ Q ⊗ Q`. -/
def functorQCatBinaryDiscreteIso (Q : SSet.QCat.{u}) :
    functorQCat BinaryDiscreteShape Q (canonicalFunctorQuasicategory BinaryDiscreteShape Q) ≅
      qcatTensor Q Q :=
  functorQCatCoprodIso (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) Q ≪≫
    qcatTensorIso (functorQCatUnitIso Q) (functorQCatUnitIso Q)

private theorem constantDiagram_coprod_eq (K L : SSet.{u}) (Q : SSet.QCat.{u}) :
    constantDiagram (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q) =
      constantDiagram BinaryDiscreteShape Q
          (canonicalFunctorQuasicategory BinaryDiscreteShape Q) ≫
        (functorQCatBinaryDiscreteIso Q).hom ≫
        qcatTensorMap
          (constantDiagram K Q (canonicalFunctorQuasicategory K Q))
          (constantDiagram L Q (canonicalFunctorQuasicategory L Q)) ≫
        (functorQCatCoprodIso K L Q).inv := by
  rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply CartesianMonoidalCategory.hom_ext
  · change ((constantDiagram (K ⨿ L) Q _).hom ≫
        CartesianMonoidalCategory.lift ((MonoidalClosed.pre Limits.coprod.inl).app Q.obj)
          ((MonoidalClosed.pre Limits.coprod.inr).app Q.obj)) ≫
        CartesianMonoidalCategory.fst _ _ =
      (((constantDiagram BinaryDiscreteShape Q _).hom ≫
        (functorQCatBinaryDiscreteIso Q).hom.hom) ≫
        ((constantDiagram K Q _).hom ⊗ₘ (constantDiagram L Q _).hom)) ≫
        CartesianMonoidalCategory.fst _ _
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
      CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc]
    have hL : (constantDiagram (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q)).hom ≫
        (MonoidalClosed.pre Limits.coprod.inl).app Q.obj =
        (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom := by
      have h := congrArg (fun f ↦ f.hom)
        (constantDiagram_comp_restriction (Limits.coprod.inl : K ⟶ K ⨿ L) Q)
      exact h
    have hR : ((constantDiagram BinaryDiscreteShape Q
          (canonicalFunctorQuasicategory BinaryDiscreteShape Q)).hom ≫
        (functorQCatBinaryDiscreteIso Q).hom.hom) ≫
        CartesianMonoidalCategory.fst Q.obj Q.obj = 𝟙 Q.obj := by
      change ((constantDiagram BinaryDiscreteShape Q _).hom ≫
          CartesianMonoidalCategory.lift ((MonoidalClosed.pre Limits.coprod.inl).app Q.obj)
            ((MonoidalClosed.pre Limits.coprod.inr).app Q.obj) ≫
          ((functorQCatUnitIso Q).hom.hom ⊗ₘ (functorQCatUnitIso Q).hom.hom)) ≫
          CartesianMonoidalCategory.fst Q.obj Q.obj = 𝟙 Q.obj
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        ← Category.assoc (CartesianMonoidalCategory.lift _ _),
        CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      have h1 : (constantDiagram BinaryDiscreteShape Q _).hom ≫
          (MonoidalClosed.pre (Limits.coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape)).app Q.obj =
          (constantDiagram (𝟙_ SSet.{u}) Q _).hom :=
        congrArg (fun f ↦ f.hom)
          (constantDiagram_comp_restriction (Limits.coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape) Q)
      rw [h1]
      exact congrArg (fun f ↦ f.hom) (functorQCatUnitIso Q).inv_hom_id
    rw [hL, hR, Category.id_comp]
  · change ((constantDiagram (K ⨿ L) Q _).hom ≫
        CartesianMonoidalCategory.lift ((MonoidalClosed.pre Limits.coprod.inl).app Q.obj)
          ((MonoidalClosed.pre Limits.coprod.inr).app Q.obj)) ≫
        CartesianMonoidalCategory.snd _ _ =
      (((constantDiagram BinaryDiscreteShape Q _).hom ≫
        (functorQCatBinaryDiscreteIso Q).hom.hom) ≫
        ((constantDiagram K Q _).hom ⊗ₘ (constantDiagram L Q _).hom)) ≫
        CartesianMonoidalCategory.snd _ _
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
      CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc]
    have hL : (constantDiagram (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q)).hom ≫
        (MonoidalClosed.pre Limits.coprod.inr).app Q.obj =
        (constantDiagram L Q (canonicalFunctorQuasicategory L Q)).hom := by
      have h := congrArg (fun f ↦ f.hom)
        (constantDiagram_comp_restriction (Limits.coprod.inr : L ⟶ K ⨿ L) Q)
      exact h
    have hR : ((constantDiagram BinaryDiscreteShape Q
          (canonicalFunctorQuasicategory BinaryDiscreteShape Q)).hom ≫
        (functorQCatBinaryDiscreteIso Q).hom.hom) ≫
        CartesianMonoidalCategory.snd Q.obj Q.obj = 𝟙 Q.obj := by
      change ((constantDiagram BinaryDiscreteShape Q _).hom ≫
          CartesianMonoidalCategory.lift ((MonoidalClosed.pre Limits.coprod.inl).app Q.obj)
            ((MonoidalClosed.pre Limits.coprod.inr).app Q.obj) ≫
          ((functorQCatUnitIso Q).hom.hom ⊗ₘ (functorQCatUnitIso Q).hom.hom)) ≫
          CartesianMonoidalCategory.snd Q.obj Q.obj = 𝟙 Q.obj
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        ← Category.assoc (CartesianMonoidalCategory.lift _ _),
        CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      have h1 : (constantDiagram BinaryDiscreteShape Q _).hom ≫
          (MonoidalClosed.pre (Limits.coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape)).app Q.obj =
          (constantDiagram (𝟙_ SSet.{u}) Q _).hom :=
        congrArg (fun f ↦ f.hom)
          (constantDiagram_comp_restriction (Limits.coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape) Q)
      rw [h1]
      exact congrArg (fun f ↦ f.hom) (functorQCatUnitIso Q).inv_hom_id
    rw [hL, hR, Category.id_comp]

/-- If `Q` has binary products and `K`- and `L`-shaped limits, then `Q` has `(K ⨿ L)`-shaped
limits. -/
theorem hasLimitsOfShape_coprod {K L : SSet.{u}} (Q : SSet.QCat.{u})
    (hBin : HasLimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hK : HasLimitsOfShape K Q (canonicalFunctorQuasicategory K Q))
    (hL : HasLimitsOfShape L Q (canonicalFunctorQuasicategory L Q)) :
    HasLimitsOfShape (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q) := by
  let : Bicategory.IsLeftAdjoint
      (constantDiagram BinaryDiscreteShape Q
        (canonicalFunctorQuasicategory BinaryDiscreteShape Q)) := hBin
  let : Bicategory.IsLeftAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) := hK
  let : Bicategory.IsLeftAdjoint
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q)) := hL
  have h1 := Bicategory.Adjunction.ofIsLeftAdjoint
    (constantDiagram BinaryDiscreteShape Q (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
  have h2 := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso Q))
  have h3 := qcatAdjunction_prod
    (Bicategory.Adjunction.ofIsLeftAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (Bicategory.Adjunction.ofIsLeftAdjoint
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q)))
  have h4 := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatCoprodIso K L Q).symm)
  have hComp := h1.comp (h2.comp (h3.comp h4))
  exact Bicategory.IsLeftAdjoint.mk
    (hComp.ofIsoLeft (eqToIso (constantDiagram_coprod_eq K L Q)))

/-- If `Q` has binary coproducts and `K`- and `L`-shaped colimits, then `Q` has `(K ⨿ L)`-shaped
colimits. -/
theorem hasColimitsOfShape_coprod {K L : SSet.{u}} (Q : SSet.QCat.{u})
    (hBin : HasColimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hK : HasColimitsOfShape K Q (canonicalFunctorQuasicategory K Q))
    (hL : HasColimitsOfShape L Q (canonicalFunctorQuasicategory L Q)) :
    HasColimitsOfShape (K ⨿ L) Q (canonicalFunctorQuasicategory (K ⨿ L) Q) := by
  let : Bicategory.IsRightAdjoint
      (constantDiagram BinaryDiscreteShape Q
        (canonicalFunctorQuasicategory BinaryDiscreteShape Q)) := hBin
  let : Bicategory.IsRightAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) := hK
  let : Bicategory.IsRightAdjoint
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q)) := hL
  have h1 := Bicategory.Adjunction.ofIsRightAdjoint
    (constantDiagram BinaryDiscreteShape Q (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
  have h2 := reverseBicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso Q))
  have h3 := qcatAdjunction_prod
    (Bicategory.Adjunction.ofIsRightAdjoint
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (Bicategory.Adjunction.ofIsRightAdjoint
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q)))
  have h4 := reverseBicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatCoprodIso K L Q).symm)
  have hComp := ((h4.comp h3).comp h2).comp h1
  exact Bicategory.IsRightAdjoint.mk
    (hComp.ofIsoRight (eqToIso (constantDiagram_coprod_eq K L Q)))

private def sigmaEquivIso {ι₁ ι₂ : Type u} (e : ι₁ ≃ ι₂) (K : ι₂ → SSet.{u}) :
    (∐ fun i : ι₁ ↦ K (e i)) ≅ ∐ K where
  hom := Limits.Sigma.desc (fun i ↦ Limits.Sigma.ι K (e i))
  inv := Limits.Sigma.desc (fun j ↦
    eqToHom (by simp : K j = K (e (e.symm j))) ≫
      Limits.Sigma.ι (fun i : ι₁ ↦ K (e i)) (e.symm j))
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro i
    rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc, Category.comp_id]
    have haux : ∀ (j : ι₁) (h : K (e i) = K (e j)), j = i →
        eqToHom h ≫ Limits.Sigma.ι (fun i ↦ K (e i)) j = Limits.Sigma.ι (fun i ↦ K (e i)) i := by
      rintro _ h rfl
      simp
    exact haux (e.symm (e i)) _ (e.symm_apply_apply i)
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro j
    simp

private def sigmaOptionIso {α : Type u} (K : Option α → SSet.{u}) :
    (∐ K) ≅ K none ⨿ ∐ (fun a : α ↦ K (some a)) where
  hom := Limits.Sigma.desc fun
    | none => Limits.coprod.inl
    | some a => Limits.Sigma.ι (fun a : α ↦ K (some a)) a ≫ Limits.coprod.inr
  inv := Limits.coprod.desc
    (Limits.Sigma.ι K none)
    (Limits.Sigma.desc (fun a ↦ Limits.Sigma.ι K (some a)))
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    rintro (_ | a) <;> simp
  inv_hom_id := by
    apply Limits.coprod.hom_ext
    · simp
    · apply Limits.Sigma.hom_ext
      intro a
      simp

private def sigmaEmptyIso {ι : Type u} [IsEmpty ι] (K : ι → SSet.{u}) :
    (∐ K) ≅ ⊥_ SSet.{u} where
  hom := Limits.Sigma.desc (fun i ↦ IsEmpty.elim ‹IsEmpty ι› i)
  inv := Limits.initial.to _
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro i
    exact IsEmpty.elim ‹IsEmpty ι› i
  inv_hom_id := Limits.initial.hom_ext _ _

/-- If `Q` has empty limits and binary products, then `Q` has limits indexed by any finite
coproduct of shapes for which `Q` has limits. -/
theorem hasLimitsOfShape_sigma_of_finite {ι : Type u} [Finite ι] (K : ι → SSet.{u})
    (Q : SSet.QCat.{u})
    (hEmpty : HasLimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBin : HasLimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hK : ∀ i, HasLimitsOfShape (K i) Q (canonicalFunctorQuasicategory (K i) Q)) :
    HasLimitsOfShape (∐ K) Q (canonicalFunctorQuasicategory (∐ K) Q) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (n : ℕ) (ι : Type u) [Fintype ι] (_ : Fintype.card ι = n) (K : ι → SSet.{u}),
      (∀ i, HasLimitsOfShape (K i) Q (canonicalFunctorQuasicategory (K i) Q)) →
      HasLimitsOfShape (∐ K) Q (canonicalFunctorQuasicategory (∐ K) Q) from
    h (Fintype.card ι) ι rfl K hK
  intro n
  induction n with
  | zero =>
    intro ι _ hcard K _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    exact hasLimitsOfShape_of_iso (sigmaEmptyIso K).symm Q hEmpty
  | succ n ih =>
    intro ι _ hcard K hK
    let e : Option (ULift.{u} (Fin n)) ≃ ι :=
      ((Equiv.optionCongr Equiv.ulift).trans (finSuccEquiv n).symm).trans
        (Fintype.equivFinOfCardEq hcard).symm
    have htail : HasLimitsOfShape (∐ fun a : ULift.{u} (Fin n) ↦ K (e (some a))) Q
        (canonicalFunctorQuasicategory _ Q) :=
      ih (ULift.{u} (Fin n)) (by simp) (fun a ↦ K (e (some a))) (fun a ↦ hK (e (some a)))
    have hcop := hasLimitsOfShape_coprod Q hBin (hK (e none)) htail
    have hiso : (K (e none) ⨿ ∐ fun a : ULift.{u} (Fin n) ↦ K (e (some a))) ≅ ∐ K :=
      (sigmaOptionIso (fun x ↦ K (e x))).symm ≪≫ sigmaEquivIso e K
    exact hasLimitsOfShape_of_iso hiso Q hcop

/-- If `Q` has empty colimits and binary coproducts, then `Q` has colimits indexed by any finite
coproduct of shapes for which `Q` has colimits. -/
theorem hasColimitsOfShape_sigma_of_finite {ι : Type u} [Finite ι] (K : ι → SSet.{u})
    (Q : SSet.QCat.{u})
    (hEmpty : HasColimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBin : HasColimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hK : ∀ i, HasColimitsOfShape (K i) Q (canonicalFunctorQuasicategory (K i) Q)) :
    HasColimitsOfShape (∐ K) Q (canonicalFunctorQuasicategory (∐ K) Q) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (n : ℕ) (ι : Type u) [Fintype ι] (_ : Fintype.card ι = n) (K : ι → SSet.{u}),
      (∀ i, HasColimitsOfShape (K i) Q (canonicalFunctorQuasicategory (K i) Q)) →
      HasColimitsOfShape (∐ K) Q (canonicalFunctorQuasicategory (∐ K) Q) from
    h (Fintype.card ι) ι rfl K hK
  intro n
  induction n with
  | zero =>
    intro ι _ hcard K _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    exact hasColimitsOfShape_of_iso (sigmaEmptyIso K).symm Q hEmpty
  | succ n ih =>
    intro ι _ hcard K hK
    let e : Option (ULift.{u} (Fin n)) ≃ ι :=
      ((Equiv.optionCongr Equiv.ulift).trans (finSuccEquiv n).symm).trans
        (Fintype.equivFinOfCardEq hcard).symm
    have htail : HasColimitsOfShape (∐ fun a : ULift.{u} (Fin n) ↦ K (e (some a))) Q
        (canonicalFunctorQuasicategory _ Q) :=
      ih (ULift.{u} (Fin n)) (by simp) (fun a ↦ K (e (some a))) (fun a ↦ hK (e (some a)))
    have hcop := hasColimitsOfShape_coprod Q hBin (hK (e none)) htail
    have hiso : (K (e none) ⨿ ∐ fun a : ULift.{u} (Fin n) ↦ K (e (some a))) ≅ ∐ K :=
      (sigmaOptionIso (fun x ↦ K (e x))).symm ≪≫ sigmaEquivIso e K
    exact hasColimitsOfShape_of_iso hiso Q hcop

end FiniteCoproductShapeClosure

/-! ### Part 5: Skeletal induction — `HasFiniteInfinityBicompleteness` from mono pushout gluing -/

section SkeletalFiniteBicompleteness

/-- Limit gluing along pushouts of simplicial sets along a monomorphism `l : A ⟶ C`. -/
def HasMonoPushoutLimitGluing (Q : SSet.QCat.{u}) : Prop :=
  ∀ {A B C D : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D},
    IsPushout t l r b → Mono l →
    HasLimitsOfShape A Q (canonicalFunctorQuasicategory A Q) →
    HasLimitsOfShape B Q (canonicalFunctorQuasicategory B Q) →
    HasLimitsOfShape C Q (canonicalFunctorQuasicategory C Q) →
    HasLimitsOfShape D Q (canonicalFunctorQuasicategory D Q)

/-- Colimit gluing along pushouts of simplicial sets along a monomorphism `l : A ⟶ C`. -/
def HasMonoPushoutColimitGluing (Q : SSet.QCat.{u}) : Prop :=
  ∀ {A B C D : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D},
    IsPushout t l r b → Mono l →
    HasColimitsOfShape A Q (canonicalFunctorQuasicategory A Q) →
    HasColimitsOfShape B Q (canonicalFunctorQuasicategory B Q) →
    HasColimitsOfShape C Q (canonicalFunctorQuasicategory C Q) →
    HasColimitsOfShape D Q (canonicalFunctorQuasicategory D Q)

private def isoInitialOfHasDimensionLTZero (K : SSet.{u}) [K.HasDimensionLT 0] :
    K ≅ ⊥_ SSet.{u} := by
  have hempty : ∀ n : SimplexCategoryᵒᵖ, IsEmpty (K.obj n) := by
    intro n
    refine ⟨fun x ↦ ?_⟩
    cases n with
    | op n =>
      obtain ⟨m, f, _, y, _⟩ := K.exists_nonDegenerate x
      have hdeg : y.1 ∈ K.degenerate m := by
        rw [SSet.HasDimensionLT.degenerate_eq_top (X := K) (d := 0) m (Nat.zero_le _)]
        trivial
      exact y.2 hdeg
  refine
    { hom :=
        { app := fun n ↦ TypeCat.ofHom (fun x ↦ IsEmpty.elim (hempty n) x)
          naturality := fun X Y f ↦ by
            ext x
            exact IsEmpty.elim (hempty X) x }
      inv := Limits.initial.to K
      hom_inv_id := by
        ext n x
        exact IsEmpty.elim (hempty n) x
      inv_hom_id := Limits.initial.hom_ext _ _ }

private theorem isEmpty_initial_sset_obj (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((⊥_ SSet.{u}).obj n) := by
  let f : (⊥_ SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (PEmpty.{u + 1} : Type u) :=
    Limits.initial.to _
  exact ⟨fun x ↦ PEmpty.elim (f.app n x)⟩

private theorem skeletonOfMono_initial_hasDimensionLT (K : SSet.{u}) (d : ℕ) :
    (SSet.skeletonOfMono (Limits.initial.to K) d : SSet.{u}).HasDimensionLT d := by
  constructor
  intro n hn
  rw [Set.top_eq_univ, Set.eq_univ_iff_forall]
  intro x
  by_contra hnd
  have hx_nd : x.1 ∈ K.nonDegenerate n := by
    intro hdeg
    apply hnd
    rw [SSet.Subcomplex.mem_degenerate_iff]
    exact hdeg
  have hmem := (SSet.mem_skeletonOfMono_obj_iff_of_nonDegenerate
    (Limits.initial.to K) ⟨x.1, hx_nd⟩ d).mp x.2
  rcases hmem with hrange | hlt
  · rcases hrange with ⟨y, hy⟩
    exact (isEmpty_initial_sset_obj (op ⦋n⦌)).false y
  · omega

private theorem skeletonOfMono_initial_eq_top_of_hasDimensionLT (K : SSet.{u}) (d : ℕ)
    [K.HasDimensionLT d] :
    SSet.skeletonOfMono (Limits.initial.to K) d = ⊤ := by
  rw [eq_top_iff]
  intro n x _
  cases n with
  | op n =>
    obtain ⟨k, f, _, y, rfl⟩ := K.exists_nonDegenerate x
    have hkd : k < d := by
      by_contra hge
      have hdeg : y.1 ∈ K.degenerate k := by
        rw [SSet.HasDimensionLT.degenerate_eq_top (X := K) (d := d) k (Nat.le_of_not_lt hge)]
        trivial
      exact y.2 hdeg
    have hy : y.1 ∈ (SSet.skeletonOfMono (Limits.initial.to K) d).obj (op ⦋k⦌) :=
      (SSet.mem_skeletonOfMono_obj_iff_of_nonDegenerate (Limits.initial.to K) y d).mpr
        (Or.inr hkd)
    exact (SSet.skeletonOfMono (Limits.initial.to K) d).map f.op hy

private theorem boundary_hasDimensionLT (d : ℕ) :
    ((∂Δ[d] : SSet.{u})).HasDimensionLT d := by
  constructor
  intro n hn
  rw [Set.top_eq_univ, Set.eq_univ_iff_forall]
  intro x
  rw [SSet.Subcomplex.mem_degenerate_iff]
  by_contra hnd
  have hnd' : x.1 ∈ (Δ[d] : SSet.{u}).nonDegenerate n := hnd
  have hmono : Mono (SSet.stdSimplex.objEquiv x.1) := by
    rw [SSet.stdSimplex.mem_nonDegenerate_iff_mono] at hnd'
    exact hnd'
  have hinj : Function.Injective (SSet.stdSimplex.objEquiv x.1).toOrderHom :=
    SimplexCategory.mono_iff_injective.mp hmono
  have hcard : n + 1 ≤ d + 1 := by
    simpa using Fintype.card_le_of_injective _ hinj
  have hnd_eq : n = d := by omega
  subst hnd_eq
  have hsurj : Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom :=
    Finite.injective_iff_surjective.mp hinj
  exact x.2 hsurj

private instance finite_cell_of_finite {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    Finite (SSet.relativeCellComplexOfMono.Cell i d) :=
  Finite.of_injective
    (fun c : SSet.relativeCellComplexOfMono.Cell i d ↦
      (⟨c.simplex, c.nonDegenerate⟩ : Y.nonDegenerate d))
    (fun c₁ c₂ h ↦ by
      ext
      exact congrArg Subtype.val h)

/-- Skeletal induction: if `Q` has empty limits, binary products, and limit gluing along
pushouts of monomorphisms, then `Q` has all finite infinity-limits. -/
theorem hasFiniteInfinityLimits_of_pushoutGluing (Q : SSet.QCat.{u})
    (hEmpty : HasLimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBin : HasLimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hGlue : HasMonoPushoutLimitGluing Q) :
    HasFiniteInfinityLimits Q := by
  have hDim : ∀ (d : ℕ) (K : SSet.{u}), K.Finite → K.HasDimensionLT d →
      HasLimitsOfShape K Q (canonicalFunctorQuasicategory K Q) := by
    intro d
    induction d with
    | zero =>
      intro K _ h0
      exact hasLimitsOfShape_of_iso (isoInitialOfHasDimensionLTZero K).symm Q hEmpty
    | succ d ih =>
      intro K hFin hDimK
      have : K.Finite := hFin
      have : K.HasDimensionLT (d + 1) := hDimK
      let i : (⊥_ SSet.{u}) ⟶ K := Limits.initial.to K
      have : Mono i := by
        rw [NatTrans.mono_iff_mono_app]
        intro n
        rw [mono_iff_injective]
        intro x
        exact (isEmpty_initial_sset_obj n).elim x
      have hSkelD : HasLimitsOfShape (SSet.skeletonOfMono i d : SSet.{u}) Q
          (canonicalFunctorQuasicategory _ Q) :=
        ih (SSet.skeletonOfMono i d) inferInstance (skeletonOfMono_initial_hasDimensionLT K d)
      have hBdry : HasLimitsOfShape (∂Δ[d] : SSet.{u}) Q (canonicalFunctorQuasicategory _ Q) :=
        ih (∂Δ[d] : SSet.{u}) inferInstance (boundary_hasDimensionLT d)
      have hSigBdry : HasLimitsOfShape (SSet.relativeCellComplexOfMono.sigmaBoundary i d) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hasLimitsOfShape_sigma_of_finite (fun (_ : SSet.relativeCellComplexOfMono.Cell i d) ↦
          (∂Δ[d] : SSet.{u})) Q hEmpty hBin (fun _ ↦ hBdry)
      have hSigCell : HasLimitsOfShape (SSet.relativeCellComplexOfMono.sigmaStdSimplex i d) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hasLimitsOfShape_sigma_of_finite (fun (_ : SSet.relativeCellComplexOfMono.Cell i d) ↦
          Δ[d]) Q hEmpty hBin (fun _ ↦ stdSimplex_hasLimits d Q)
      have hSkelSucc : HasLimitsOfShape (SSet.skeletonOfMono i (d + 1) : SSet.{u}) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hGlue (SSet.relativeCellComplexOfMono.isPushout i d) inferInstance
          hSigBdry hSkelD hSigCell
      have htop : SSet.skeletonOfMono i (d + 1) = ⊤ :=
        skeletonOfMono_initial_eq_top_of_hasDimensionLT K (d + 1)
      have hiso : (SSet.skeletonOfMono i (d + 1) : SSet.{u}) ≅ K :=
        eqToIso (congrArg Subfunctor.toFunctor htop) ≪≫ SSet.Subcomplex.topIso K
      exact hasLimitsOfShape_of_iso hiso Q hSkelSucc
  intro K hFin
  have : K.Finite := hFin
  obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
  exact ⟨canonicalFunctorQuasicategory K Q, hDim d K hFin hd⟩

/-- Skeletal induction: if `Q` has empty colimits, binary coproducts, and colimit gluing along
pushouts of monomorphisms, then `Q` has all finite infinity-colimits. -/
theorem hasFiniteInfinityColimits_of_pushoutGluing (Q : SSet.QCat.{u})
    (hEmpty : HasColimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBin : HasColimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hGlue : HasMonoPushoutColimitGluing Q) :
    HasFiniteInfinityColimits Q := by
  have hDim : ∀ (d : ℕ) (K : SSet.{u}), K.Finite → K.HasDimensionLT d →
      HasColimitsOfShape K Q (canonicalFunctorQuasicategory K Q) := by
    intro d
    induction d with
    | zero =>
      intro K _ h0
      exact hasColimitsOfShape_of_iso (isoInitialOfHasDimensionLTZero K).symm Q hEmpty
    | succ d ih =>
      intro K hFin hDimK
      have : K.Finite := hFin
      have : K.HasDimensionLT (d + 1) := hDimK
      let i : (⊥_ SSet.{u}) ⟶ K := Limits.initial.to K
      have : Mono i := by
        rw [NatTrans.mono_iff_mono_app]
        intro n
        rw [mono_iff_injective]
        intro x
        exact (isEmpty_initial_sset_obj n).elim x
      have hSkelD : HasColimitsOfShape (SSet.skeletonOfMono i d : SSet.{u}) Q
          (canonicalFunctorQuasicategory _ Q) :=
        ih (SSet.skeletonOfMono i d) inferInstance (skeletonOfMono_initial_hasDimensionLT K d)
      have hBdry : HasColimitsOfShape (∂Δ[d] : SSet.{u}) Q (canonicalFunctorQuasicategory _ Q) :=
        ih (∂Δ[d] : SSet.{u}) inferInstance (boundary_hasDimensionLT d)
      have hSigBdry : HasColimitsOfShape (SSet.relativeCellComplexOfMono.sigmaBoundary i d) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hasColimitsOfShape_sigma_of_finite (fun (_ : SSet.relativeCellComplexOfMono.Cell i d) ↦
          (∂Δ[d] : SSet.{u})) Q hEmpty hBin (fun _ ↦ hBdry)
      have hSigCell : HasColimitsOfShape (SSet.relativeCellComplexOfMono.sigmaStdSimplex i d) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hasColimitsOfShape_sigma_of_finite (fun (_ : SSet.relativeCellComplexOfMono.Cell i d) ↦
          Δ[d]) Q hEmpty hBin (fun _ ↦ stdSimplex_hasColimits d Q)
      have hSkelSucc : HasColimitsOfShape (SSet.skeletonOfMono i (d + 1) : SSet.{u}) Q
          (canonicalFunctorQuasicategory _ Q) :=
        hGlue (SSet.relativeCellComplexOfMono.isPushout i d) inferInstance
          hSigBdry hSkelD hSigCell
      have htop : SSet.skeletonOfMono i (d + 1) = ⊤ :=
        skeletonOfMono_initial_eq_top_of_hasDimensionLT K (d + 1)
      have hiso : (SSet.skeletonOfMono i (d + 1) : SSet.{u}) ≅ K :=
        eqToIso (congrArg Subfunctor.toFunctor htop) ≪≫ SSet.Subcomplex.topIso K
      exact hasColimitsOfShape_of_iso hiso Q hSkelSucc
  intro K hFin
  have : K.Finite := hFin
  obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
  exact ⟨canonicalFunctorQuasicategory K Q, hDim d K hFin hd⟩

/-- Skeletal induction for finite infinity-bicompleteness from empty, binary, and
monomorphism-pushout gluing. -/
theorem hasFiniteInfinityBicompleteness_of_pushoutGluing (Q : SSet.QCat.{u})
    (hEmptyLim : HasLimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hEmptyColim : HasColimitsOfShape (⊥_ SSet.{u}) Q
      (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBinLim : HasLimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hBinColim : HasColimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hGlueLim : HasMonoPushoutLimitGluing Q)
    (hGlueColim : HasMonoPushoutColimitGluing Q) :
    HasFiniteInfinityBicompleteness Q :=
  ⟨hasFiniteInfinityLimits_of_pushoutGluing Q hEmptyLim hBinLim hGlueLim,
   hasFiniteInfinityColimits_of_pushoutGluing Q hEmptyColim hBinColim hGlueColim⟩

end SkeletalFiniteBicompleteness

/-! ### Part 6: Unconditional specializations for `correctedQuotientDGQCat` -/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

section CorrectedQuotientSpecializations

/-- `correctedQuotientDGQCat` has `Δ[d]`-shaped limits for every `d : ℕ`. -/
theorem correctedQuotientDGQCat_hasStdSimplexLimits (d : ℕ) :
    HasLimitsOfShape (Δ[d] : SSet.{1}) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (Δ[d] : SSet.{1}) correctedQuotientDGQCat) :=
  stdSimplex_hasLimits d correctedQuotientDGQCat

/-- `correctedQuotientDGQCat` has `Δ[d]`-shaped colimits for every `d : ℕ`. -/
theorem correctedQuotientDGQCat_hasStdSimplexColimits (d : ℕ) :
    HasColimitsOfShape (Δ[d] : SSet.{1}) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (Δ[d] : SSet.{1}) correctedQuotientDGQCat) :=
  stdSimplex_hasColimits d correctedQuotientDGQCat

/-- `correctedQuotientDGQCat` has limits indexed by any finite coproduct of shapes for which it
has limits. -/
theorem correctedQuotientDGQCat_hasFiniteCoprodLimits {ι : Type 1} [Finite ι]
    (K : ι → SSet.{1})
    (hK : ∀ i, HasLimitsOfShape (K i) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (K i) correctedQuotientDGQCat)) :
    HasLimitsOfShape (∐ K) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (∐ K) correctedQuotientDGQCat) :=
  hasLimitsOfShape_sigma_of_finite K correctedQuotientDGQCat
    correctedQuotientDGQCat_hasEmptyLimits
    correctedQuotientDGQCat_hasBinaryProducts hK

/-- `correctedQuotientDGQCat` has colimits indexed by any finite coproduct of shapes for which it
has colimits. -/
theorem correctedQuotientDGQCat_hasFiniteCoprodColimits {ι : Type 1} [Finite ι]
    (K : ι → SSet.{1})
    (hK : ∀ i, HasColimitsOfShape (K i) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (K i) correctedQuotientDGQCat)) :
    HasColimitsOfShape (∐ K) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (∐ K) correctedQuotientDGQCat) :=
  hasColimitsOfShape_sigma_of_finite K correctedQuotientDGQCat
    correctedQuotientDGQCat_hasEmptyColimits
    correctedQuotientDGQCat_hasBinaryCoproducts hK

/-- `correctedQuotientDGQCat` has all finite discrete products (limits over `∐ (_ : ι), Δ[0]`). -/
theorem correctedQuotientDGQCat_hasFiniteDiscreteProducts {ι : Type 1} [Finite ι] :
    HasLimitsOfShape (∐ fun (_ : ι) ↦ (Δ[0] : SSet.{1})) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (∐ fun (_ : ι) ↦ (Δ[0] : SSet.{1}))
        correctedQuotientDGQCat) :=
  correctedQuotientDGQCat_hasFiniteCoprodLimits (fun _ ↦ Δ[0])
    (fun _ ↦ correctedQuotientDGQCat_hasStdSimplexLimits 0)

/-- `correctedQuotientDGQCat` has all finite discrete coproducts (colimits over `∐ (_ : ι), Δ[0]`). -/
theorem correctedQuotientDGQCat_hasFiniteDiscreteCoproducts {ι : Type 1} [Finite ι] :
    HasColimitsOfShape (∐ fun (_ : ι) ↦ (Δ[0] : SSet.{1})) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (∐ fun (_ : ι) ↦ (Δ[0] : SSet.{1}))
        correctedQuotientDGQCat) :=
  correctedQuotientDGQCat_hasFiniteCoprodColimits (fun _ ↦ Δ[0])
    (fun _ ↦ correctedQuotientDGQCat_hasStdSimplexColimits 0)

/-- `correctedQuotientDGQCat` has finite infinity-bicompleteness once it admits limit and colimit
gluing along pushouts of monomorphisms. -/
theorem correctedQuotientDGQCat_hasFiniteInfinityBicompleteness_of_pushoutGluing
    (hGlueLim : HasMonoPushoutLimitGluing correctedQuotientDGQCat)
    (hGlueColim : HasMonoPushoutColimitGluing correctedQuotientDGQCat) :
    HasFiniteInfinityBicompleteness correctedQuotientDGQCat :=
  hasFiniteInfinityBicompleteness_of_pushoutGluing correctedQuotientDGQCat
    correctedQuotientDGQCat_hasEmptyLimits
    correctedQuotientDGQCat_hasEmptyColimits
    correctedQuotientDGQCat_hasBinaryProducts
    correctedQuotientDGQCat_hasBinaryCoproducts
    hGlueLim hGlueColim

end CorrectedQuotientSpecializations

end DrinfeldWord
end MetrizableBoundedComplexes

end Infinity
end LeanLCAExactChallenge
