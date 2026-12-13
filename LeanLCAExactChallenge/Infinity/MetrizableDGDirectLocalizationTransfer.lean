/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationStability
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing

/-!
# Direct-DG localization transfer: mono-pushout gluing, diagram localization, and stability

This module advances the stability transfer across the unconditional direct-DG localization
`directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
directDGEquivalenceForcingQCat`:

1. **Section 1 (Comma/Cocomma Adjunction Converse & Mono-Pushout Gluing)**:
   - Proves `qcatAdjunction_to_commaCocommaEquiv`: any bicategorical adjunction `L ⊣ R` in
     `SSet.QCat` induces a bicategorical equivalence `qcatComma L ≃ qcatCocomma R` commuting
     strictly with the two projections.
   - Proves `hasMonoPushoutLimitGluing_of_pullbacks`, `hasMonoPushoutColimitGluing_of_pushouts`,
     `hasMonoPushoutLimitGluing_of_cornerExtensions`,
     `hasMonoPushoutColimitGluing_of_cornerExtensions`, and
     `hasFiniteInfinityBicompleteness_of_cornerExtensions` for any quasicategory `Q : SSet.QCat`,
     unconditionally discharging the `HasMonoPushoutLimitGluing` and
     `HasMonoPushoutColimitGluing` obligations of `DirectDGDiagramLocalizationInput`.
2. **Section 2 (Pointwise Edge Markings & Diagram-Level Localization Descent)**:
   - Defines `pointwiseEdgeMarking K W` on `(ihom K).obj A` and shows `functorQCatPostcomp K ell`
     inverts `pointwiseEdgeMarking K W` whenever `ell` inverts `W`.
   - Descends `pullbackExtension` and `pushoutExtension` along `functorQCatPostcomp` whenever the
     corner postcomposition maps satisfy `MappingQuasicategoryLocalizationProperty` and the
     direct-DG extensions preserve pointwise weak equivalences.
3. **Section 3 (Bicartesian Square Recognition Transfer & Assembled Stability Transfer)**:
   - Unconditionally derives `pullbackExtension_isPushout` and `pushoutExtension_isPullback`
     from `StableSquareCalculus directDGHomotopyCoherentNerveQCat`, the descent 2-isomorphisms,
     and essential surjectivity of corner postcomposition.
   - Exports the narrowed stability transfer theorem
     `directDGEquivalenceForcing_stableSquareCalculus_of_diagramLocalization`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

/-! ## Section 1: Arrow-quasicategory 2-cell bridge and `qcatAdjunction_to_commaCocommaEquiv` -/

section ArrowTwoCellBridge

universe u

attribute [local instance] SSet.QCat.bicategory

local instance arrowBridgeHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Convert a 1-morphism `a : Z ⟶ qcatArrow W` into a 1-simplex of `(ihom Z.obj).obj W.obj`. -/
def qcatArrowToEdgeSimplex {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    ((ihom Z.obj).obj W.obj) _⦋1⦌ :=
  SSet.yonedaEquiv
    (MonoidalClosed.curry ((β_ Z.obj (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry a.hom))

/-- Convert a 1-simplex of `(ihom Z.obj).obj W.obj` into a 1-morphism `Z ⟶ qcatArrow W`. -/
def qcatArrowOfEdgeSimplex {Z W : SSet.QCat.{u}}
    (e : ((ihom Z.obj).obj W.obj) _⦋1⦌) : Z ⟶ qcatArrow W :=
  ObjectProperty.homMk
    (MonoidalClosed.curry
      ((β_ (Δ[1] : SSet.{u}) Z.obj).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)))

@[simp]
theorem qcatArrowToEdgeSimplex_ofEdgeSimplex {Z W : SSet.QCat.{u}}
    (e : ((ihom Z.obj).obj W.obj) _⦋1⦌) :
    qcatArrowToEdgeSimplex (qcatArrowOfEdgeSimplex e) = e := by
  unfold qcatArrowToEdgeSimplex qcatArrowOfEdgeSimplex
  change SSet.yonedaEquiv
      (MonoidalClosed.curry
        ((β_ Z.obj (Δ[1] : SSet.{u})).hom ≫
          MonoidalClosed.uncurry
            (MonoidalClosed.curry
              ((β_ (Δ[1] : SSet.{u}) Z.obj).hom ≫
                MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e))))) = e
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

@[simp]
theorem qcatArrowOfEdgeSimplex_toEdgeSimplex {Z W : SSet.QCat.{u}}
    (a : Z ⟶ qcatArrow W) :
    qcatArrowOfEdgeSimplex (qcatArrowToEdgeSimplex a) = a := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  unfold qcatArrowOfEdgeSimplex qcatArrowToEdgeSimplex
  change MonoidalClosed.curry
      ((β_ (Δ[1] : SSet.{u}) Z.obj).hom ≫
        MonoidalClosed.uncurry
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            (MonoidalClosed.curry ((β_ Z.obj (Δ[1] : SSet.{u})).hom ≫
              MonoidalClosed.uncurry a.hom))))) = a.hom
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp, MonoidalClosed.curry_uncurry]

private lemma standardIntervalZero_eq_delta1 :
    EnrichedMappingCylinder.standardIntervalZero.{u} =
      (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        SSet.stdSimplex.δ (1 : Fin 2) := by
  apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
  apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private lemma standardIntervalOne_eq_delta0 :
    EnrichedMappingCylinder.standardIntervalOne.{u} =
      (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        SSet.stdSimplex.δ (0 : Fin 2) := by
  apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
  apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

/-- The source vertex (`δ 1`) of `qcatArrowToEdgeSimplex a` is the vertex corresponding to
`a ≫ qcatArrowDom W`. -/
theorem qcatArrowToEdgeSimplex_src {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    ((ihom Z.obj).obj W.obj).δ (1 : Fin 2) (qcatArrowToEdgeSimplex a) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a ≫ qcatArrowDom W).hom) := by
  apply (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  have hL : (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).symm
        (((ihom Z.obj).obj W.obj).δ (1 : Fin 2) (qcatArrowToEdgeSimplex a)) =
      (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a) := by
    apply (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).injective
    rw [Equiv.apply_symm_apply]
    change ((ihom Z.obj).obj W.obj).δ (1 : Fin 2) (qcatArrowToEdgeSimplex a) =
      (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a)).app (op ⦋0⦌)
        ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit))
    have harg : (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
        ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [harg, SSet.yonedaEquiv_symm_app]; rfl
  rw [hL, ← Category.assoc, ← standardIntervalZero_eq_delta1]
  unfold qcatArrowToEdgeSimplex
  rw [Equiv.symm_apply_apply]
  let a' : Z.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj W.obj := a.hom
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (Z.obj ◁ EnrichedMappingCylinder.standardIntervalZero.{u}) ≫
      (β_ Z.obj (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry a' =
    MonoidalClosed.uncurry
      (MonoidalClosed.curry ((ρ_ Z.obj).hom ≫
        (a' ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app W.obj ≫
          (functorQCatUnitIso W).hom.hom)))
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_right]
  have hunit : (functorQCatUnitIso W).hom.hom =
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom := rfl
  rw [hunit]
  have hu : MonoidalClosed.uncurry
      (a' ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app W.obj) =
      (EnrichedMappingCylinder.standardIntervalZero.{u} ▷ Z.obj) ≫ MonoidalClosed.uncurry a' := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq]
  have hself : ∀ (g : Z.obj ⟶ (ihom (𝟙_ SSet.{u})).obj W.obj),
      (ρ_ Z.obj).hom ≫ g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom =
      (β_ Z.obj (𝟙_ SSet.{u})).hom ≫ MonoidalClosed.uncurry g := by
    intro g
    have h1 : g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom =
        (λ_ Z.obj).inv ≫ MonoidalClosed.uncurry g := by
      ext U x
      change ((g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom).app U x) =
        (MonoidalClosed.uncurry g).app U (PUnit.unit, x)
      rfl
    rw [h1, ← Category.assoc]
    congr 1
  rw [← Category.assoc a', hself, hu, Category.assoc]

/-- The target vertex (`δ 0`) of `qcatArrowToEdgeSimplex a` is the vertex corresponding to
`a ≫ qcatArrowCod W`. -/
theorem qcatArrowToEdgeSimplex_tgt {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    ((ihom Z.obj).obj W.obj).δ (0 : Fin 2) (qcatArrowToEdgeSimplex a) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a ≫ qcatArrowCod W).hom) := by
  apply (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  have hL : (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).symm
        (((ihom Z.obj).obj W.obj).δ (0 : Fin 2) (qcatArrowToEdgeSimplex a)) =
      (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a) := by
    apply (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)).injective
    rw [Equiv.apply_symm_apply]
    change ((ihom Z.obj).obj W.obj).δ (0 : Fin 2) (qcatArrowToEdgeSimplex a) =
      (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a)).app (op ⦋0⦌)
        ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit))
    have harg : (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
        ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [harg, SSet.yonedaEquiv_symm_app]; rfl
  rw [hL, ← Category.assoc, ← standardIntervalOne_eq_delta0]
  unfold qcatArrowToEdgeSimplex
  rw [Equiv.symm_apply_apply]
  let a' : Z.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj W.obj := a.hom
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (Z.obj ◁ EnrichedMappingCylinder.standardIntervalOne.{u}) ≫
      (β_ Z.obj (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry a' =
    MonoidalClosed.uncurry
      (MonoidalClosed.curry ((ρ_ Z.obj).hom ≫
        (a' ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app W.obj ≫
          (functorQCatUnitIso W).hom.hom)))
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_right]
  have hunit : (functorQCatUnitIso W).hom.hom =
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom := rfl
  rw [hunit]
  have hu : MonoidalClosed.uncurry
      (a' ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app W.obj) =
      (EnrichedMappingCylinder.standardIntervalOne.{u} ▷ Z.obj) ≫ MonoidalClosed.uncurry a' := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq]
  have hself : ∀ (g : Z.obj ⟶ (ihom (𝟙_ SSet.{u})).obj W.obj),
      (ρ_ Z.obj).hom ≫ g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom =
      (β_ Z.obj (𝟙_ SSet.{u})).hom ≫ MonoidalClosed.uncurry g := by
    intro g
    have h1 : g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom =
        (λ_ Z.obj).inv ≫ MonoidalClosed.uncurry g := by
      ext U x
      change ((g ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom).app U x) =
        (MonoidalClosed.uncurry g).app U (PUnit.unit, x)
      rfl
    rw [h1, ← Category.assoc]
    congr 1
  rw [← Category.assoc a', hself, hu, Category.assoc]

/-- The `SSet.Edge` in `(ihom Z.obj).obj W.obj` associated to `a : Z ⟶ qcatArrow W`. -/
def qcatArrowToEdge {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    SSet.Edge
      (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a ≫ qcatArrowDom W).hom))
      (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a ≫ qcatArrowCod W).hom)) where
  edge := qcatArrowToEdgeSimplex a
  src_eq := qcatArrowToEdgeSimplex_src a
  tgt_eq := qcatArrowToEdgeSimplex_tgt a

/-- The `2`-cell `(a ≫ qcatArrowDom W) ⟶ (a ≫ qcatArrowCod W)` in `SSet.QCat` represented by
a 1-morphism `a : Z ⟶ qcatArrow W`. -/
def twoCellOfQCatArrow {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    (a ≫ qcatArrowDom W) ⟶ (a ≫ qcatArrowCod W) :=
  CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass (qcatArrowToEdge a))

/-- Lift any `2`-cell `α : f ⟶ g` in `SSet.QCat` to a 1-morphism `Z ⟶ qcatArrow W` with
strict domain `f`, strict codomain `g`, and represented `2`-cell equal to `α`. -/
theorem exists_qcatArrow_of_twoCell {Z W : SSet.QCat.{u}} {f g : Z ⟶ W} (α : f ⟶ g) :
    ∃ a : Z ⟶ qcatArrow W,
      ∃ (hdom : a ≫ qcatArrowDom W = f) (hcod : a ≫ qcatArrowCod W = g),
        eqToHom hdom.symm ≫ twoCellOfQCatArrow a ≫ eqToHom hcod = α := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj ((ihom Z.obj).obj W.obj))
    (CategoryTheory.CatEnrichedOrdinary.Hom.base α)
  let a : Z ⟶ qcatArrow W := qcatArrowOfEdgeSimplex e.edge
  have hdom_v :
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a ≫ qcatArrowDom W).hom) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' f.hom) := by
    rw [← qcatArrowToEdgeSimplex_src a, qcatArrowToEdgeSimplex_ofEdgeSimplex]
    exact e.src_eq
  have hcod_v :
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a ≫ qcatArrowCod W).hom) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' g.hom) := by
    rw [← qcatArrowToEdgeSimplex_tgt a, qcatArrowToEdgeSimplex_ofEdgeSimplex]
    exact e.tgt_eq
  have hdom : a ≫ qcatArrowDom W = f := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact MonoidalClosed.curry'_injective ((SSet.unitHomEquiv _).injective hdom_v)
  have hcod : a ≫ qcatArrowCod W = g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact MonoidalClosed.curry'_injective ((SSet.unitHomEquiv _).injective hcod_v)
  refine ⟨a, hdom, hcod, ?_⟩
  rcases α with ⟨αbase⟩
  apply congrArg CategoryTheory.CatEnrichedOrdinary.Hom.mk
  apply eq_of_heq
  have h1 : ∀ {f₁ g₁ : Z ⟶ W} (h₁ : a ≫ qcatArrowDom W = f₁) (h₂ : a ≫ qcatArrowCod W = g₁),
      HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
        (eqToHom h₁.symm ≫ twoCellOfQCatArrow a ≫ eqToHom h₂))
        (edgeHomotopyClass (qcatArrowToEdge a)) := by
    rintro _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  refine (h1 hdom hcod).trans ?_
  have h2 : HEq (edgeHomotopyClass (qcatArrowToEdge a)) (SSet.Truncated.HomotopyCategory.homMk e) := by
    let eS : SSet.Edge
        (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' f.hom))
        (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' g.hom)) :=
      { edge := e.edge, src_eq := e.src_eq, tgt_eq := e.tgt_eq }
    have hcast : qcatArrowToEdge a =
        SSet.Edge.castEndpoints hdom_v hcod_v eS := by
      ext
      rw [SSet.Edge.castEndpoints_edge]
      exact qcatArrowToEdgeSimplex_ofEdgeSimplex e.edge
    rw [hcast]
    exact edgeHomotopyClass_castEndpoints_heq hdom_v hcod_v eS
  exact h2.trans (heq_of_eq he)

/-- Naturality of `qcatArrowToEdgeSimplex` under precomposition `h : Z' ⟶ Z`. -/
theorem qcatArrowToEdgeSimplex_comp_left {Z' Z W : SSet.QCat.{u}}
    (h : Z' ⟶ Z) (a : Z ⟶ qcatArrow W) :
    qcatArrowToEdgeSimplex (h ≫ a) =
      (internalHomPrecomp h.hom W.obj).app (op ⦋1⦌) (qcatArrowToEdgeSimplex a) := by
  unfold qcatArrowToEdgeSimplex
  rw [← SSet.yonedaEquiv_comp]
  congr 1

/-- Naturality of `qcatArrowToEdgeSimplex` under postcomposition `k : W ⟶ W'`. -/
theorem qcatArrowToEdgeSimplex_comp_right {Z W W' : SSet.QCat.{u}}
    (a : Z ⟶ qcatArrow W) (k : W ⟶ W') :
    qcatArrowToEdgeSimplex (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) =
      ((ihom Z.obj).map k.hom).app (op ⦋1⦌) (qcatArrowToEdgeSimplex a) := by
  unfold qcatArrowToEdgeSimplex
  rw [← SSet.yonedaEquiv_comp]
  congr 1

/-- `twoCellOfQCatArrow` respects left whiskering `h ◁ -`. -/
theorem twoCellOfQCatArrow_comp_left {Z' Z W : SSet.QCat.{u}}
    (h : Z' ⟶ Z) (a : Z ⟶ qcatArrow W) :
    twoCellOfQCatArrow (h ≫ a) =
      (α_ h a (qcatArrowDom W)).hom ≫ (h ◁ twoCellOfQCatArrow a) ≫
        (α_ h a (qcatArrowCod W)).inv := by
  apply congrArg CategoryTheory.CatEnrichedOrdinary.Hom.mk
  apply eq_of_heq
  have hL : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      ((α_ h a (qcatArrowDom W)).hom ≫ (h ◁ twoCellOfQCatArrow a) ≫
        (α_ h a (qcatArrowCod W)).inv))
      (CategoryTheory.CatEnrichedOrdinary.Hom.base (h ◁ twoCellOfQCatArrow a)) := by
    have hα1 : (α_ h a (qcatArrowDom W)).hom = eqToHom (Category.assoc h a (qcatArrowDom W)) := rfl
    have hα2 : (α_ h a (qcatArrowCod W)).inv = eqToHom (Category.assoc h a (qcatArrowCod W)).symm := rfl
    rw [hα1, hα2]
    have haux : ∀ {p₁ p₂ q₁ q₂ : Z' ⟶ W} (hp : p₁ = p₂) (hq : q₁ = q₂) (θ : p₂ ⟶ q₁),
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom hp ≫ θ ≫ eqToHom hq))
          (CategoryTheory.CatEnrichedOrdinary.Hom.base θ) := by
      rintro _ _ _ _ rfl rfl θ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    exact haux _ _ _
  have hW := qcat_base_whiskerLeft_heq h (twoCellOfQCatArrow a)
  have hM := edgeHomotopyClass_map_heq (qcatArrowToEdge a) (internalHomPrecomp h.hom W.obj)
  have hE : qcatArrowToEdge (h ≫ a) =
      SSet.Edge.castEndpoints (by rfl) (by rfl)
        ((qcatArrowToEdge a).map (internalHomPrecomp h.hom W.obj)) := by
    ext
    rw [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge]
    exact qcatArrowToEdgeSimplex_comp_left h a
  have hC : HEq (edgeHomotopyClass (qcatArrowToEdge (h ≫ a)))
      (edgeHomotopyClass ((qcatArrowToEdge a).map (internalHomPrecomp h.hom W.obj))) := by
    rw [hE]
    exact edgeHomotopyClass_castEndpoints_heq _ _ _
  exact hC.trans (hM.symm.trans (hW.symm.trans hL.symm))

/-- `twoCellOfQCatArrow` respects right whiskering `- ▷ k`. -/
theorem twoCellOfQCatArrow_comp_right {Z W W' : SSet.QCat.{u}}
    (a : Z ⟶ qcatArrow W) (k : W ⟶ W') :
    let hdom : (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) ≫ qcatArrowDom W' =
        (a ≫ qcatArrowDom W) ≫ k := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change (a.hom ≫ (ihom (Δ[1] : SSet.{u})).map k.hom) ≫
          ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app W'.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W'.obj)).hom) =
        (a.hom ≫ ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app W.obj ≫
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom)) ≫ k.hom
      simp only [Category.assoc]
      rw [← Category.assoc ((ihom (Δ[1] : SSet.{u})).map k.hom),
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).naturality k.hom,
        Category.assoc]
      have hnat : (ihom (𝟙_ SSet.{u})).map k.hom ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W'.obj)).hom =
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom ≫ k.hom := by
        ext U x; rfl
      rw [hnat]
    let hcod : (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) ≫ qcatArrowCod W' =
        (a ≫ qcatArrowCod W) ≫ k := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change (a.hom ≫ (ihom (Δ[1] : SSet.{u})).map k.hom) ≫
          ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app W'.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W'.obj)).hom) =
        (a.hom ≫ ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app W.obj ≫
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom)) ≫ k.hom
      simp only [Category.assoc]
      rw [← Category.assoc ((ihom (Δ[1] : SSet.{u})).map k.hom),
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).naturality k.hom,
        Category.assoc]
      have hnat : (ihom (𝟙_ SSet.{u})).map k.hom ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W'.obj)).hom =
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := W.obj)).hom ≫ k.hom := by
        ext U x; rfl
      rw [hnat]
    eqToHom hdom.symm ≫
      twoCellOfQCatArrow (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) ≫
      eqToHom hcod = twoCellOfQCatArrow a ▷ k := by
  intro hdom hcod
  apply congrArg CategoryTheory.CatEnrichedOrdinary.Hom.mk
  apply eq_of_heq
  have hL : ∀ {p₁ p₂ q₁ q₂ : Z ⟶ W'} (hp : p₁ = p₂) (hq : q₁ = q₂) (θ : p₂ ⟶ q₁),
      HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom hp ≫ θ ≫ eqToHom hq))
        (CategoryTheory.CatEnrichedOrdinary.Hom.base θ) := by
    rintro _ _ _ _ rfl rfl θ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  have hW := qcat_base_whiskerRight_heq (twoCellOfQCatArrow a) k
  have hM := edgeHomotopyClass_map_heq (qcatArrowToEdge a) ((ihom Z.obj).map k.hom)
  have hsrc : SSet.unitHomEquiv ((ihom Z.obj).obj W'.obj)
        (MonoidalClosed.curry' ((a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) ≫
          qcatArrowDom W').hom) =
      ((ihom Z.obj).map k.hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a ≫ qcatArrowDom W).hom)) := by
    rw [hdom]; rfl
  have htgt : SSet.unitHomEquiv ((ihom Z.obj).obj W'.obj)
        (MonoidalClosed.curry' ((a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) ≫
          qcatArrowCod W').hom) =
      ((ihom Z.obj).map k.hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a ≫ qcatArrowCod W).hom)) := by
    rw [hcod]; rfl
  have hE : qcatArrowToEdge (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k) =
      SSet.Edge.castEndpoints hsrc htgt
        ((qcatArrowToEdge a).map ((ihom Z.obj).map k.hom)) := by
    ext
    rw [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge]
    exact qcatArrowToEdgeSimplex_comp_right a k
  have hC : HEq (edgeHomotopyClass (qcatArrowToEdge
        (a ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k)))
      (edgeHomotopyClass ((qcatArrowToEdge a).map ((ihom Z.obj).map k.hom))) := by
    rw [hE]
    exact edgeHomotopyClass_castEndpoints_heq hsrc htgt _
  refine (hL hdom.symm hcod _).trans ?_
  exact hC.trans (hM.symm.trans hW.symm)

/-- Compose two arrow-valued morphisms `a, b : Z ⟶ qcatArrow W` with `a ≫ cod = b ≫ dom`
via inner horn filling in `(ihom Z.obj).obj W.obj`. -/
def qcatArrowComp {Z W : SSet.QCat.{u}} (a b : Z ⟶ qcatArrow W)
    (hab : a ≫ qcatArrowCod W = b ≫ qcatArrowDom W) : Z ⟶ qcatArrow W :=
  Classical.choose (exists_qcatArrow_of_twoCell
    (twoCellOfQCatArrow a ≫ eqToHom hab ≫ twoCellOfQCatArrow b))

theorem qcatArrowComp_dom {Z W : SSet.QCat.{u}} (a b : Z ⟶ qcatArrow W)
    (hab : a ≫ qcatArrowCod W = b ≫ qcatArrowDom W) :
    qcatArrowComp a b hab ≫ qcatArrowDom W = a ≫ qcatArrowDom W :=
  (Classical.choose_spec (exists_qcatArrow_of_twoCell
    (twoCellOfQCatArrow a ≫ eqToHom hab ≫ twoCellOfQCatArrow b))).1

theorem qcatArrowComp_cod {Z W : SSet.QCat.{u}} (a b : Z ⟶ qcatArrow W)
    (hab : a ≫ qcatArrowCod W = b ≫ qcatArrowDom W) :
    qcatArrowComp a b hab ≫ qcatArrowCod W = b ≫ qcatArrowCod W :=
  (Classical.choose_spec (exists_qcatArrow_of_twoCell
    (twoCellOfQCatArrow a ≫ eqToHom hab ≫ twoCellOfQCatArrow b))).2.1

/-- `twoCellOfQCatArrow` sends `qcatArrowComp a b hab` to vertical composition of 2-cells. -/
theorem twoCellOfQCatArrow_comp {Z W : SSet.QCat.{u}} (a b : Z ⟶ qcatArrow W)
    (hab : a ≫ qcatArrowCod W = b ≫ qcatArrowDom W) :
    eqToHom (qcatArrowComp_dom a b hab).symm ≫
      twoCellOfQCatArrow (qcatArrowComp a b hab) ≫
      eqToHom (qcatArrowComp_cod a b hab) =
      twoCellOfQCatArrow a ≫ eqToHom hab ≫ twoCellOfQCatArrow b :=
  (Classical.choose_spec (exists_qcatArrow_of_twoCell
    (twoCellOfQCatArrow a ≫ eqToHom hab ≫ twoCellOfQCatArrow b))).2.2

/-- Monotone collapse `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0, 0) ↦ 0`, `(1, 0) ↦ 0`,
`(0, 1) ↦ 1`, `(1, 1) ↦ 2`. Pulling a 2-simplex `σ` with `d₂ σ = e₁`, `d₁ σ = e₂`, `d₀ σ = id`
back along this map yields a relative homotopy from `e₁` to `e₂` that is constant on both
endpoints. -/
def squareToTriangleRelHomotopy :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then (0 : Fin 3)
            else if (SSet.stdSimplex.objEquiv p.1).toOrderHom a = 0 then (1 : Fin 3)
            else (2 : Fin 3),
         fun a b hab ↦ by
          have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          dsimp only
          generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom a = i₁ at h1 ⊢
          generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom b = i₂ at h1 ⊢
          generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom a = j₁ at h2 ⊢
          generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom b = j₂ at h2 ⊢
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
            simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceLE, Fin.reduceEq,
              ite_true, ite_false, le_refl]⟩)
  naturality U V f := by
    ext p
    apply SSet.stdSimplex.ext
    intro a
    rfl

/-- Evaluation of `squareToTriangleRelHomotopy` at `(0, j)`. -/
private lemma squareToTriangleRelHomotopy_app_zero_left
    (U : SimplexCategoryᵒᵖ) (j : (Δ[1] : SSet.{u}).obj U) :
    squareToTriangleRelHomotopy.{u}.app U
        ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), j) =
      (SSet.stdSimplex.δ (2 : Fin 3)).app U j := by
  apply SSet.stdSimplex.ext; intro k
  change (if (SSet.stdSimplex.objEquiv j).toOrderHom k = 0 then (0 : Fin 3)
    else if (0 : Fin 2) = 0 then 1 else 2) =
    (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv j).toOrderHom k)
  generalize (SSet.stdSimplex.objEquiv j).toOrderHom k = t
  fin_cases t <;> rfl

/-- Evaluation of `squareToTriangleRelHomotopy` at `(1, j)`. -/
private lemma squareToTriangleRelHomotopy_app_one_left
    (U : SimplexCategoryᵒᵖ) (j : (Δ[1] : SSet.{u}).obj U) :
    squareToTriangleRelHomotopy.{u}.app U
        ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), j) =
      (SSet.stdSimplex.δ (1 : Fin 3)).app U j := by
  apply SSet.stdSimplex.ext; intro k
  change (if (SSet.stdSimplex.objEquiv j).toOrderHom k = 0 then (0 : Fin 3)
    else if (1 : Fin 2) = 0 then 1 else 2) =
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv j).toOrderHom k)
  generalize (SSet.stdSimplex.objEquiv j).toOrderHom k = t
  fin_cases t <;> rfl

/-- Evaluation of `squareToTriangleRelHomotopy` at `(i, 0)`. -/
private lemma squareToTriangleRelHomotopy_app_zero_right
    (U : SimplexCategoryᵒᵖ) (i : (Δ[1] : SSet.{u}).obj U) :
    squareToTriangleRelHomotopy.{u}.app U
        (i, (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)) =
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.stdSimplex.δ (2 : Fin 3)).app U i := by
  apply SSet.stdSimplex.ext; intro k; rfl

/-- Evaluation of `squareToTriangleRelHomotopy` at `(i, 1)`. -/
private lemma squareToTriangleRelHomotopy_app_one_right
    (U : SimplexCategoryᵒᵖ) (i : (Δ[1] : SSet.{u}).obj U) :
    squareToTriangleRelHomotopy.{u}.app U
        (i, (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)) =
      (SSet.stdSimplex.δ (0 : Fin 3)).app U i := by
  apply SSet.stdSimplex.ext; intro k
  change (if (1 : Fin 2) = 0 then (0 : Fin 3)
    else if (SSet.stdSimplex.objEquiv i).toOrderHom k = 0 then 1 else 2) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv i).toOrderHom k)
  generalize (SSet.stdSimplex.objEquiv i).toOrderHom k = t
  fin_cases t <;> rfl

/-- Curried map `Δ[1] ⟶ Fun(Z, qcatArrow W)` built from a 2-simplex
`σMap : Δ[2] ⟶ Fun(Z, W)` via `squareToTriangleRelHomotopy`. -/
private noncomputable def relHomotopyArrowMap {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj) :
    (Δ[1] : SSet.{u}) ⟶ (ihom Z.obj).obj (qcatArrow W).obj :=
  MonoidalClosed.curry (MonoidalClosed.curry
    (((Δ[1] : SSet.{u}) ◁ (β_ Z.obj (Δ[1] : SSet.{u})).hom) ≫
      (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) Z.obj).inv ≫
      (β_ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) Z.obj).hom ≫
      MonoidalClosed.uncurry
        ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
          squareToTriangleRelHomotopy.{u} ≫ σMap)))

private lemma relHomotopyArrowMap_eval {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (U : SimplexCategoryᵒᵖ) (j : (Δ[1] : SSet.{u}).obj U)
    (z : Z.obj.obj U) (i : (Δ[1] : SSet.{u}).obj U) :
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowMap σMap))).app U (j, (z, i)) =
      (MonoidalClosed.uncurry σMap).app U
        (z, squareToTriangleRelHomotopy.{u}.app U (i, j)) := by
  dsimp only [relHomotopyArrowMap]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  change (MonoidalClosed.uncurry
    ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ squareToTriangleRelHomotopy.{u} ≫ σMap)).app U
      (z, (j, i)) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma unitHomEquiv_symm_face_eq {Y : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ Y) (m : Fin 2) :
    (SSet.unitHomEquiv Y).symm (Y.δ m (SSet.yonedaEquiv f)) =
      (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫ SSet.stdSimplex.δ m ≫ f := by
  apply (SSet.unitHomEquiv Y).injective
  rw [Equiv.apply_symm_apply]
  change Y.δ m (SSet.yonedaEquiv f) =
    f.app (op ⦋0⦌) ((SSet.stdSimplex.δ m).app (op ⦋0⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit))
  have harg : (SSet.stdSimplex.δ m).app (op ⦋0⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ m) := by
    apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
  rw [harg]
  exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ m).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm

private lemma relHomotopyArrowMap_src {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (a₁ : Z ⟶ qcatArrow W)
    (hd2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σMap =
      SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₁)) :
    ((ihom Z.obj).obj (qcatArrow W).obj).δ (1 : Fin 2)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₁.hom) := by
  apply (SSet.unitHomEquiv _).symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨j, ⟨z, ⟨⟩⟩⟩
  have hL : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
      ((SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)).symm
        (((ihom Z.obj).obj (qcatArrow W).obj).δ (1 : Fin 2)
          (SSet.yonedaEquiv (relHomotopyArrowMap σMap)))))).app U (j, (z, PUnit.unit)) =
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowMap σMap))).app U
        (j, (z, (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U))) := by
    rw [unitHomEquiv_symm_face_eq (relHomotopyArrowMap σMap) (1 : Fin 2),
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    rfl
  rw [hL, relHomotopyArrowMap_eval, squareToTriangleRelHomotopy_app_zero_left]
  have hstep : (MonoidalClosed.uncurry σMap).app U (z, (SSet.stdSimplex.δ (2 : Fin 3)).app U j) =
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₁))).app U (z, j) := by
    have h' := congrArg MonoidalClosed.uncurry hd2
    rw [MonoidalClosed.uncurry_natural_left] at h'
    exact congrArg (fun f : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj => f.app U (z, j)) h'
  refine hstep.trans ?_
  unfold qcatArrowToEdgeSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rfl

private lemma relHomotopyArrowMap_tgt {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (a₂ : Z ⟶ qcatArrow W)
    (hd1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σMap =
      SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₂)) :
    ((ihom Z.obj).obj (qcatArrow W).obj).δ (0 : Fin 2)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₂.hom) := by
  apply (SSet.unitHomEquiv _).symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨j, ⟨z, ⟨⟩⟩⟩
  have hL : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
      ((SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)).symm
        (((ihom Z.obj).obj (qcatArrow W).obj).δ (0 : Fin 2)
          (SSet.yonedaEquiv (relHomotopyArrowMap σMap)))))).app U (j, (z, PUnit.unit)) =
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowMap σMap))).app U
        (j, (z, (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U))) := by
    rw [unitHomEquiv_symm_face_eq (relHomotopyArrowMap σMap) (0 : Fin 2),
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    rfl
  rw [hL, relHomotopyArrowMap_eval, squareToTriangleRelHomotopy_app_one_left]
  have hstep : (MonoidalClosed.uncurry σMap).app U (z, (SSet.stdSimplex.δ (1 : Fin 3)).app U j) =
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₂))).app U (z, j) := by
    have h' := congrArg MonoidalClosed.uncurry hd1
    rw [MonoidalClosed.uncurry_natural_left] at h'
    exact congrArg (fun f : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj => f.app U (z, j)) h'
  refine hstep.trans ?_
  unfold qcatArrowToEdgeSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rfl

private lemma relHomotopyArrowMap_dom {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (a₁ : Z ⟶ qcatArrow W)
    (hconst : (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.stdSimplex.δ (2 : Fin 3)) ≫ σMap =
      SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).edge) :
    ((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, i⟩
  have hL : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap))))).app U (z, i) =
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowMap σMap))).app U
        ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), (z, i)) := by
    have hcomp : SSet.yonedaEquiv.symm (((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (relHomotopyArrowMap σMap))) =
        relHomotopyArrowMap σMap ≫ (ihom Z.obj).map (qcatArrowDom W).hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rw [hcomp, MonoidalClosed.uncurry_natural_right]
    rfl
  rw [hL, relHomotopyArrowMap_eval, squareToTriangleRelHomotopy_app_zero_right]
  have h' := congrArg MonoidalClosed.uncurry hconst
  rw [MonoidalClosed.uncurry_natural_left] at h'
  exact congrArg (fun f : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj => f.app U (z, i)) h'

private lemma relHomotopyArrowMap_cod {Z W : SSet.QCat.{u}}
    (σMap : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (a₁ : Z ⟶ qcatArrow W)
    (hd0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σMap =
      SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge) :
    ((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, i⟩
  have hL : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌)
        (SSet.yonedaEquiv (relHomotopyArrowMap σMap))))).app U (z, i) =
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowMap σMap))).app U
        ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), (z, i)) := by
    have hcomp : SSet.yonedaEquiv.symm (((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (relHomotopyArrowMap σMap))) =
        relHomotopyArrowMap σMap ≫ (ihom Z.obj).map (qcatArrowCod W).hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rw [hcomp, MonoidalClosed.uncurry_natural_right]
    rfl
  rw [hL, relHomotopyArrowMap_eval, squareToTriangleRelHomotopy_app_one_right]
  have h' := congrArg MonoidalClosed.uncurry hd0
  rw [MonoidalClosed.uncurry_natural_left] at h'
  exact congrArg (fun f : Z.obj ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj => f.app U (z, i)) h'

private lemma castEndpoints_edge {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

private lemma stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) := by
  apply SSet.quasicategory_of_filler
  intro n i σ h0 hn
  have h0ne : i ≠ 0 := ne_of_gt h0
  have hnne : i ≠ Fin.last (n + 2) := ne_of_lt hn
  have hmem_pt : ∀ a : Fin (n + 3),
      SSet.stdSimplex.const (n + 2) a (op ⦋0⦌) ∈ (SSet.horn.{u} (n + 2) i).obj (op ⦋0⦌) := by
    intro a
    rw [SSet.mem_horn_iff_notMem_range]
    by_cases ha : a = 0
    · refine ⟨Fin.last (n + 2), hnne.symm, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : a = Fin.last (n + 2) := by simpa [SSet.stdSimplex.const] using hx
      rw [ha] at hx'
      have : (0 : ℕ) = n + 2 := congrArg Fin.val hx'
      omega
    · refine ⟨0, h0ne.symm, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : a = 0 := by simpa [SSet.stdSimplex.const] using hx
      exact ha hx'
  let v : Fin (n + 3) → Fin (d + 1) := fun a ↦
    (SSet.stdSimplex.objEquiv
      (σ.app (op ⦋0⦌) ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩)).toOrderHom 0
  have hpair : ∀ (a b : Fin (n + 3)), a ≤ b →
      (∃ j : Fin (n + 3), j ≠ i ∧ j ≠ a ∧ j ≠ b) → v a ≤ v b := by
    intro a b hab ⟨j, hji, hja, hjb⟩
    let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨![a, b], by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all⟩)
    have he : e ∈ (SSet.horn.{u} (n + 2) i).obj (op ⦋1⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hji, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : (![a, b] : Fin 2 → Fin (n + 3)) x = j := by exact hx
      fin_cases x
      · exact hja hx'.symm
      · exact hjb hx'.symm
    let ye := (SSet.stdSimplex.objEquiv (σ.app (op ⦋1⦌) ⟨e, he⟩)).toOrderHom
    have h0_eq : ye 0 = v a := by
      have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (⟨e, he⟩ : (SSet.horn.{u} (n + 2) i : SSet.{u}) _⦋1⦌)
      have hsub : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ⟨e, he⟩ = ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩ := by
        apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [hsub] at hnat
      have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hnat
      exact h2.symm
    have h1_eq : ye 1 = v b := by
      have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (⟨e, he⟩ : (SSet.horn.{u} (n + 2) i : SSet.{u}) _⦋1⦌)
      have hsub : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          ⟨e, he⟩ = ⟨SSet.stdSimplex.const (n + 2) b (op ⦋0⦌), hmem_pt b⟩ := by
        apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [hsub] at hnat
      have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hnat
      exact h2.symm
    rw [← h0_eq, ← h1_eq]
    exact ye.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hv_mono : Monotone v := by
    intro a b hab
    by_cases h0a : a ≠ 0 ∧ b ≠ 0
    · exact hpair a b hab ⟨0, h0ne.symm, h0a.1.symm, h0a.2.symm⟩
    · by_cases hnb : a ≠ Fin.last (n + 2) ∧ b ≠ Fin.last (n + 2)
      · exact hpair a b hab ⟨Fin.last (n + 2), hnne.symm, hnb.1.symm, hnb.2.symm⟩
      · have ha0 : a = 0 := by
          by_contra h
          have hb0 : b = 0 := by tauto
          subst hb0; exact h (Fin.le_zero_iff.mp hab)
        have hbn : b = Fin.last (n + 2) := by
          by_contra h
          have han : a = Fin.last (n + 2) := by tauto
          rw [ha0] at han
          have : (0 : ℕ) = n + 2 := congrArg Fin.val han
          omega
        subst ha0; subst hbn
        have h1 : v 0 ≤ v i :=
          hpair 0 i (Fin.zero_le i)
            ⟨Fin.last (n + 2), hnne.symm, by intro h; have := congrArg Fin.val h; omega, hnne.symm⟩
        have h2 : v i ≤ v (Fin.last (n + 2)) :=
          hpair i (Fin.last (n + 2)) (Fin.le_last i)
            ⟨0, h0ne.symm, h0ne.symm, by intro h; have := congrArg Fin.val h; omega⟩
        exact le_trans h1 h2
  refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨v, hv_mono⟩), ?_⟩
  intro j hj
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  let a : Fin (n + 3) := j.succAbove k
  have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op
    (SSet.horn.face i j hj)
  have hpt : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op)
      (SSet.horn.face i j hj) = ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩ := by
    apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
    ext z; fin_cases z; exact Fin.val_eq_of_eq (by rfl)
  have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) (hpt ▸ hnat)
  exact congrArg Fin.val h2

private lemma qcatArrow_edgeIsEquivalence_of_dom_cod
    {W : SSet.QCat.{u}} {x y : (qcatArrow W).obj _⦋0⦌}
    (e : SSet.Edge x y)
    (hdom : EdgeIsEquivalence (e.map (qcatArrowDom W).hom))
    (hcod : EdgeIsEquivalence (e.map (qcatArrowCod W).hom)) :
    EdgeIsEquivalence e := by
  let K1 : SSet.QCat.{u} := ⟨(Δ[1] : SSet.{u}), stdSimplex_quasicategory 1⟩
  let fx : K1 ⟶ W :=
    ⟨MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj W.obj)).symm x)⟩
  let fy : K1 ⟶ W :=
    ⟨MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj W.obj)).symm y)⟩
  have hx : SSet.unitHomEquiv ((ihom K1.obj).obj W.obj) (MonoidalClosed.curry' fx.hom) = x := by
    simp [fx, K1]
  have hy : SSet.unitHomEquiv ((ihom K1.obj).obj W.obj) (MonoidalClosed.curry' fy.hom) = y := by
    simp [fy, K1]
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom K1.obj).obj W.obj) (MonoidalClosed.curry' fx.hom))
      (SSet.unitHomEquiv ((ihom K1.obj).obj W.obj) (MonoidalClosed.curry' fy.hom)) :=
    SSet.Edge.castEndpoints hx hy e
  suffices he' : EdgeIsEquivalence e' by
    exact edgeIsEquivalence_of_edge_eq e e' (castEndpoints_edge hx hy e).symm he'
  rw [internalHomEdge_isEquivalence_iff_pointwise]
  intro v
  have hv : v = stdSimplex1Vertex0 ∨ v = stdSimplex1Vertex1 := by
    have h0 : (SSet.stdSimplex.objEquiv v).toOrderHom (0 : Fin 1) = 0 ∨
        (SSet.stdSimplex.objEquiv v).toOrderHom (0 : Fin 1) = 1 := by
      generalize (SSet.stdSimplex.objEquiv v).toOrderHom (0 : Fin 1) = t
      fin_cases t <;> simp
    rcases h0 with h0 | h0
    · left; apply SSet.stdSimplex.ext; intro k; fin_cases k; exact h0
    · right; apply SSet.stdSimplex.ext; intro k; fin_cases k; exact h0
  rcases hv with rfl | rfl
  · refine edgeIsEquivalence_of_edge_eq _ (e.map (qcatArrowDom W).hom) ?_ hdom
    change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) W.obj stdSimplex1Vertex0).app (op ⦋1⦌)) e'.edge =
      ((qcatArrowDom W).hom.app (op ⦋1⦌)) e.edge
    rw [castEndpoints_edge]
    rfl
  · refine edgeIsEquivalence_of_edge_eq _ (e.map (qcatArrowCod W).hom) ?_ hcod
    change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) W.obj stdSimplex1Vertex1).app (op ⦋1⦌)) e'.edge =
      ((qcatArrowCod W).hom.app (op ⦋1⦌)) e.edge
    rw [castEndpoints_edge]
    rfl

private lemma homMk_eq_homotopyCategory₂_of_homMk_eq
    {X : SSet.{u}} [SSet.Quasicategory X]
    {a b : SSet.OneTruncation₂ ((SSet.truncation 2).obj X)}
    {e₁ e₂ : a ⟶ b}
    (heq : SSet.Truncated.HomotopyCategory.homMk e₁ = SSet.Truncated.HomotopyCategory.homMk e₂) :
    SSet.Truncated.HomotopyCategory₂.homMk e₁ = SSet.Truncated.HomotopyCategory₂.homMk e₂ := by
  have hmap := congrArg (hoFunctorToHomotopyCategory₂ X).map heq
  have hmk : ∀ {x y : SSet.OneTruncation₂ ((SSet.truncation 2).obj X)} (e : x ⟶ y),
      (hoFunctorToHomotopyCategory₂ X).map (SSet.Truncated.HomotopyCategory.homMk e) =
        SSet.Truncated.HomotopyCategory₂.homMk e := fun e ↦ by
    simp [hoFunctorToHomotopyCategory₂, SSet.Truncated.HomotopyCategory.lift,
      SSet.Truncated.HomotopyCategory.homMk, SSet.Truncated.HomotopyCategory.quotientFunctor,
      Cat.FreeRefl.lift', Cat.FreeRefl.lift, Cat.FreeRefl.homMk,
      Cat.FreeRefl.quotientFunctor, CategoryTheory.Quotient.lift_map_functor_map]
  simpa [hmk] using hmap

private lemma internalHomEvaluationAtVertex_naturality
    {K X Y : SSet.{u}} (f : X ⟶ Y) (z : K _⦋0⦌) :
    internalHomEvaluationAtVertex K X z ≫ f =
      (ihom K).map f ≫ internalHomEvaluationAtVertex K Y z := by
  unfold internalHomEvaluationAtVertex
  rw [Category.assoc, Category.assoc]
  have hev : (ihom.ev K).app X ≫ f =
      (K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y := by
    simp
  rw [hev]
  have hcomm : (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj X)) ≫ (K ◁ (ihom K).map f) =
      ((𝟙_ SSet.{u}) ◁ (ihom K).map f) ≫ (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj Y)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.id_comp,
      ← MonoidalCategory.whisker_exchange, ← Category.assoc, Category.assoc]
    simp
  calc
    (λ_ ((ihom K).obj X)).inv ≫ (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj X)) ≫
        (K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y
      = (λ_ ((ihom K).obj X)).inv ≫ (((K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj X)) ≫
          (K ◁ (ihom K).map f)) ≫ (ihom.ev K).app Y) := by simp only [Category.assoc]
    _ = (λ_ ((ihom K).obj X)).inv ≫ (((𝟙_ SSet.{u}) ◁ (ihom K).map f) ≫
          (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj Y))) ≫ (ihom.ev K).app Y := by rw [hcomm]
    _ = ((λ_ ((ihom K).obj X)).inv ≫ ((𝟙_ SSet.{u}) ◁ (ihom K).map f)) ≫
          (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj Y)) ≫ (ihom.ev K).app Y := by simp only [Category.assoc]
    _ = (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv ≫
          (K.unitHomEquiv.symm z ⊗ₘ 𝟙 ((ihom K).obj Y)) ≫ (ihom.ev K).app Y := by
        rw [← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

private lemma stdSimplex_delta_comp_yonedaEquiv_symm {X : SSet.{u}}
    (s : X _⦋2⦌) (k : Fin 3) :
    SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm s =
      SSet.yonedaEquiv.symm (X.δ k s) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have harg : SSet.yonedaEquiv (SSet.stdSimplex.δ k) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k) := by
    apply SSet.stdSimplex.ext; intro j; rfl
  rw [harg, SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply]
  rfl

private lemma relHomotopyArrowEdge_isEquivalence
    {Z W : SSet.QCat.{u}} {a₁ a₂ : Z ⟶ qcatArrow W}
    (H : SSet.Edge
      (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₁.hom))
      (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₂.hom)))
    (hDom : ((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌) H.edge =
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).edge)
    (hCod : ((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌) H.edge =
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge) :
    EdgeIsEquivalence H := by
  rw [internalHomEdge_isEquivalence_iff_pointwise]
  intro z
  refine qcatArrow_edgeIsEquivalence_of_dom_cod (internalHomEdgeApp H z) ?_ ?_
  · refine edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).map
          (internalHomEvaluationAtVertex Z.obj W.obj z)) ?_
      ((edgeIsEquivalence_id _).map _)
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (internalHomEvaluationAtVertex_naturality (K := Z.obj)
        (qcatArrowDom W).hom z) (op ⦋1⦌)) H.edge
    change ((qcatArrowDom W).hom.app (op ⦋1⦌))
        ((SSet.Edge.castEndpoints _ _ (H.map (internalHomEvaluationAtVertex Z.obj (qcatArrow W).obj z))).edge) = _
    rw [castEndpoints_edge]
    change ((internalHomEvaluationAtVertex Z.obj (qcatArrow W).obj z ≫ (qcatArrowDom W).hom).app
        (op ⦋1⦌)) H.edge = _
    rw [hnat]
    change ((internalHomEvaluationAtVertex Z.obj W.obj z).app (op ⦋1⦌))
        (((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌) H.edge) = _
    rw [hDom]; rfl
  · refine edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).map
          (internalHomEvaluationAtVertex Z.obj W.obj z)) ?_
      ((edgeIsEquivalence_id _).map _)
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (internalHomEvaluationAtVertex_naturality (K := Z.obj)
        (qcatArrowCod W).hom z) (op ⦋1⦌)) H.edge
    change ((qcatArrowCod W).hom.app (op ⦋1⦌))
        ((SSet.Edge.castEndpoints _ _ (H.map (internalHomEvaluationAtVertex Z.obj (qcatArrow W).obj z))).edge) = _
    rw [castEndpoints_edge]
    change ((internalHomEvaluationAtVertex Z.obj (qcatArrow W).obj z ≫ (qcatArrowCod W).hom).app
        (op ⦋1⦌)) H.edge = _
    rw [hnat]
    change ((internalHomEvaluationAtVertex Z.obj W.obj z).app (op ⦋1⦌))
        (((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌) H.edge) = _
    rw [hCod]; rfl

private lemma stdSimplex_const_delta_comp_yonedaEquiv_symm {X : SSet.{u}}
    (s : X _⦋2⦌) :
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.stdSimplex.δ (2 : Fin 3)) ≫ SSet.yonedaEquiv.symm s =
      SSet.yonedaEquiv.symm (SSet.Edge.id (X.δ (1 : Fin 2) (X.δ (2 : Fin 3) s))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hcomp_op : SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.stdSimplex.δ (2 : Fin 3)) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) := by
    apply SSet.stdSimplex.ext; intro k; rfl
  rw [hcomp_op, SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply,
    op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
    ext k; fin_cases k <;> rfl
  rw [hσ]
  rfl

private lemma truncated_homotopyL_faces {X : SSet.{u}} {x y : X _⦋0⦌}
    {e₁ e₂ : SSet.Edge x y} (h : e₁.toTruncated.HomotopyL e₂.toTruncated) :
    X.δ (2 : Fin 3) h.simplex = e₁.edge ∧
    X.δ (1 : Fin 3) h.simplex = e₂.edge ∧
    X.δ (0 : Fin 3) h.simplex = (SSet.Edge.id y).edge :=
  ⟨h.d₂, h.d₁, h.d₀⟩

private lemma exists_qcatArrow_homotopyL_of_twoCell_eq
    {Z W : SSet.QCat.{u}} (a₁ a₂ : Z ⟶ qcatArrow W)
    (hdom : a₁ ≫ qcatArrowDom W = a₂ ≫ qcatArrowDom W)
    (hcod : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W)
    (hcell : twoCellOfQCatArrow a₁ =
      eqToHom hdom ≫ twoCellOfQCatArrow a₂ ≫ eqToHom hcod.symm) :
    ∃ σ : ((ihom Z.obj).obj W.obj) _⦋2⦌,
      ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) σ = qcatArrowToEdgeSimplex a₁ ∧
      ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) σ = qcatArrowToEdgeSimplex a₂ ∧
      ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) σ =
        (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  let X := (ihom Z.obj).obj W.obj
  let e₁ := qcatArrowToEdge a₁
  have hdom_v : SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom) =
      SSet.unitHomEquiv X (MonoidalClosed.curry' (a₂ ≫ qcatArrowDom W).hom) := by
    rw [hdom]
  have hcod_v : SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom) =
      SSet.unitHomEquiv X (MonoidalClosed.curry' (a₂ ≫ qcatArrowCod W).hom) := by
    rw [hcod]
  let e₂ : SSet.Edge
      (SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))
      (SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom)) :=
    SSet.Edge.castEndpoints hdom_v hcod_v (qcatArrowToEdge a₂)
  have heq : SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated := by
    apply eq_of_heq
    have h1 := congrArg CategoryTheory.CatEnrichedOrdinary.Hom.base hcell
    have h2 : ∀ {p₁ p₂ q₁ q₂ : Z ⟶ W} (hp : p₁ = p₂) (hq : q₁ = q₂) (θ : p₂ ⟶ q₁),
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom hp ≫ θ ≫ eqToHom hq))
          (CategoryTheory.CatEnrichedOrdinary.Hom.base θ) := by
      rintro _ _ _ _ rfl rfl θ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    have h3 := (heq_of_eq h1).trans (h2 hdom hcod.symm (twoCellOfQCatArrow a₂))
    exact h3.trans (edgeHomotopyClass_castEndpoints_heq hdom_v hcod_v (qcatArrowToEdge a₂)).symm
  have heq₂ : SSet.Truncated.HomotopyCategory₂.homMk e₁.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk e₂.toTruncated :=
    homMk_eq_homotopyCategory₂_of_homMk_eq heq
  obtain ⟨h⟩ := (SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL).1 heq₂
  obtain ⟨hd2, hd1, hd0⟩ := truncated_homotopyL_faces h
  exact ⟨h.simplex, hd2, hd1.trans (castEndpoints_edge hdom_v hcod_v (qcatArrowToEdge a₂)), hd0⟩

/-- Given two arrow morphisms `a₁, a₂ : Z ⟶ qcatArrow W` with equal domain, equal codomain,
and equal represented `2`-cells, there is an equivalence edge from `a₁` to `a₂` in
`(ihom Z.obj).obj (qcatArrow W).obj` whose domain and codomain projections are strictly
identity edges. -/
theorem exists_qcatArrow_relEquivalenceEdge_of_twoCell_eq
    {Z W : SSet.QCat.{u}} (a₁ a₂ : Z ⟶ qcatArrow W)
    (hdom : a₁ ≫ qcatArrowDom W = a₂ ≫ qcatArrowDom W)
    (hcod : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W)
    (hcell : twoCellOfQCatArrow a₁ =
      eqToHom hdom ≫ twoCellOfQCatArrow a₂ ≫ eqToHom hcod.symm) :
    ∃ H : SSet.Edge
        (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₁.hom))
        (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₂.hom)),
      EdgeIsEquivalence H ∧
      ((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌) H.edge =
        (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).edge ∧
      ((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌) H.edge =
        (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge := by
  obtain ⟨σ, hd2, hd1, hd0⟩ := exists_qcatArrow_homotopyL_of_twoCell_eq a₁ a₂ hdom hcod hcell
  let X := (ihom Z.obj).obj W.obj
  let σMap : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm σ
  have hH_src : ((ihom Z.obj).obj (qcatArrow W).obj).δ (1 : Fin 2)
      (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₁.hom) := by
    refine relHomotopyArrowMap_src σMap a₁ ?_
    rw [stdSimplex_delta_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm hd2
  have hH_tgt : ((ihom Z.obj).obj (qcatArrow W).obj).δ (0 : Fin 2)
      (SSet.yonedaEquiv (relHomotopyArrowMap σMap)) =
      SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₂.hom) := by
    refine relHomotopyArrowMap_tgt σMap a₂ ?_
    rw [stdSimplex_delta_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm hd1
  let H : SSet.Edge
      (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₁.hom))
      (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a₂.hom)) :=
    { edge := SSet.yonedaEquiv (relHomotopyArrowMap σMap), src_eq := hH_src, tgt_eq := hH_tgt }
  have hDom : ((ihom Z.obj).map (qcatArrowDom W).hom).app (op ⦋1⦌) H.edge =
      (SSet.Edge.id (SSet.unitHomEquiv X
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom))).edge := by
    refine relHomotopyArrowMap_dom σMap a₁ ?_
    rw [stdSimplex_const_delta_comp_yonedaEquiv_symm, hd2, qcatArrowToEdgeSimplex_src]
  have hCod : ((ihom Z.obj).map (qcatArrowCod W).hom).app (op ⦋1⦌) H.edge =
      (SSet.Edge.id (SSet.unitHomEquiv X
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge := by
    refine relHomotopyArrowMap_cod σMap a₁ ?_
    rw [stdSimplex_delta_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm hd0
  exact ⟨H, relHomotopyArrowEdge_isEquivalence H hDom hCod, hDom, hCod⟩

end ArrowTwoCellBridge

/-! ## Section 1B: Converse Comma/Cocomma Adjunction Equivalence -/

section CommaCocommaConverse

universe u

attribute [local instance] SSet.QCat.bicategory

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Simplicial prism collapse `Δ[2] ⊗ Δ[1] ⟶ Δ[3]` sending `(p, q)` at vertex `a` to
`0` when `q(a) = 0` and `(p(a)).succ` when `q(a) = 1`. -/
private def prismToTetrahedron :
    (Δ[2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[3] : SSet.{u}) where
  app m := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then (0 : Fin 4)
      else ((SSet.stdSimplex.objEquiv p.1).toOrderHom a).succ,
     fun a b hab ↦ by
      dsimp only
      have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
      have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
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
        simp [ha1, hb] at h2
      · exact Fin.succ_le_succ_iff.2 h1⟩)
  naturality _ _ _ := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    rfl

private lemma prismToTetrahedron_app_face (k : Fin 3) (U : SimplexCategoryᵒᵖ)
    (i : (Δ[1] : SSet.{u}).obj U) (j : (Δ[1] : SSet.{u}).obj U) :
    prismToTetrahedron.{u}.app U ((SSet.stdSimplex.δ k).app U i, j) =
      (SSet.stdSimplex.δ k.succ).app U (squareToTriangleRelHomotopy.{u}.app U (i, j)) := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv j).toOrderHom a = 0 then (0 : Fin 4)
      else (k.succAbove ((SSet.stdSimplex.objEquiv i).toOrderHom a)).succ) =
    k.succ.succAbove (if (SSet.stdSimplex.objEquiv j).toOrderHom a = 0 then (0 : Fin 3)
      else if (SSet.stdSimplex.objEquiv i).toOrderHom a = 0 then 1 else 2)
  generalize (SSet.stdSimplex.objEquiv j).toOrderHom a = q
  generalize (SSet.stdSimplex.objEquiv i).toOrderHom a = r
  fin_cases q <;> fin_cases r <;> fin_cases k <;> rfl

private lemma prismToTetrahedron_app_zero_right (U : SimplexCategoryᵒᵖ)
    (p : (Δ[2] : SSet.{u}).obj U) :
    prismToTetrahedron.{u}.app U
      (p, (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)) =
      (SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)).app U p := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (0 : Fin 2) = 0 then (0 : Fin 4) else ((SSet.stdSimplex.objEquiv p).toOrderHom a).succ) =
    (0 : Fin 4)
  rfl

private lemma prismToTetrahedron_app_one_right (U : SimplexCategoryᵒᵖ)
    (p : (Δ[2] : SSet.{u}).obj U) :
    prismToTetrahedron.{u}.app U
      (p, (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U)) =
      (SSet.stdSimplex.δ (0 : Fin 4)).app U p := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (1 : Fin 2) = 0 then (0 : Fin 4) else ((SSet.stdSimplex.objEquiv p).toOrderHom a).succ) =
    (0 : Fin 4).succAbove ((SSet.stdSimplex.objEquiv p).toOrderHom a)
  rfl

private lemma squareToTriangleRelHomotopy_app_sigma1 (U : SimplexCategoryᵒᵖ)
    (i j : (Δ[1] : SSet.{u}).obj U) :
    (SSet.stdSimplex.σ (1 : Fin 2)).app U (squareToTriangleRelHomotopy.{u}.app U (i, j)) = j := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (1 : Fin 2).predAbove (if (SSet.stdSimplex.objEquiv j).toOrderHom a = 0
      then (0 : Fin 3) else if (SSet.stdSimplex.objEquiv i).toOrderHom a = 0 then 1 else 2) =
    (SSet.stdSimplex.objEquiv j).toOrderHom a
  generalize (SSet.stdSimplex.objEquiv j).toOrderHom a = q
  generalize (SSet.stdSimplex.objEquiv i).toOrderHom a = r
  fin_cases q <;> fin_cases r <;> rfl

/-- Turn a `3`-simplex `Θ : Δ[3] ⟶ (ihom Z.obj).obj W.obj` into a `2`-simplex in
`(ihom Z.obj).obj (qcatArrow W).obj` via `prismToTetrahedron`. -/
private def relHomotopyArrowPrismMap {Z W : SSet.QCat.{u}}
    (Θ : (Δ[3] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj) :
    (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj (qcatArrow W).obj :=
  MonoidalClosed.curry (MonoidalClosed.curry
    (((Δ[1] : SSet.{u}) ◁ (β_ Z.obj (Δ[2] : SSet.{u})).hom) ≫
      (α_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u}) Z.obj).inv ≫
      (β_ ((Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u})) Z.obj).hom ≫
      MonoidalClosed.uncurry
        ((β_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})).hom ≫
          prismToTetrahedron.{u} ≫ Θ)))

private lemma relHomotopyArrowPrismMap_eval {Z W : SSet.QCat.{u}}
    (Θ : (Δ[3] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj)
    (U : SimplexCategoryᵒᵖ) (j : (Δ[1] : SSet.{u}).obj U)
    (z : Z.obj.obj U) (p : (Δ[2] : SSet.{u}).obj U) :
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowPrismMap Θ))).app U
        (j, (z, p)) =
      (MonoidalClosed.uncurry Θ).app U
        (z, prismToTetrahedron.{u}.app U (p, j)) := by
  dsimp only [relHomotopyArrowPrismMap]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  change (MonoidalClosed.uncurry
    ((β_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})).hom ≫ prismToTetrahedron.{u} ≫ Θ)).app U
      (z, (j, p)) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma relHomotopyArrowPrismMap_delta {Z W : SSet.QCat.{u}}
    (Θ : (Δ[3] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj) (k : Fin 3) :
    SSet.stdSimplex.δ k ≫ relHomotopyArrowPrismMap Θ =
      relHomotopyArrowMap (SSet.stdSimplex.δ k.succ ≫ Θ) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨j, ⟨z, i⟩⟩
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  change (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowPrismMap Θ))).app U
      (j, (z, (SSet.stdSimplex.δ k).app U i)) =
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry
      (relHomotopyArrowMap (SSet.stdSimplex.δ k.succ ≫ Θ)))).app U (j, (z, i))
  rw [relHomotopyArrowPrismMap_eval, relHomotopyArrowMap_eval, prismToTetrahedron_app_face,
    MonoidalClosed.uncurry_natural_left]
  rfl

private lemma relHomotopyArrowPrismMap_dom {Z W : SSet.QCat.{u}}
    (Θ : (Δ[3] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj) :
    relHomotopyArrowPrismMap Θ ≫ (ihom Z.obj).map (qcatArrowDom W).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) ≫ Θ := by
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, p⟩
  rw [MonoidalClosed.uncurry_natural_right]
  change (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowPrismMap Θ))).app U
      ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), (z, p)) = _
  rw [relHomotopyArrowPrismMap_eval, prismToTetrahedron_app_zero_right,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma relHomotopyArrowPrismMap_cod {Z W : SSet.QCat.{u}}
    (Θ : (Δ[3] : SSet.{u}) ⟶ (ihom Z.obj).obj W.obj) :
    relHomotopyArrowPrismMap Θ ≫ (ihom Z.obj).map (qcatArrowCod W).hom =
      SSet.stdSimplex.δ (0 : Fin 4) ≫ Θ := by
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, p⟩
  rw [MonoidalClosed.uncurry_natural_right]
  change (MonoidalClosed.uncurry (MonoidalClosed.uncurry (relHomotopyArrowPrismMap Θ))).app U
      ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), (z, p)) = _
  rw [relHomotopyArrowPrismMap_eval, prismToTetrahedron_app_one_right,
    MonoidalClosed.uncurry_natural_left]
  rfl

private lemma relHomotopyArrowMap_sigma1 {Z W : SSet.QCat.{u}} (a : Z ⟶ qcatArrow W) :
    relHomotopyArrowMap
        (SSet.yonedaEquiv.symm (((ihom Z.obj).obj W.obj).σ (1 : Fin 2)
          (qcatArrowToEdgeSimplex a))) =
      SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
        (MonoidalClosed.curry' a.hom))).edge := by
  have hsig : SSet.yonedaEquiv.symm (((ihom Z.obj).obj W.obj).σ (1 : Fin 2)
        (qcatArrowToEdgeSimplex a)) =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.σ (1 : Fin 2)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)) := by
      apply SSet.stdSimplex.ext; intro k; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  have hid : SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv
        ((ihom Z.obj).obj (qcatArrow W).obj) (MonoidalClosed.curry' a.hom))).edge =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
          (MonoidalClosed.curry' a.hom)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext k; fin_cases k <;> rfl
    rw [hσ]
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
      apply SSet.stdSimplex.ext; intro k; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  rw [hsig, hid]
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨j, ⟨z, i⟩⟩
  rw [relHomotopyArrowMap_eval, MonoidalClosed.uncurry_natural_left]
  change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a))).app U
      (z, (SSet.stdSimplex.σ (1 : Fin 2)).app U (squareToTriangleRelHomotopy.{u}.app U (i, j))) = _
  rw [squareToTriangleRelHomotopy_app_sigma1]
  unfold qcatArrowToEdgeSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hcomp : SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
      SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
        (MonoidalClosed.curry' a.hom)) =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' a.hom := by
    have hy2 : SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
          (MonoidalClosed.curry' a.hom)) = MonoidalClosed.curry' a.hom := by
      apply (SSet.unitHomEquiv _).injective
      change (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
          (MonoidalClosed.curry' a.hom))).app (op ⦋0⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit) = _
      have h0 : (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit =
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
      rw [h0]
      simp
    rw [← hy2, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hR := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ (ihom Z.obj).obj (qcatArrow W).obj ↦
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry f)).app U (j, (z, i))) hcomp
  refine Eq.trans ?_ hR.symm
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma yonedaEquiv_delta_comp_local {X : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = X.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ i) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) := by
    apply SSet.stdSimplex.ext; intro k; rfl
  rw [h1]
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))

/-- Given a left-homotopy `2`-simplex `σ` between `a₁` and `a₂` in `(ihom Z.obj).obj W.obj`,
filling an inner `Λ[3, 1]` horn produces a reverse left-homotopy `2`-simplex `σ'` (from `a₂` to
`a₁`) and a `2`-simplex `τ` in `(ihom Z.obj).obj (qcatArrow W).obj` witnessing
`relHomotopyArrowMap σ ≫ relHomotopyArrowMap σ' = id_{a₁}` with BOTH `dom` and `cod` strictly
constant. -/
private lemma exists_qcatArrow_relInverse_of_homotopyL
    {Z W : SSet.QCat.{u}} (a₁ a₂ : Z ⟶ qcatArrow W)
    (_hdom : a₁ ≫ qcatArrowDom W = a₂ ≫ qcatArrowDom W)
    (hcod : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W)
    (σ : ((ihom Z.obj).obj W.obj) _⦋2⦌)
    (hd2 : ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) σ = qcatArrowToEdgeSimplex a₁)
    (hd1 : ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) σ = qcatArrowToEdgeSimplex a₂)
    (hd0 : ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) σ =
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
        (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom))).edge) :
    ∃ (σ' : ((ihom Z.obj).obj W.obj) _⦋2⦌)
      (τ : (Δ[2] : SSet.{u}) ⟶ (ihom Z.obj).obj (qcatArrow W).obj),
      ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) σ' = qcatArrowToEdgeSimplex a₂ ∧
      ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) σ' = qcatArrowToEdgeSimplex a₁ ∧
      ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) σ' =
        (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
          (MonoidalClosed.curry' (a₂ ≫ qcatArrowCod W).hom))).edge ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = relHomotopyArrowMap (SSet.yonedaEquiv.symm σ) ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ τ = relHomotopyArrowMap (SSet.yonedaEquiv.symm σ') ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv ((ihom Z.obj).obj (qcatArrow W).obj)
          (MonoidalClosed.curry' a₁.hom))).edge ∧
      τ ≫ (ihom Z.obj).map (qcatArrowDom W).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom)) ∧
      τ ≫ (ihom Z.obj).map (qcatArrowCod W).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom)) := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  let X := (ihom Z.obj).obj W.obj
  let y : X _⦋0⦌ := SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom)
  let x : X _⦋0⦌ := SSet.unitHomEquiv X (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom)
  let p₀ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (X.σ 0 (X.σ 0 y))
  let p₂ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (X.σ 1 (qcatArrowToEdgeSimplex a₁))
  let p₃ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm σ
  have h02 : SSet.stdSimplex.δ (1 : Fin 3) ≫ p₀ = SSet.stdSimplex.δ (0 : Fin 3) ≫ p₂ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    have hL : X.δ (1 : Fin 3) (X.σ 0 (X.σ 0 y)) = X.σ 0 y :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 0)) (X.σ 0 y)
    have hR : X.δ (0 : Fin 3) (X.σ 1 (qcatArrowToEdgeSimplex a₁)) =
        X.σ 0 (X.δ (0 : Fin 2) (qcatArrowToEdgeSimplex a₁)) := by
      change (X.map (SimplexCategory.σ (1 : Fin 2)).op ≫ X.map (SimplexCategory.δ (0 : Fin 3)).op)
          (qcatArrowToEdgeSimplex a₁) =
        (X.map (SimplexCategory.δ (0 : Fin 2)).op ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op)
          (qcatArrowToEdgeSimplex a₁)
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      have hsim : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k <;> rfl
      rw [hsim]
    rw [hL, hR, qcatArrowToEdgeSimplex_tgt]
  have h03 : SSet.stdSimplex.δ (2 : Fin 3) ≫ p₀ = SSet.stdSimplex.δ (0 : Fin 3) ≫ p₃ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    have hL : X.δ (2 : Fin 3) (X.σ 0 (X.σ 0 y)) = X.σ 0 y := by
      calc
        X.δ (2 : Fin 3) (X.σ 0 (X.σ 0 y)) =
            X.σ 0 (X.δ (1 : Fin 2) (X.σ 0 y)) :=
          ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) (X.σ 0 y)
        _ = X.σ 0 y := by
          exact congrArg (X.σ 0) (ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 0)) y)
    rw [hL, hd0]; rfl
  have h23 : SSet.stdSimplex.δ (2 : Fin 3) ≫ p₂ = SSet.stdSimplex.δ (2 : Fin 3) ≫ p₃ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    have hL : X.δ (2 : Fin 3) (X.σ 1 (qcatArrowToEdgeSimplex a₁)) = qcatArrowToEdgeSimplex a₁ :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 1)) (qcatArrowToEdgeSimplex a₁)
    rw [hL, hd2]
  let horn : (Λ[3, 1] : SSet.{u}) ⟶ X := SSet.horn₃₁.desc p₀ p₂ p₃ h03 h02 h23
  obtain ⟨Θ, hΘ⟩ := SSet.Quasicategory.hornFilling (by simp) (by simp) horn
  have hΘ0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ Θ = p₀ := by
    have h := congrArg (fun k ↦ SSet.horn₃₁.ι₀ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  have hΘ2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ Θ = p₂ := by
    have h := congrArg (fun k ↦ SSet.horn₃₁.ι₂ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  have hΘ3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ Θ = p₃ := by
    have h := congrArg (fun k ↦ SSet.horn₃₁.ι₃ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  let s : X _⦋3⦌ := SSet.yonedaEquiv Θ
  have hs0 : X.δ (0 : Fin 4) s = X.σ 0 (X.σ 0 y) := by
    rw [← yonedaEquiv_delta_comp_local (0 : Fin 4) Θ, hΘ0, Equiv.apply_symm_apply]
  have hs2 : X.δ (2 : Fin 4) s = X.σ 1 (qcatArrowToEdgeSimplex a₁) := by
    rw [← yonedaEquiv_delta_comp_local (2 : Fin 4) Θ, hΘ2, Equiv.apply_symm_apply]
  have hs3 : X.δ (3 : Fin 4) s = σ := by
    rw [← yonedaEquiv_delta_comp_local (3 : Fin 4) Θ, hΘ3, Equiv.apply_symm_apply]
  let σ' : X _⦋2⦌ := X.δ (1 : Fin 4) s
  have hσ'_map : SSet.stdSimplex.δ (1 : Fin 4) ≫ Θ = SSet.yonedaEquiv.symm σ' := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact yonedaEquiv_delta_comp_local (1 : Fin 4) Θ
  refine ⟨σ', relHomotopyArrowPrismMap Θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      X.δ (2 : Fin 3) (X.δ (1 : Fin 4) s) = X.δ (1 : Fin 3) (X.δ (3 : Fin 4) s) :=
        (X.δ_comp_δ_apply (i := 1) (j := 2) (by decide) s).symm
      _ = qcatArrowToEdgeSimplex a₂ := by rw [hs3, hd1]
  · calc
      X.δ (1 : Fin 3) (X.δ (1 : Fin 4) s) = X.δ (1 : Fin 3) (X.δ (2 : Fin 4) s) :=
        (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm
      _ = X.δ (1 : Fin 3) (X.σ 1 (qcatArrowToEdgeSimplex a₁)) := by rw [hs2]
      _ = qcatArrowToEdgeSimplex a₁ :=
        ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 1)) (qcatArrowToEdgeSimplex a₁)
  · have hcod_y : SSet.unitHomEquiv X (MonoidalClosed.curry' (a₂ ≫ qcatArrowCod W).hom) = y := by
      rw [← hcod]
    rw [hcod_y]
    calc
      X.δ (0 : Fin 3) (X.δ (1 : Fin 4) s) = X.δ (0 : Fin 3) (X.δ (0 : Fin 4) s) :=
        X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl s
      _ = X.δ (0 : Fin 3) (X.σ 0 (X.σ 0 y)) := by rw [hs0]
      _ = X.σ 0 y := ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) (X.σ 0 y)
      _ = (SSet.Edge.id y).edge := rfl
  · rw [relHomotopyArrowPrismMap_delta Θ 2]; exact congrArg relHomotopyArrowMap hΘ3
  · rw [relHomotopyArrowPrismMap_delta Θ 0]; exact congrArg relHomotopyArrowMap hσ'_map
  · rw [relHomotopyArrowPrismMap_delta Θ 1]
    exact (congrArg relHomotopyArrowMap hΘ2).trans (relHomotopyArrowMap_sigma1 a₁)
  · rw [relHomotopyArrowPrismMap_dom Θ]
    congr 1
    have hc : SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) ≫
          SimplexCategory.δ (3 : Fin 4) := by
      ext k; fin_cases k; rfl
    rw [hc, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫
      (SSet.stdSimplex.δ (3 : Fin 4) ≫ Θ) = SSet.yonedaEquiv.symm x
    rw [hΘ3, stdSimplex_delta_comp_yonedaEquiv_symm, hd2]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      qcatArrowToEdgeSimplex_src]
  · rw [relHomotopyArrowPrismMap_cod Θ, hΘ0]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) := by
      apply SSet.stdSimplex.ext; intro k; rfl
    rw [h1, Equiv.apply_symm_apply]
    have hconst : SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 =
        SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) := by
      ext k; fin_cases k <;> rfl
    rw [hconst, op_comp, Functor.map_comp_apply]; rfl

/-- Two morphisms `f₁, f₂ : Z ⟶ qcatComma L` with equal `fst` projection, equal `snd`
projection, and equal arrow `2`-cell are `2`-isomorphic in `SSet.QCat.bicategory`. -/
theorem qcatComma_twoIso_of_arrow_twoCell_eq
    {Z A B : SSet.QCat.{u}} {L : A ⟶ B} (f₁ f₂ : Z ⟶ qcatComma L)
    (hfst : f₁ ≫ qcatCommaFst L = f₂ ≫ qcatCommaFst L)
    (_hsnd : f₁ ≫ qcatCommaSnd L = f₂ ≫ qcatCommaSnd L)
    (hdom : (f₁ ≫ qcatCommaArrow L) ≫ qcatArrowDom B =
      (f₂ ≫ qcatCommaArrow L) ≫ qcatArrowDom B)
    (hcod : (f₁ ≫ qcatCommaArrow L) ≫ qcatArrowCod B =
      (f₂ ≫ qcatCommaArrow L) ≫ qcatArrowCod B)
    (hcell : twoCellOfQCatArrow (f₁ ≫ qcatCommaArrow L) =
      eqToHom hdom ≫ twoCellOfQCatArrow (f₂ ≫ qcatCommaArrow L) ≫ eqToHom hcod.symm) :
    Nonempty (f₁ ≅ f₂) := by
  let a₁ := f₁ ≫ qcatCommaArrow L
  let a₂ := f₂ ≫ qcatCommaArrow L
  obtain ⟨σ, hd2, hd1, hd0⟩ := exists_qcatArrow_homotopyL_of_twoCell_eq a₁ a₂ hdom hcod hcell
  obtain ⟨σ', τ, hd2', hd1', hd0', hτ2, hτ0, hτ1, hτdom, _⟩ :=
    exists_qcatArrow_relInverse_of_homotopyL a₁ a₂ hdom hcod σ hd2 hd1 hd0
  obtain ⟨σ'', τ', hd2'', hd1'', _, hτ'2, hτ'0, hτ'1, hτ'dom, _⟩ :=
    exists_qcatArrow_relInverse_of_homotopyL a₂ a₁ hdom.symm hcod.symm σ' hd2' hd1' hd0'
  let F := ihom Z.obj
  have hpbComma : IsPullback (F.map (qcatCommaFst L).hom) (F.map (qcatCommaArrow L).hom)
      (F.map L.hom) (F.map (qcatArrowDom B).hom) :=
    (IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map F
  let xA : (F.obj A.obj) _⦋0⦌ := SSet.unitHomEquiv (F.obj A.obj)
    (MonoidalClosed.curry' (f₁ ≫ qcatCommaFst L).hom)
  have hxAL : (F.map L.hom).app (op ⦋0⦌) xA =
      SSet.unitHomEquiv (F.obj B.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom B).hom) := by
    have h1 : a₁ ≫ qcatArrowDom B = (f₁ ≫ qcatCommaFst L) ≫ L := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      simp [a₁, qcatCommaArrow, qcatCommaFst, Limits.pullback.condition]
    rw [h1]
    apply (SSet.unitHomEquiv _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩
    rfl
  have hconst_comm : ∀ (n : ℕ),
      (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xA) ≫
          F.map L.hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj B.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom B).hom)) := by
    intro n
    rw [Category.assoc]; congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hxAL
  let c1A : (Δ[1] : SSet.{u}) ⟶ F.obj A.obj :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xA
  let c2A : (Δ[2] : SSet.{u}) ⟶ F.obj A.obj :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xA
  have hdom_edge : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatArrow B).obj)
      (k : Fin 3) (t : (Δ[2] : SSet.{u}) ⟶ F.obj (qcatArrow B).obj),
      SSet.stdSimplex.δ k ≫ t = m →
      t ≫ F.map (qcatArrowDom B).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj B.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom B).hom)) →
      c1A ≫ F.map L.hom = m ≫ F.map (qcatArrowDom B).hom := by
    intro m k t htm htdom
    rw [← htm, Category.assoc (SSet.stdSimplex.δ k), htdom]
    dsimp only [c1A]
    rw [hconst_comm 1, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hdom_eq_b : SSet.unitHomEquiv (F.obj B.obj)
      (MonoidalClosed.curry' (a₂ ≫ qcatArrowDom B).hom) =
      SSet.unitHomEquiv (F.obj B.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom B).hom) := by
    rw [hdom]
  have hτ'dom' : τ' ≫ F.map (qcatArrowDom B).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj B.obj)
          (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom B).hom)) := by
    rw [hτ'dom, hdom_eq_b]
  let eMap := hpbComma.lift c1A (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ))
    (hdom_edge _ 2 τ hτ2 hτdom)
  let dMap := hpbComma.lift c1A (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ'))
    (hdom_edge _ 0 τ hτ0 hτdom)
  let e'Map := hpbComma.lift c1A (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ''))
    (hdom_edge _ 0 τ' hτ'0 hτ'dom')
  let tMap := hpbComma.lift c2A τ ((hconst_comm 2).trans hτdom.symm)
  let t'Map := hpbComma.lift c2A τ' ((hconst_comm 2).trans hτ'dom'.symm)
  let v₁ : (F.obj (qcatComma L).obj) _⦋0⦌ :=
    SSet.unitHomEquiv (F.obj (qcatComma L).obj) (MonoidalClosed.curry' f₁.hom)
  let v₂ : (F.obj (qcatComma L).obj) _⦋0⦌ :=
    SSet.unitHomEquiv (F.obj (qcatComma L).obj) (MonoidalClosed.curry' f₂.hom)
  have hv_ext : ∀ (w₁ w₂ : (F.obj (qcatComma L).obj) _⦋0⦌),
      (F.map (qcatCommaFst L).hom).app (op ⦋0⦌) w₁ =
        (F.map (qcatCommaFst L).hom).app (op ⦋0⦌) w₂ →
      (F.map (qcatCommaArrow L).hom).app (op ⦋0⦌) w₁ =
        (F.map (qcatCommaArrow L).hom).app (op ⦋0⦌) w₂ → w₁ = w₂ := by
    intro w₁ w₂ h1 h2
    apply SSet.yonedaEquiv.symm.injective
    apply hpbComma.hom_ext
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h1
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h2
  have hfst_v : ∀ (g : Z ⟶ qcatComma L),
      (F.map (qcatCommaFst L).hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv (F.obj (qcatComma L).obj) (MonoidalClosed.curry' g.hom)) =
      SSet.unitHomEquiv (F.obj A.obj) (MonoidalClosed.curry' (g ≫ qcatCommaFst L).hom) := by
    intro g
    apply (SSet.unitHomEquiv _).symm.injective; rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩; rfl
  have harr_v : ∀ (g : Z ⟶ qcatComma L),
      (F.map (qcatCommaArrow L).hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv (F.obj (qcatComma L).obj) (MonoidalClosed.curry' g.hom)) =
      SSet.unitHomEquiv (F.obj (qcatArrow B).obj)
        (MonoidalClosed.curry' (g ≫ qcatCommaArrow L).hom) := by
    intro g
    apply (SSet.unitHomEquiv _).symm.injective; rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩; rfl
  have hlift_fst_d : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatComma L).obj) (i : Fin 2),
      m ≫ F.map (qcatCommaFst L).hom = c1A →
      (F.map (qcatCommaFst L).hom).app (op ⦋0⦌)
        ((F.obj (qcatComma L).obj).δ i (SSet.yonedaEquiv m)) = xA := by
    intro m i hm
    rw [SSet.δ_naturality_apply (F.map (qcatCommaFst L).hom) i, ← SSet.yonedaEquiv_comp, hm]
    rw [← yonedaEquiv_delta_comp_local i c1A]
    dsimp only [c1A]
    rw [← Category.assoc]
    have h1 : SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) =
        𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp, Equiv.apply_symm_apply]
  have hlift_arr_d : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatComma L).obj)
      (r : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatArrow B).obj) (i : Fin 2),
      m ≫ F.map (qcatCommaArrow L).hom = r →
      (F.map (qcatCommaArrow L).hom).app (op ⦋0⦌)
        ((F.obj (qcatComma L).obj).δ i (SSet.yonedaEquiv m)) =
        (F.obj (qcatArrow B).obj).δ i (SSet.yonedaEquiv r) := by
    intro m r i hm
    rw [SSet.δ_naturality_apply (F.map (qcatCommaArrow L).hom) i, ← SSet.yonedaEquiv_comp, hm]
  have hfst_v₂ : (F.map (qcatCommaFst L).hom).app (op ⦋0⦌) v₂ = xA := by
    rw [hfst_v f₂, ← hfst]
  let he1 : SSet.Edge v₁ v₂ := SSet.Edge.mk (SSet.yonedaEquiv eMap)
    (hv_ext _ _ ((hlift_fst_d eMap 1 (hpbComma.lift_fst _ _ _)).trans (hfst_v f₁).symm)
      ((hlift_arr_d eMap _ 1 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2])).trans (harr_v f₁).symm)))
    (hv_ext _ _ ((hlift_fst_d eMap 0 (hpbComma.lift_fst _ _ _)).trans hfst_v₂.symm)
      ((hlift_arr_d eMap _ 0 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1])).trans (harr_v f₂).symm)))
  let he2 : SSet.Edge v₂ v₁ := SSet.Edge.mk (SSet.yonedaEquiv dMap)
    (hv_ext _ _ ((hlift_fst_d dMap 1 (hpbComma.lift_fst _ _ _)).trans hfst_v₂.symm)
      ((hlift_arr_d dMap _ 1 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2'])).trans (harr_v f₂).symm)))
    (hv_ext _ _ ((hlift_fst_d dMap 0 (hpbComma.lift_fst _ _ _)).trans (hfst_v f₁).symm)
      ((hlift_arr_d dMap _ 0 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1'])).trans (harr_v f₁).symm)))
  let he3 : SSet.Edge v₁ v₂ := SSet.Edge.mk (SSet.yonedaEquiv e'Map)
    (hv_ext _ _ ((hlift_fst_d e'Map 1 (hpbComma.lift_fst _ _ _)).trans (hfst_v f₁).symm)
      ((hlift_arr_d e'Map _ 1 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2''])).trans (harr_v f₁).symm)))
    (hv_ext _ _ ((hlift_fst_d e'Map 0 (hpbComma.lift_fst _ _ _)).trans hfst_v₂.symm)
      ((hlift_arr_d e'Map _ 0 (hpbComma.lift_snd _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1''])).trans (harr_v f₂).symm)))
  have hc21 : ∀ k : Fin 3, SSet.stdSimplex.δ k ≫ c2A = c1A := by
    intro k; dsimp only [c2A, c1A]; rw [← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hid_map : ∀ (g : Z ⟶ qcatComma L),
      SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv (F.obj (qcatComma L).obj)
        (MonoidalClosed.curry' g.hom))).edge =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatComma L).obj)
          (MonoidalClosed.curry' g.hom)) := by
    intro g; apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext k; fin_cases k <;> rfl
    rw [hσ]
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
      apply SSet.stdSimplex.ext; intro k; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  let cs1 : SSet.Edge.CompStruct he1 he2 (SSet.Edge.id v₁) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv tMap)
      (by
        rw [← yonedaEquiv_delta_comp_local 2 tMap]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ tMap) = SSet.yonedaEquiv eMap
        congr 1; apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hpbComma.lift_fst, hc21 2]
        · rw [Category.assoc, hpbComma.lift_snd, hpbComma.lift_snd, hτ2])
      (by
        rw [← yonedaEquiv_delta_comp_local 0 tMap]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ tMap) = SSet.yonedaEquiv dMap
        congr 1; apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hpbComma.lift_fst, hc21 0]
        · rw [Category.assoc, hpbComma.lift_snd, hpbComma.lift_snd, hτ0])
      (by
        rw [← yonedaEquiv_delta_comp_local 1 tMap]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply, hid_map f₁]
        apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hc21 1, Category.assoc]
          dsimp only [c1A]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfst_v f₁])
        · rw [Category.assoc, hpbComma.lift_snd, hτ1, Category.assoc]
          have hid_a1 : SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv
                (F.obj (qcatArrow B).obj) (MonoidalClosed.curry' a₁.hom))).edge =
              SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
                SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatArrow B).obj)
                  (MonoidalClosed.curry' a₁.hom)) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
            have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
              ext k; fin_cases k <;> rfl
            rw [hσ]
            have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
              apply SSet.stdSimplex.ext; intro k; rfl
            rw [h1, Equiv.apply_symm_apply]; rfl
          rw [hid_a1]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, harr_v f₁]))
  let cs2 : SSet.Edge.CompStruct he2 he3 (SSet.Edge.id v₂) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv t'Map)
      (by
        rw [← yonedaEquiv_delta_comp_local 2 t'Map]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ t'Map) = SSet.yonedaEquiv dMap
        congr 1; apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hpbComma.lift_fst, hc21 2]
        · rw [Category.assoc, hpbComma.lift_snd, hpbComma.lift_snd, hτ'2])
      (by
        rw [← yonedaEquiv_delta_comp_local 0 t'Map]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ t'Map) = SSet.yonedaEquiv e'Map
        congr 1; apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hpbComma.lift_fst, hc21 0]
        · rw [Category.assoc, hpbComma.lift_snd, hpbComma.lift_snd, hτ'0])
      (by
        rw [← yonedaEquiv_delta_comp_local 1 t'Map]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply, hid_map f₂]
        apply hpbComma.hom_ext
        · rw [Category.assoc, hpbComma.lift_fst, hc21 1, Category.assoc]
          dsimp only [c1A]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfst_v₂])
        · rw [Category.assoc, hpbComma.lift_snd, hτ'1, Category.assoc]
          have hid_a2 : SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv
                (F.obj (qcatArrow B).obj) (MonoidalClosed.curry' a₂.hom))).edge =
              SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
                SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatArrow B).obj)
                  (MonoidalClosed.curry' a₂.hom)) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
            have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
              ext k; fin_cases k <;> rfl
            rw [hσ]
            have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
              apply SSet.stdSimplex.ext; intro k; rfl
            rw [h1, Equiv.apply_symm_apply]; rfl
          rw [hid_a2]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, harr_v f₂]))
  have : SSet.Quasicategory (F.obj (qcatComma L).obj) :=
    @quasicategory_ihom Z.obj (qcatComma L).obj (qcatComma L).property
  have hcomp1 : edgeHomotopyClass he1 ≫ edgeHomotopyClass he2 = 𝟙 _ :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs1.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hcomp2 : edgeHomotopyClass he2 ≫ edgeHomotopyClass he3 = 𝟙 _ :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs2.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have h31 : edgeHomotopyClass he3 = edgeHomotopyClass he1 := by
    calc
      edgeHomotopyClass he3 = 𝟙 _ ≫ edgeHomotopyClass he3 := (Category.id_comp _).symm
      _ = (edgeHomotopyClass he1 ≫ edgeHomotopyClass he2) ≫ edgeHomotopyClass he3 := by
            rw [hcomp1]
      _ = edgeHomotopyClass he1 ≫ (edgeHomotopyClass he2 ≫ edgeHomotopyClass he3) :=
            Category.assoc _ _ _
      _ = edgeHomotopyClass he1 := by rw [hcomp2, Category.comp_id]
  refine ⟨{ hom := CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass he1)
            inv := CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass he2)
            hom_inv_id := by
              apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
              exact hcomp1
            inv_hom_id := by
              apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
              rw [← h31]; exact hcomp2 }⟩

/-- Dual of `qcatComma_twoIso_of_arrow_twoCell_eq` for `qcatCocomma R`: two morphisms
`f₁, f₂ : Z ⟶ qcatCocomma R` with equal `snd` projection and equal arrow `2`-cell are
`2`-isomorphic in `SSet.QCat.bicategory`. -/
theorem qcatCocomma_twoIso_of_arrow_twoCell_eq
    {Z A B : SSet.QCat.{u}} {R : B ⟶ A} (f₁ f₂ : Z ⟶ qcatCocomma R)
    (_hfst : f₁ ≫ qcatCocommaFst R = f₂ ≫ qcatCocommaFst R)
    (hsnd : f₁ ≫ qcatCocommaSnd R = f₂ ≫ qcatCocommaSnd R)
    (hdom : (f₁ ≫ qcatCocommaArrow R) ≫ qcatArrowDom A =
      (f₂ ≫ qcatCocommaArrow R) ≫ qcatArrowDom A)
    (hcod : (f₁ ≫ qcatCocommaArrow R) ≫ qcatArrowCod A =
      (f₂ ≫ qcatCocommaArrow R) ≫ qcatArrowCod A)
    (hcell : twoCellOfQCatArrow (f₁ ≫ qcatCocommaArrow R) =
      eqToHom hdom ≫ twoCellOfQCatArrow (f₂ ≫ qcatCocommaArrow R) ≫ eqToHom hcod.symm) :
    Nonempty (f₁ ≅ f₂) := by
  let a₁ := f₁ ≫ qcatCocommaArrow R
  let a₂ := f₂ ≫ qcatCocommaArrow R
  obtain ⟨σ, hd2, hd1, hd0⟩ := exists_qcatArrow_homotopyL_of_twoCell_eq a₁ a₂ hdom hcod hcell
  obtain ⟨σ', τ, hd2', hd1', hd0', hτ2, hτ0, hτ1, _, hτcod⟩ :=
    exists_qcatArrow_relInverse_of_homotopyL a₁ a₂ hdom hcod σ hd2 hd1 hd0
  obtain ⟨σ'', τ', hd2'', hd1'', _, hτ'2, hτ'0, hτ'1, _, hτ'cod⟩ :=
    exists_qcatArrow_relInverse_of_homotopyL a₂ a₁ hdom.symm hcod.symm σ' hd2' hd1' hd0'
  let F := ihom Z.obj
  have hpbCocomma : IsPullback (F.map (qcatCocommaArrow R).hom) (F.map (qcatCocommaSnd R).hom)
      (F.map (qcatArrowCod A).hom) (F.map R.hom) :=
    (IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map F
  let xB : (F.obj B.obj) _⦋0⦌ := SSet.unitHomEquiv (F.obj B.obj)
    (MonoidalClosed.curry' (f₁ ≫ qcatCocommaSnd R).hom)
  have hxBR : (F.map R.hom).app (op ⦋0⦌) xB =
      SSet.unitHomEquiv (F.obj A.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod A).hom) := by
    have h1 : a₁ ≫ qcatArrowCod A = (f₁ ≫ qcatCocommaSnd R) ≫ R := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      simp [a₁, qcatCocommaArrow, qcatCocommaSnd, Limits.pullback.condition]
    rw [h1]
    apply (SSet.unitHomEquiv _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩
    rfl
  have hconst_comm : ∀ (n : ℕ),
      SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj A.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod A).hom)) =
        (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xB) ≫
          F.map R.hom := by
    intro n
    rw [Category.assoc (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))]
    refine congrArg (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ ·) ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hxBR.symm
  let c1B : (Δ[1] : SSet.{u}) ⟶ F.obj B.obj :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xB
  let c2B : (Δ[2] : SSet.{u}) ⟶ F.obj B.obj :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm xB
  have hcod_edge : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatArrow A).obj)
      (k : Fin 3) (t : (Δ[2] : SSet.{u}) ⟶ F.obj (qcatArrow A).obj),
      SSet.stdSimplex.δ k ≫ t = m →
      t ≫ F.map (qcatArrowCod A).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj A.obj)
            (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod A).hom)) →
      m ≫ F.map (qcatArrowCod A).hom = c1B ≫ F.map R.hom := by
    intro m k t htm htcod
    rw [← htm, Category.assoc (SSet.stdSimplex.δ k), htcod]
    dsimp only [c1B]
    rw [← hconst_comm 1, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hcod_eq_a : SSet.unitHomEquiv (F.obj A.obj)
      (MonoidalClosed.curry' (a₂ ≫ qcatArrowCod A).hom) =
      SSet.unitHomEquiv (F.obj A.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod A).hom) := by
    rw [hcod]
  have hτ'cod' : τ' ≫ F.map (qcatArrowCod A).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj A.obj)
          (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod A).hom)) := by
    rw [hτ'cod, hcod_eq_a]
  let eMap := hpbCocomma.lift (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ)) c1B
    (hcod_edge _ 2 τ hτ2 hτcod)
  let dMap := hpbCocomma.lift (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ')) c1B
    (hcod_edge _ 0 τ hτ0 hτcod)
  let e'Map := hpbCocomma.lift (relHomotopyArrowMap (SSet.yonedaEquiv.symm σ'')) c1B
    (hcod_edge _ 0 τ' hτ'0 hτ'cod')
  let tMap := hpbCocomma.lift τ c2B (hτcod.trans (hconst_comm 2))
  let t'Map := hpbCocomma.lift τ' c2B (hτ'cod'.trans (hconst_comm 2))
  let v₁ : (F.obj (qcatCocomma R).obj) _⦋0⦌ :=
    SSet.unitHomEquiv (F.obj (qcatCocomma R).obj) (MonoidalClosed.curry' f₁.hom)
  let v₂ : (F.obj (qcatCocomma R).obj) _⦋0⦌ :=
    SSet.unitHomEquiv (F.obj (qcatCocomma R).obj) (MonoidalClosed.curry' f₂.hom)
  have hv_ext : ∀ (w₁ w₂ : (F.obj (qcatCocomma R).obj) _⦋0⦌),
      (F.map (qcatCocommaArrow R).hom).app (op ⦋0⦌) w₁ =
        (F.map (qcatCocommaArrow R).hom).app (op ⦋0⦌) w₂ →
      (F.map (qcatCocommaSnd R).hom).app (op ⦋0⦌) w₁ =
        (F.map (qcatCocommaSnd R).hom).app (op ⦋0⦌) w₂ → w₁ = w₂ := by
    intro w₁ w₂ h1 h2
    apply SSet.yonedaEquiv.symm.injective
    apply hpbCocomma.hom_ext
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h1
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h2
  have hsnd_v : ∀ (g : Z ⟶ qcatCocomma R),
      (F.map (qcatCocommaSnd R).hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv (F.obj (qcatCocomma R).obj) (MonoidalClosed.curry' g.hom)) =
      SSet.unitHomEquiv (F.obj B.obj) (MonoidalClosed.curry' (g ≫ qcatCocommaSnd R).hom) := by
    intro g
    apply (SSet.unitHomEquiv _).symm.injective; rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩; rfl
  have harr_v : ∀ (g : Z ⟶ qcatCocomma R),
      (F.map (qcatCocommaArrow R).hom).app (op ⦋0⦌)
        (SSet.unitHomEquiv (F.obj (qcatCocomma R).obj) (MonoidalClosed.curry' g.hom)) =
      SSet.unitHomEquiv (F.obj (qcatArrow A).obj)
        (MonoidalClosed.curry' (g ≫ qcatCocommaArrow R).hom) := by
    intro g
    apply (SSet.unitHomEquiv _).symm.injective; rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨z, ⟨⟩⟩; rfl
  have hlift_snd_d : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatCocomma R).obj) (i : Fin 2),
      m ≫ F.map (qcatCocommaSnd R).hom = c1B →
      (F.map (qcatCocommaSnd R).hom).app (op ⦋0⦌)
        ((F.obj (qcatCocomma R).obj).δ i (SSet.yonedaEquiv m)) = xB := by
    intro m i hm
    rw [SSet.δ_naturality_apply (F.map (qcatCocommaSnd R).hom) i, ← SSet.yonedaEquiv_comp, hm]
    rw [← yonedaEquiv_delta_comp_local i c1B]
    dsimp only [c1B]
    rw [← Category.assoc]
    have h1 : SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) =
        𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp, Equiv.apply_symm_apply]
  have hlift_arr_d : ∀ (m : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatCocomma R).obj)
      (r : (Δ[1] : SSet.{u}) ⟶ F.obj (qcatArrow A).obj) (i : Fin 2),
      m ≫ F.map (qcatCocommaArrow R).hom = r →
      (F.map (qcatCocommaArrow R).hom).app (op ⦋0⦌)
        ((F.obj (qcatCocomma R).obj).δ i (SSet.yonedaEquiv m)) =
        (F.obj (qcatArrow A).obj).δ i (SSet.yonedaEquiv r) := by
    intro m r i hm
    rw [SSet.δ_naturality_apply (F.map (qcatCocommaArrow R).hom) i, ← SSet.yonedaEquiv_comp, hm]
  have hsnd_v₂ : (F.map (qcatCocommaSnd R).hom).app (op ⦋0⦌) v₂ = xB := by
    rw [hsnd_v f₂, ← hsnd]
  let he1 : SSet.Edge v₁ v₂ := SSet.Edge.mk (SSet.yonedaEquiv eMap)
    (hv_ext _ _
      ((hlift_arr_d eMap _ 1 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2])).trans (harr_v f₁).symm))
      ((hlift_snd_d eMap 1 (hpbCocomma.lift_snd _ _ _)).trans (hsnd_v f₁).symm))
    (hv_ext _ _
      ((hlift_arr_d eMap _ 0 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1])).trans (harr_v f₂).symm))
      ((hlift_snd_d eMap 0 (hpbCocomma.lift_snd _ _ _)).trans hsnd_v₂.symm))
  let he2 : SSet.Edge v₂ v₁ := SSet.Edge.mk (SSet.yonedaEquiv dMap)
    (hv_ext _ _
      ((hlift_arr_d dMap _ 1 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2'])).trans (harr_v f₂).symm))
      ((hlift_snd_d dMap 1 (hpbCocomma.lift_snd _ _ _)).trans hsnd_v₂.symm))
    (hv_ext _ _
      ((hlift_arr_d dMap _ 0 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1'])).trans (harr_v f₁).symm))
      ((hlift_snd_d dMap 0 (hpbCocomma.lift_snd _ _ _)).trans (hsnd_v f₁).symm))
  let he3 : SSet.Edge v₁ v₂ := SSet.Edge.mk (SSet.yonedaEquiv e'Map)
    (hv_ext _ _
      ((hlift_arr_d e'Map _ 1 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_src _ a₁ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd2''])).trans (harr_v f₁).symm))
      ((hlift_snd_d e'Map 1 (hpbCocomma.lift_snd _ _ _)).trans (hsnd_v f₁).symm))
    (hv_ext _ _
      ((hlift_arr_d e'Map _ 0 (hpbCocomma.lift_fst _ _ _)).trans
        ((relHomotopyArrowMap_tgt _ a₂ (by
          rw [stdSimplex_delta_comp_yonedaEquiv_symm, hd1''])).trans (harr_v f₂).symm))
      ((hlift_snd_d e'Map 0 (hpbCocomma.lift_snd _ _ _)).trans hsnd_v₂.symm))
  have hc21 : ∀ k : Fin 3, SSet.stdSimplex.δ k ≫ c2B = c1B := by
    intro k; dsimp only [c2B, c1B]; rw [← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hid_map : ∀ (g : Z ⟶ qcatCocomma R),
      SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv (F.obj (qcatCocomma R).obj)
        (MonoidalClosed.curry' g.hom))).edge =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatCocomma R).obj)
          (MonoidalClosed.curry' g.hom)) := by
    intro g; apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext k; fin_cases k <;> rfl
    rw [hσ]
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
      apply SSet.stdSimplex.ext; intro k; rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  let cs1 : SSet.Edge.CompStruct he1 he2 (SSet.Edge.id v₁) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv tMap)
      (by
        rw [← yonedaEquiv_delta_comp_local 2 tMap]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ tMap) = SSet.yonedaEquiv eMap
        congr 1; apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hpbCocomma.lift_fst, hτ2]
        · rw [Category.assoc, hpbCocomma.lift_snd, hpbCocomma.lift_snd, hc21 2])
      (by
        rw [← yonedaEquiv_delta_comp_local 0 tMap]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ tMap) = SSet.yonedaEquiv dMap
        congr 1; apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hpbCocomma.lift_fst, hτ0]
        · rw [Category.assoc, hpbCocomma.lift_snd, hpbCocomma.lift_snd, hc21 0])
      (by
        rw [← yonedaEquiv_delta_comp_local 1 tMap]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply, hid_map f₁]
        apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hτ1, Category.assoc]
          have hid_a1 : SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv
                (F.obj (qcatArrow A).obj) (MonoidalClosed.curry' a₁.hom))).edge =
              SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
                SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatArrow A).obj)
                  (MonoidalClosed.curry' a₁.hom)) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
            have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
              ext k; fin_cases k <;> rfl
            rw [hσ]
            have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
              apply SSet.stdSimplex.ext; intro k; rfl
            rw [h1, Equiv.apply_symm_apply]; rfl
          rw [hid_a1]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, harr_v f₁])
        · rw [Category.assoc, hpbCocomma.lift_snd, hc21 1, Category.assoc]
          dsimp only [c1B]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsnd_v f₁]))
  let cs2 : SSet.Edge.CompStruct he2 he3 (SSet.Edge.id v₂) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv t'Map)
      (by
        rw [← yonedaEquiv_delta_comp_local 2 t'Map]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ t'Map) = SSet.yonedaEquiv dMap
        congr 1; apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hpbCocomma.lift_fst, hτ'2]
        · rw [Category.assoc, hpbCocomma.lift_snd, hpbCocomma.lift_snd, hc21 2])
      (by
        rw [← yonedaEquiv_delta_comp_local 0 t'Map]
        change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ t'Map) = SSet.yonedaEquiv e'Map
        congr 1; apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hpbCocomma.lift_fst, hτ'0]
        · rw [Category.assoc, hpbCocomma.lift_snd, hpbCocomma.lift_snd, hc21 0])
      (by
        rw [← yonedaEquiv_delta_comp_local 1 t'Map]
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply, hid_map f₂]
        apply hpbCocomma.hom_ext
        · rw [Category.assoc, hpbCocomma.lift_fst, hτ'1, Category.assoc]
          have hid_a2 : SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.unitHomEquiv
                (F.obj (qcatArrow A).obj) (MonoidalClosed.curry' a₂.hom))).edge =
              SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
                SSet.yonedaEquiv.symm (SSet.unitHomEquiv (F.obj (qcatArrow A).obj)
                  (MonoidalClosed.curry' a₂.hom)) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
            have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
              ext k; fin_cases k <;> rfl
            rw [hσ]
            have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1)) := by
              apply SSet.stdSimplex.ext; intro k; rfl
            rw [h1, Equiv.apply_symm_apply]; rfl
          rw [hid_a2]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, harr_v f₂])
        · rw [Category.assoc, hpbCocomma.lift_snd, hc21 1, Category.assoc]
          dsimp only [c1B]
          exact congrArg (_ ≫ ·) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsnd_v₂]))
  have : SSet.Quasicategory (F.obj (qcatCocomma R).obj) :=
    @quasicategory_ihom Z.obj (qcatCocomma R).obj (qcatCocomma R).property
  have hcomp1 : edgeHomotopyClass he1 ≫ edgeHomotopyClass he2 = 𝟙 _ :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs1.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hcomp2 : edgeHomotopyClass he2 ≫ edgeHomotopyClass he3 = 𝟙 _ :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs2.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have h31 : edgeHomotopyClass he3 = edgeHomotopyClass he1 := by
    calc
      edgeHomotopyClass he3 = 𝟙 _ ≫ edgeHomotopyClass he3 := (Category.id_comp _).symm
      _ = (edgeHomotopyClass he1 ≫ edgeHomotopyClass he2) ≫ edgeHomotopyClass he3 := by
            rw [hcomp1]
      _ = edgeHomotopyClass he1 ≫ (edgeHomotopyClass he2 ≫ edgeHomotopyClass he3) :=
            Category.assoc _ _ _
      _ = edgeHomotopyClass he1 := by rw [hcomp2, Category.comp_id]
  refine ⟨{ hom := CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass he1)
            inv := CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass he2)
            hom_inv_id := by
              apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
              exact hcomp1
            inv_hom_id := by
              apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
              rw [← h31]; exact hcomp2 }⟩

private lemma whiskerLeft_eqToHom_local {X Y Z : SSet.QCat.{u}} (f : X ⟶ Y)
    {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂) :
    f ◁ eqToHom h = eqToHom (congrArg (f ≫ ·) h) := by
  subst h; simp

private lemma eqToHom_whiskerRight_local {X Y Z : SSet.QCat.{u}} {f₁ f₂ : X ⟶ Y}
    (h : f₁ = f₂) (g : Y ⟶ Z) :
    eqToHom h ▷ g = eqToHom (congrArg (· ≫ g) h) := by
  subst h; simp

private lemma whiskerLeft_eq_local {X Y Z : SSet.QCat.{u}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {g₁ g₂ : Y ⟶ Z} (θ : g₁ ⟶ g₂) :
    f₁ ◁ θ = eqToHom (congrArg (· ≫ g₁) hf) ≫ (f₂ ◁ θ) ≫
      eqToHom (congrArg (· ≫ g₂) hf).symm := by
  subst hf; simp

private lemma adjunction_mate_left_right
    {Z A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) {f : Z ⟶ A} {g : Z ⟶ B} (α : f ≫ L ⟶ g) :
    (((Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫
        (Bicategory.associator f L R).inv ≫ (α ▷ R)) ▷ L) ≫
      (Bicategory.associator g R L).hom ≫ (g ◁ adj.counit) ≫
      (Bicategory.rightUnitor g).hom = α := by
  simp only [Bicategory.comp_whiskerRight, Category.assoc]
  have hstep : ((α ▷ R) ▷ L) ≫ (α_ g R L).hom ≫ (g ◁ adj.counit) ≫ (Bicategory.rightUnitor g).hom =
      (α_ (f ≫ L) R L).hom ≫ ((f ≫ L) ◁ adj.counit) ≫ (Bicategory.rightUnitor (f ≫ L)).hom ≫ α := by
    calc
      ((α ▷ R) ▷ L) ≫ (α_ g R L).hom ≫ (g ◁ adj.counit) ≫ (Bicategory.rightUnitor g).hom
          = (((α ▷ R) ▷ L) ≫ (α_ g R L).hom) ≫ (g ◁ adj.counit) ≫ (Bicategory.rightUnitor g).hom := by
            simp only [Category.assoc]
      _ = (α_ (f ≫ L) R L).hom ≫ ((α ▷ (R ≫ L)) ≫ (g ◁ adj.counit)) ≫ (Bicategory.rightUnitor g).hom := by
            rw [Bicategory.associator_naturality_left α R L]; simp only [Category.assoc]
      _ = (α_ (f ≫ L) R L).hom ≫ ((f ≫ L) ◁ adj.counit) ≫ ((α ▷ 𝟙 B) ≫ (Bicategory.rightUnitor g).hom) := by
            rw [← Bicategory.whisker_exchange α adj.counit]; simp only [Category.assoc]
      _ = (α_ (f ≫ L) R L).hom ≫ ((f ≫ L) ◁ adj.counit) ≫ (Bicategory.rightUnitor (f ≫ L)).hom ≫ α := by
            rw [Bicategory.rightUnitor_naturality α]
  rw [hstep]
  have hmid : (f ◁ adj.unit) ▷ L =
      (α_ f (𝟙 A) L).hom ≫ (f ◁ (adj.unit ▷ L)) ≫ (α_ f (L ≫ R) L).inv := by
    rw [← Bicategory.associator_naturality_middle_assoc]; simp
  have hright : (f ≫ L) ◁ adj.counit =
      (α_ f L (R ≫ L)).hom ≫ (f ◁ (L ◁ adj.counit)) ≫ (α_ f L (𝟙 B)).inv := by
    rw [← Bicategory.associator_naturality_right_assoc]; simp
  have hpent : (α_ f (L ≫ R) L).inv ≫ ((α_ f L R).inv ▷ L) ≫ (α_ (f ≫ L) R L).hom ≫
      (α_ f L (R ≫ L)).hom = f ◁ (α_ L R L).hom := by
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local, eqToHom_trans]
  have htriL : ((Bicategory.rightUnitor f).inv ▷ L) ≫ (α_ f (𝟙 A) L).hom =
      f ◁ (Bicategory.leftUnitor L).inv := by
    simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local, eqToHom_trans]
  have hruR : (α_ f L (𝟙 B)).inv ≫ (Bicategory.rightUnitor (f ≫ L)).hom =
      f ◁ (Bicategory.rightUnitor L).hom := by
    have := Bicategory.rightUnitor_comp f L
    rw [Iso.inv_comp_eq]
    exact this.symm
  have hzz : (Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag adj.unit adj.counit ≫
      (Bicategory.rightUnitor L).hom = 𝟙 L := by
    rw [adj.left_triangle]
    simp [Category.assoc]
  calc
    ((Bicategory.rightUnitor f).inv ▷ L) ≫ ((f ◁ adj.unit) ▷ L) ≫ ((α_ f L R).inv ▷ L) ≫
        (α_ (f ≫ L) R L).hom ≫ ((f ≫ L) ◁ adj.counit) ≫ (Bicategory.rightUnitor (f ≫ L)).hom ≫ α
        = (((Bicategory.rightUnitor f).inv ▷ L) ≫ (α_ f (𝟙 A) L).hom) ≫ (f ◁ (adj.unit ▷ L)) ≫
          ((α_ f (L ≫ R) L).inv ≫ ((α_ f L R).inv ▷ L) ≫ (α_ (f ≫ L) R L).hom ≫
            (α_ f L (R ≫ L)).hom) ≫ (f ◁ (L ◁ adj.counit)) ≫
          ((α_ f L (𝟙 B)).inv ≫ (Bicategory.rightUnitor (f ≫ L)).hom) ≫ α := by
            rw [hmid, hright]; simp only [Category.assoc]
    _ = (f ◁ ((Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag adj.unit adj.counit ≫
          (Bicategory.rightUnitor L).hom)) ≫ α := by
            rw [htriL, hpent, hruR]
            simp [Bicategory.leftZigzag, Bicategory.whiskerLeft_comp, Category.assoc,
              Bicategory.Strict.associator_eqToIso]
    _ = α := by rw [hzz, Bicategory.whiskerLeft_id, Category.id_comp]

private lemma adjunction_mate_right_left
    {Z A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) {f : Z ⟶ A} {g : Z ⟶ B} (γ : f ⟶ g ≫ R) :
    (Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫
      (Bicategory.associator f L R).inv ≫
      (((γ ▷ L) ≫ (Bicategory.associator g R L).hom ≫ (g ◁ adj.counit) ≫
        (Bicategory.rightUnitor g).hom) ▷ R) = γ := by
  simp only [Bicategory.comp_whiskerRight]
  have h1 : (α_ f L R).inv ≫ ((γ ▷ L) ▷ R) = (γ ▷ (L ≫ R)) ≫ (α_ (g ≫ R) L R).inv := by
    rw [Iso.inv_comp_eq, ← Bicategory.associator_naturality_left_assoc γ L R, Iso.hom_inv_id,
      Category.comp_id]
  have hru : (Bicategory.rightUnitor f).inv ≫ (γ ▷ 𝟙 A) = γ ≫ (Bicategory.rightUnitor (g ≫ R)).inv := by
    rw [Iso.inv_comp_eq]
    have := congrArg (· ≫ (Bicategory.rightUnitor (g ≫ R)).inv) (Bicategory.rightUnitor_naturality γ)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
    exact this
  have hstep : (Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫ (α_ f L R).inv ≫ ((γ ▷ L) ▷ R) =
      γ ≫ (Bicategory.rightUnitor (g ≫ R)).inv ≫ ((g ≫ R) ◁ adj.unit) ≫ (α_ (g ≫ R) L R).inv := by
    calc
      (Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫ (α_ f L R).inv ≫ ((γ ▷ L) ▷ R)
          = (Bicategory.rightUnitor f).inv ≫ ((f ◁ adj.unit) ≫ (γ ▷ (L ≫ R))) ≫ (α_ (g ≫ R) L R).inv := by
            rw [h1]; simp only [Category.assoc]
      _ = ((Bicategory.rightUnitor f).inv ≫ (γ ▷ 𝟙 A)) ≫ ((g ≫ R) ◁ adj.unit) ≫ (α_ (g ≫ R) L R).inv := by
            rw [Bicategory.whisker_exchange γ adj.unit]; simp only [Category.assoc]
      _ = γ ≫ (Bicategory.rightUnitor (g ≫ R)).inv ≫ ((g ≫ R) ◁ adj.unit) ≫ (α_ (g ≫ R) L R).inv := by
            rw [hru]; simp only [Category.assoc]
  have hstep' : (Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫ (α_ f L R).inv ≫
      (((γ ▷ L) ▷ R) ≫ ((α_ g R L).hom ▷ R) ≫ ((g ◁ adj.counit) ▷ R) ≫
        ((Bicategory.rightUnitor g).hom ▷ R)) =
      γ ≫ (Bicategory.rightUnitor (g ≫ R)).inv ≫ ((g ≫ R) ◁ adj.unit) ≫ (α_ (g ≫ R) L R).inv ≫
        ((α_ g R L).hom ▷ R) ≫ ((g ◁ adj.counit) ▷ R) ≫ ((Bicategory.rightUnitor g).hom ▷ R) := by
    calc
      _ = ((Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫ (α_ f L R).inv ≫ ((γ ▷ L) ▷ R)) ≫
            ((α_ g R L).hom ▷ R) ≫ ((g ◁ adj.counit) ▷ R) ≫ ((Bicategory.rightUnitor g).hom ▷ R) := by
            simp only [Category.assoc]
      _ = _ := by rw [hstep]; simp only [Category.assoc]
  rw [hstep']
  have hright : (g ≫ R) ◁ adj.unit =
      (α_ g R (𝟙 A)).hom ≫ (g ◁ (R ◁ adj.unit)) ≫ (α_ g R (L ≫ R)).inv := by
    rw [← Bicategory.associator_naturality_right_assoc]; simp
  have hmid : (g ◁ adj.counit) ▷ R =
      (α_ g (R ≫ L) R).hom ≫ (g ◁ (adj.counit ▷ R)) ≫ (α_ g (𝟙 B) R).inv := by
    rw [← Bicategory.associator_naturality_middle_assoc]; simp
  have hpent : (α_ g R (L ≫ R)).inv ≫ (α_ (g ≫ R) L R).inv ≫
      ((α_ g R L).hom ▷ R) ≫ (α_ g (R ≫ L) R).hom = g ◁ (α_ R L R).inv := by
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local, eqToHom_trans]
  have hruL : (Bicategory.rightUnitor (g ≫ R)).inv ≫ (α_ g R (𝟙 A)).hom =
      g ◁ (Bicategory.rightUnitor R).inv := by
    simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom_local, eqToHom_trans]
  have htriR : (α_ g (𝟙 B) R).inv ≫ ((Bicategory.rightUnitor g).hom ▷ R) =
      g ◁ (Bicategory.leftUnitor R).hom := by
    rw [Iso.inv_comp_eq]
    exact (Bicategory.triangle g R).symm
  have hzz : (Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag adj.unit adj.counit ≫
      (Bicategory.leftUnitor R).hom = 𝟙 R := by
    rw [adj.right_triangle]
    simp [Category.assoc]
  calc
    γ ≫ (Bicategory.rightUnitor (g ≫ R)).inv ≫ ((g ≫ R) ◁ adj.unit) ≫ (α_ (g ≫ R) L R).inv ≫
        ((α_ g R L).hom ▷ R) ≫ ((g ◁ adj.counit) ▷ R) ≫ ((Bicategory.rightUnitor g).hom ▷ R)
        = γ ≫ ((Bicategory.rightUnitor (g ≫ R)).inv ≫ (α_ g R (𝟙 A)).hom) ≫ (g ◁ (R ◁ adj.unit)) ≫
          ((α_ g R (L ≫ R)).inv ≫ (α_ (g ≫ R) L R).inv ≫ ((α_ g R L).hom ▷ R) ≫
            (α_ g (R ≫ L) R).hom) ≫ (g ◁ (adj.counit ▷ R)) ≫
          ((α_ g (𝟙 B) R).inv ≫ ((Bicategory.rightUnitor g).hom ▷ R)) := by
            rw [hright, hmid]; simp only [Category.assoc]
    _ = γ ≫ (g ◁ ((Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag adj.unit adj.counit ≫
          (Bicategory.leftUnitor R).hom)) := by
            rw [hruL, hpent, htriR]
            have hrz : Bicategory.rightZigzag adj.unit adj.counit =
                (R ◁ adj.unit) ≫ (α_ R L R).inv ≫ (adj.counit ▷ R) := by
              simp only [Bicategory.rightZigzag, Bicategory.Strict.associator_eqToIso, eqToIso.inv]
              change R ◁ adj.unit ≫ 𝟙 _ ≫ adj.counit ▷ R = R ◁ adj.unit ≫ eqToHom _ ≫ adj.counit ▷ R
              simp
            rw [hrz]
            simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = γ := by rw [hzz, Bicategory.whiskerLeft_id, Category.comp_id]

private lemma twoCellOfQCatArrow_eq_of_eq
    {Z W : SSet.QCat.{u}} {a b : Z ⟶ qcatArrow W} (h : a = b) :
    twoCellOfQCatArrow a =
      eqToHom (congrArg (· ≫ qcatArrowDom W) h) ≫ twoCellOfQCatArrow b ≫
        eqToHom (congrArg (· ≫ qcatArrowCod W) h).symm := by
  subst h; simp

private lemma whiskerLeft_mate_right_cancel
    {X Y A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R)
    (Φ : X ⟶ Y) (f : X ⟶ A) (g : X ⟶ B) (f' : Y ⟶ A) (g' : Y ⟶ B)
    (hf : Φ ≫ f' = f) (hg : Φ ≫ g' = g)
    (α : f ≫ L ⟶ g) (γ : f' ⟶ g' ≫ R)
    (hΦγ : Φ ◁ γ = eqToHom hf ≫
      ((Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫
        (Bicategory.associator f L R).inv ≫ (α ▷ R)) ≫
      eqToHom (by rw [← Category.assoc, hg] : g ≫ R = Φ ≫ g' ≫ R)) :
    Φ ◁ ((γ ▷ L) ≫ (Bicategory.associator g' R L).hom ≫
        (g' ◁ adj.counit) ≫ (Bicategory.rightUnitor g').hom) =
      eqToHom (by rw [← Category.assoc, hf] : Φ ≫ f' ≫ L = f ≫ L) ≫ α ≫ eqToHom hg.symm := by
  have h1 : Φ ◁ (γ ▷ L) =
      (α_ Φ f' L).inv ≫ ((Φ ◁ γ) ▷ L) ≫ (α_ Φ (g' ≫ R) L).hom := by
    rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_middle]
  have h2 : Φ ◁ (g' ◁ adj.counit) =
      (α_ Φ g' (R ≫ L)).inv ≫ ((Φ ≫ g') ◁ adj.counit) ≫ (α_ Φ g' (𝟙 B)).hom := by
    rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_right]
  have hmlr := adjunction_mate_left_right adj α
  simp only [Bicategory.whiskerLeft_comp]
  rw [h1, h2, hΦγ, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
    eqToHom_whiskerRight_local, eqToHom_whiskerRight_local, whiskerLeft_eq_local hg adj.counit]
  simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.inv, eqToIso.hom, whiskerLeft_eqToHom_local, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans] at hmlr ⊢
  have := congrArg (fun x ↦
    eqToHom (by rw [← Category.assoc, hf] : Φ ≫ f' ≫ L = f ≫ L) ≫ x ≫ eqToHom hg.symm) hmlr
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using this

private lemma whiskerLeft_mate_left_cancel
    {X Y A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R)
    (Ψ : Y ⟶ X) (f : X ⟶ A) (g : X ⟶ B) (f' : Y ⟶ A) (g' : Y ⟶ B)
    (hf : Ψ ≫ f = f') (hg : Ψ ≫ g = g')
    (γ : f' ⟶ g' ≫ R) (α : f ≫ L ⟶ g)
    (hΨα : Ψ ◁ α = eqToHom (by rw [← Category.assoc, hf] : Ψ ≫ f ≫ L = f' ≫ L) ≫
      ((γ ▷ L) ≫ (Bicategory.associator g' R L).hom ≫
        (g' ◁ adj.counit) ≫ (Bicategory.rightUnitor g').hom) ≫
      eqToHom hg.symm) :
    Ψ ◁ ((Bicategory.rightUnitor f).inv ≫ (f ◁ adj.unit) ≫
        (Bicategory.associator f L R).inv ≫ (α ▷ R)) =
      eqToHom hf ≫ γ ≫ eqToHom (by rw [← Category.assoc, hg] : g' ≫ R = Ψ ≫ g ≫ R) := by
  have h1 : Ψ ◁ (α ▷ R) =
      (α_ Ψ (f ≫ L) R).inv ≫ ((Ψ ◁ α) ▷ R) ≫ (α_ Ψ g R).hom := by
    rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_middle]
  have h2 : Ψ ◁ (f ◁ adj.unit) =
      (α_ Ψ f (𝟙 A)).inv ≫ ((Ψ ≫ f) ◁ adj.unit) ≫ (α_ Ψ f (L ≫ R)).hom := by
    rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_right]
  have hmrl := adjunction_mate_right_left adj γ
  simp only [Bicategory.whiskerLeft_comp]
  rw [h1, h2, hΨα, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
    eqToHom_whiskerRight_local, eqToHom_whiskerRight_local, whiskerLeft_eq_local hf adj.unit]
  simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.inv, eqToIso.hom, whiskerLeft_eqToHom_local, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans] at hmrl ⊢
  have := congrArg (fun x ↦
    eqToHom hf ≫ x ≫ eqToHom (by rw [← Category.assoc, hg] : g' ≫ R = Ψ ≫ g ≫ R)) hmrl
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using this

/-- **Converse Comma/Cocomma Adjunction Equivalence in `SSet.QCat`**:
Any bicategorical adjunction `L ⊣ R` between `L : A ⟶ B` and `R : B ⟶ A` induces a
bicategorical equivalence `Φ : qcatComma L ⟶ qcatCocomma R` commuting strictly with both
 projections `qcatCommaFst L` / `qcatCocommaFst R` and `qcatCommaSnd L` / `qcatCocommaSnd R`. -/
private theorem qcatAdjunction_to_commaCocommaEquiv_with_cell
    {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) :
    ∃ Φ : qcatComma L ⟶ qcatCocomma R,
      IsBicategoricalEquivalence Φ ∧
      Φ ≫ qcatCocommaFst R = qcatCommaFst L ∧
      Φ ≫ qcatCocommaSnd R = qcatCommaSnd L ∧
      ∃ (hdom : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowDom A = qcatCommaFst L)
        (hcod : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowCod A = qcatCommaSnd L ≫ R)
        (hLdom : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L),
        eqToHom hdom.symm ≫ twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) ≫ eqToHom hcod =
          (Bicategory.rightUnitor (qcatCommaFst L)).inv ≫
            (qcatCommaFst L ◁ adj.unit) ≫
            (Bicategory.associator (qcatCommaFst L) L R).inv ≫
            ((eqToHom hLdom.symm ≫ twoCellOfQCatArrow (qcatCommaArrow L) ≫
              eqToHom (rfl : qcatCommaArrow L ≫ qcatArrowCod B = qcatCommaSnd L)) ▷ R) := by
  have hLdom : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
  have hLcod : qcatCommaArrow L ≫ qcatArrowCod B = qcatCommaSnd L := rfl
  let αL : qcatCommaFst L ≫ L ⟶ qcatCommaSnd L :=
    eqToHom hLdom.symm ≫ twoCellOfQCatArrow (qcatCommaArrow L) ≫ eqToHom hLcod
  let βR : qcatCommaFst L ⟶ qcatCommaSnd L ≫ R :=
    (Bicategory.rightUnitor (qcatCommaFst L)).inv ≫
      (qcatCommaFst L ◁ adj.unit) ≫
      (Bicategory.associator (qcatCommaFst L) L R).inv ≫
      (αL ▷ R)
  obtain ⟨arrR, harrR_dom, harrR_cod, harrR_cell⟩ := exists_qcatArrow_of_twoCell βR
  let Φ : qcatComma L ⟶ qcatCocomma R :=
    ObjectProperty.homMk (Limits.pullback.lift arrR.hom (qcatCommaSnd L).hom (by
      change (arrR ≫ qcatArrowCod A).hom = (qcatCommaSnd L ≫ R).hom
      rw [harrR_cod]))
  have hΦ_arr : Φ ≫ qcatCocommaArrow R = arrR := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hΦ_snd : Φ ≫ qcatCocommaSnd R = qcatCommaSnd L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hΦ_fst : Φ ≫ qcatCocommaFst R = qcatCommaFst L := by
    dsimp only [qcatCocommaFst]
    rw [← Category.assoc, hΦ_arr, harrR_dom]
  have hRdom : qcatCocommaArrow R ≫ qcatArrowDom A = qcatCocommaFst R := rfl
  have hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
  let γR : qcatCocommaFst R ⟶ qcatCocommaSnd R ≫ R :=
    eqToHom hRdom.symm ≫ twoCellOfQCatArrow (qcatCocommaArrow R) ≫ eqToHom hRcod
  let δL : qcatCocommaFst R ≫ L ⟶ qcatCocommaSnd R :=
    (γR ▷ L) ≫
      (Bicategory.associator (qcatCocommaSnd R) R L).hom ≫
      (qcatCocommaSnd R ◁ adj.counit) ≫
      (Bicategory.rightUnitor (qcatCocommaSnd R)).hom
  obtain ⟨arrL, harrL_dom, harrL_cod, harrL_cell⟩ := exists_qcatArrow_of_twoCell δL
  let Ψ : qcatCocomma R ⟶ qcatComma L :=
    ObjectProperty.homMk (Limits.pullback.lift (qcatCocommaFst R).hom arrL.hom (by
      change (qcatCocommaFst R ≫ L).hom = (arrL ≫ qcatArrowDom B).hom
      rw [harrL_dom]))
  have hΨ_fst : Ψ ≫ qcatCommaFst L = qcatCocommaFst R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hΨ_arr : Ψ ≫ qcatCommaArrow L = arrL := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hΨ_snd : Ψ ≫ qcatCommaSnd L = qcatCocommaSnd R := by
    dsimp only [qcatCommaSnd]
    rw [← Category.assoc, hΨ_arr, harrL_cod]
  -- Round-trip 1: `Φ ≫ Ψ ≅ 𝟙 (qcatComma L)`
  have hΦΨ_arr : (Φ ≫ Ψ) ≫ qcatCommaArrow L = Φ ≫ arrL := by
    rw [Category.assoc, hΨ_arr]
  have hΦΨ_fst : (Φ ≫ Ψ) ≫ qcatCommaFst L = 𝟙 (qcatComma L) ≫ qcatCommaFst L := by
    rw [Category.assoc, hΨ_fst, hΦ_fst, Category.id_comp]
  have hΦΨ_snd : (Φ ≫ Ψ) ≫ qcatCommaSnd L = 𝟙 (qcatComma L) ≫ qcatCommaSnd L := by
    rw [Category.assoc, hΨ_snd, hΦ_snd, Category.id_comp]
  have hΦΨ_dom : ((Φ ≫ Ψ) ≫ qcatCommaArrow L) ≫ qcatArrowDom B =
      (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫ qcatArrowDom B := by
    rw [hΦΨ_arr, Category.assoc, harrL_dom, ← Category.assoc, hΦ_fst, Category.id_comp, hLdom]
  have hΦΨ_cod : ((Φ ≫ Ψ) ≫ qcatCommaArrow L) ≫ qcatArrowCod B =
      (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫ qcatArrowCod B := by
    rw [hΦΨ_arr, Category.assoc, harrL_cod, hΦ_snd, Category.id_comp, hLcod]
  have hΦΨ_cell : twoCellOfQCatArrow ((Φ ≫ Ψ) ≫ qcatCommaArrow L) =
      eqToHom hΦΨ_dom ≫ twoCellOfQCatArrow (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫
        eqToHom hΦΨ_cod.symm := by
    have harrR_cell' : twoCellOfQCatArrow arrR =
        eqToHom harrR_dom ≫ βR ≫ eqToHom harrR_cod.symm := by
      have := congrArg (eqToHom harrR_dom ≫ · ≫ eqToHom harrR_cod.symm) harrR_cell
      simpa [Category.assoc] using this
    have harrL_cell' : twoCellOfQCatArrow arrL =
        eqToHom harrL_dom ≫ δL ≫ eqToHom harrL_cod.symm := by
      have := congrArg (eqToHom harrL_dom ≫ · ≫ eqToHom harrL_cod.symm) harrL_cell
      simpa [Category.assoc] using this
    have hΦγ : Φ ◁ γR =
        eqToHom hΦ_fst ≫ βR ≫ eqToHom (by rw [← Category.assoc, hΦ_snd] :
          qcatCommaSnd L ≫ R = Φ ≫ qcatCocommaSnd R ≫ R) := by
      dsimp only [γR]
      rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
        whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local]
      have hL2 := twoCellOfQCatArrow_comp_left Φ (qcatCocommaArrow R)
      have hL2' : Φ ◁ twoCellOfQCatArrow (qcatCocommaArrow R) =
          (α_ Φ (qcatCocommaArrow R) (qcatArrowDom A)).inv ≫
          twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) ≫
          (α_ Φ (qcatCocommaArrow R) (qcatArrowCod A)).hom := by
        rw [hL2]; simp [Category.assoc]
      rw [hL2', twoCellOfQCatArrow_eq_of_eq hΦ_arr, harrR_cell']
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hΦδ : Φ ◁ δL =
        eqToHom (by rw [← Category.assoc, hΦ_fst] :
          Φ ≫ qcatCocommaFst R ≫ L = qcatCommaFst L ≫ L) ≫
        αL ≫ eqToHom hΦ_snd.symm :=
      whiskerLeft_mate_right_cancel adj Φ (qcatCommaFst L) (qcatCommaSnd L)
        (qcatCocommaFst R) (qcatCocommaSnd R) hΦ_fst hΦ_snd αL γR hΦγ
    rw [twoCellOfQCatArrow_eq_of_eq hΦΨ_arr, twoCellOfQCatArrow_comp_left Φ arrL, harrL_cell',
      Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
      whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local, hΦδ,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow L))]
    dsimp only [αL]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  -- Round-trip 2: `Ψ ≫ Φ ≅ 𝟙 (qcatCocomma R)`
  have hΨΦ_arr : (Ψ ≫ Φ) ≫ qcatCocommaArrow R = Ψ ≫ arrR := by
    rw [Category.assoc, hΦ_arr]
  have hΨΦ_fst : (Ψ ≫ Φ) ≫ qcatCocommaFst R = 𝟙 (qcatCocomma R) ≫ qcatCocommaFst R := by
    rw [Category.assoc, hΦ_fst, hΨ_fst, Category.id_comp]
  have hΨΦ_snd : (Ψ ≫ Φ) ≫ qcatCocommaSnd R = 𝟙 (qcatCocomma R) ≫ qcatCocommaSnd R := by
    rw [Category.assoc, hΦ_snd, hΨ_snd, Category.id_comp]
  have hΨΦ_dom : ((Ψ ≫ Φ) ≫ qcatCocommaArrow R) ≫ qcatArrowDom A =
      (𝟙 (qcatCocomma R) ≫ qcatCocommaArrow R) ≫ qcatArrowDom A := by
    rw [hΨΦ_arr, Category.assoc, harrR_dom, hΨ_fst, Category.id_comp, hRdom]
  have hΨΦ_cod : ((Ψ ≫ Φ) ≫ qcatCocommaArrow R) ≫ qcatArrowCod A =
      (𝟙 (qcatCocomma R) ≫ qcatCocommaArrow R) ≫ qcatArrowCod A := by
    rw [hΨΦ_arr, Category.assoc, harrR_cod, ← Category.assoc, hΨ_snd, Category.id_comp, hRcod]
  have hΨΦ_cell : twoCellOfQCatArrow ((Ψ ≫ Φ) ≫ qcatCocommaArrow R) =
      eqToHom hΨΦ_dom ≫ twoCellOfQCatArrow (𝟙 (qcatCocomma R) ≫ qcatCocommaArrow R) ≫
        eqToHom hΨΦ_cod.symm := by
    have harrR_cell' : twoCellOfQCatArrow arrR =
        eqToHom harrR_dom ≫ βR ≫ eqToHom harrR_cod.symm := by
      have := congrArg (eqToHom harrR_dom ≫ · ≫ eqToHom harrR_cod.symm) harrR_cell
      simpa [Category.assoc] using this
    have harrL_cell' : twoCellOfQCatArrow arrL =
        eqToHom harrL_dom ≫ δL ≫ eqToHom harrL_cod.symm := by
      have := congrArg (eqToHom harrL_dom ≫ · ≫ eqToHom harrL_cod.symm) harrL_cell
      simpa [Category.assoc] using this
    have hΨα : Ψ ◁ αL =
        eqToHom (by rw [← Category.assoc, hΨ_fst] :
          Ψ ≫ qcatCommaFst L ≫ L = qcatCocommaFst R ≫ L) ≫
        δL ≫ eqToHom hΨ_snd.symm := by
      dsimp only [αL]
      rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
        whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local]
      have hL2 := twoCellOfQCatArrow_comp_left Ψ (qcatCommaArrow L)
      have hL2' : Ψ ◁ twoCellOfQCatArrow (qcatCommaArrow L) =
          (α_ Ψ (qcatCommaArrow L) (qcatArrowDom B)).inv ≫
          twoCellOfQCatArrow (Ψ ≫ qcatCommaArrow L) ≫
          (α_ Ψ (qcatCommaArrow L) (qcatArrowCod B)).hom := by
        rw [hL2]; simp [Category.assoc]
      rw [hL2', twoCellOfQCatArrow_eq_of_eq hΨ_arr, harrL_cell']
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hΨβ : Ψ ◁ βR =
        eqToHom hΨ_fst ≫ γR ≫
        eqToHom (by rw [← Category.assoc, hΨ_snd] :
          qcatCocommaSnd R ≫ R = Ψ ≫ qcatCommaSnd L ≫ R) :=
      whiskerLeft_mate_left_cancel adj Ψ (qcatCommaFst L) (qcatCommaSnd L)
        (qcatCocommaFst R) (qcatCocommaSnd R) hΨ_fst hΨ_snd γR αL hΨα
    rw [twoCellOfQCatArrow_eq_of_eq hΨΦ_arr, twoCellOfQCatArrow_comp_left Ψ arrR, harrR_cell',
      Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
      whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local, hΨβ,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCocommaArrow R))]
    dsimp only [γR]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨e1⟩ := qcatComma_twoIso_of_arrow_twoCell_eq (Φ ≫ Ψ) (𝟙 (qcatComma L))
    hΦΨ_fst hΦΨ_snd hΦΨ_dom hΦΨ_cod hΦΨ_cell
  obtain ⟨e2⟩ := qcatCocomma_twoIso_of_arrow_twoCell_eq (Ψ ≫ Φ) (𝟙 (qcatCocomma R))
    hΨΦ_fst hΨΦ_snd hΨΦ_dom hΨΦ_cod hΨΦ_cell
  refine ⟨Φ, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e1.symm e2, rfl⟩,
    hΦ_fst, hΦ_snd, ?_⟩
  refine ⟨by rw [hΦ_arr, harrR_dom], by rw [hΦ_arr, harrR_cod], hLdom, ?_⟩
  rw [twoCellOfQCatArrow_eq_of_eq hΦ_arr]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact harrR_cell

/-- Dual of `qcatAdjunction_to_commaCocommaEquiv_with_cell`: any bicategorical adjunction
`L ⊣ R` in `SSet.QCat` induces a bicategorical equivalence `Ψ : qcatCocomma R ⟶ qcatComma L`
whose arrow component represents the counit-mate `2`-cell. -/
private theorem qcatAdjunction_to_cocommaCommaEquiv_with_cell
    {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) :
    ∃ Ψ : qcatCocomma R ⟶ qcatComma L,
      IsBicategoricalEquivalence Ψ ∧
      Ψ ≫ qcatCommaFst L = qcatCocommaFst R ∧
      Ψ ≫ qcatCommaSnd L = qcatCocommaSnd R ∧
      ∃ (hdom : (Ψ ≫ qcatCommaArrow L) ≫ qcatArrowDom B = qcatCocommaFst R ≫ L)
        (hcod : (Ψ ≫ qcatCommaArrow L) ≫ qcatArrowCod B = qcatCocommaSnd R)
        (hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R),
        eqToHom hdom.symm ≫ twoCellOfQCatArrow (Ψ ≫ qcatCommaArrow L) ≫ eqToHom hcod =
          ((eqToHom (rfl : qcatCocommaArrow R ≫ qcatArrowDom A = qcatCocommaFst R).symm ≫
              twoCellOfQCatArrow (qcatCocommaArrow R) ≫ eqToHom hRcod) ▷ L) ≫
            (Bicategory.associator (qcatCocommaSnd R) R L).hom ≫
            (qcatCocommaSnd R ◁ adj.counit) ≫
            (Bicategory.rightUnitor (qcatCocommaSnd R)).hom := by
  have hRdom : qcatCocommaArrow R ≫ qcatArrowDom A = qcatCocommaFst R := rfl
  have hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
  let γR : qcatCocommaFst R ⟶ qcatCocommaSnd R ≫ R :=
    eqToHom hRdom.symm ≫ twoCellOfQCatArrow (qcatCocommaArrow R) ≫ eqToHom hRcod
  let δL : qcatCocommaFst R ≫ L ⟶ qcatCocommaSnd R :=
    (γR ▷ L) ≫
      (Bicategory.associator (qcatCocommaSnd R) R L).hom ≫
      (qcatCocommaSnd R ◁ adj.counit) ≫
      (Bicategory.rightUnitor (qcatCocommaSnd R)).hom
  obtain ⟨arrL, harrL_dom, harrL_cod, harrL_cell⟩ := exists_qcatArrow_of_twoCell δL
  let Ψ : qcatCocomma R ⟶ qcatComma L :=
    ObjectProperty.homMk (Limits.pullback.lift (qcatCocommaFst R).hom arrL.hom (by
      change (qcatCocommaFst R ≫ L).hom = (arrL ≫ qcatArrowDom B).hom
      rw [harrL_dom]))
  have hΨ_fst : Ψ ≫ qcatCommaFst L = qcatCocommaFst R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hΨ_arr : Ψ ≫ qcatCommaArrow L = arrL := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hΨ_snd : Ψ ≫ qcatCommaSnd L = qcatCocommaSnd R := by
    dsimp only [qcatCommaSnd]
    rw [← Category.assoc, hΨ_arr, harrL_cod]
  obtain ⟨Φ, hΦ_eq, hΦ_fst, hΦ_snd, hdomR, hcodR, hLdom, hcellR⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adj
  have hLcod : qcatCommaArrow L ≫ qcatArrowCod B = qcatCommaSnd L := rfl
  let αL : qcatCommaFst L ≫ L ⟶ qcatCommaSnd L :=
    eqToHom hLdom.symm ≫ twoCellOfQCatArrow (qcatCommaArrow L) ≫ eqToHom hLcod
  let βR : qcatCommaFst L ⟶ qcatCommaSnd L ≫ R :=
    (Bicategory.rightUnitor (qcatCommaFst L)).inv ≫
      (qcatCommaFst L ◁ adj.unit) ≫
      (Bicategory.associator (qcatCommaFst L) L R).inv ≫
      (αL ▷ R)
  have hΦΨ_fst : (Φ ≫ Ψ) ≫ qcatCommaFst L = 𝟙 (qcatComma L) ≫ qcatCommaFst L := by
    rw [Category.assoc, hΨ_fst, hΦ_fst, Category.id_comp]
  have hΦΨ_snd : (Φ ≫ Ψ) ≫ qcatCommaSnd L = 𝟙 (qcatComma L) ≫ qcatCommaSnd L := by
    rw [Category.assoc, hΨ_snd, hΦ_snd, Category.id_comp]
  have hΦΨ_arr : (Φ ≫ Ψ) ≫ qcatCommaArrow L = Φ ≫ arrL := by rw [Category.assoc, hΨ_arr]
  have hΦΨ_dom : ((Φ ≫ Ψ) ≫ qcatCommaArrow L) ≫ qcatArrowDom B =
      (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫ qcatArrowDom B := by
    rw [hΦΨ_arr, Category.assoc, harrL_dom, ← Category.assoc, hΦ_fst, Category.id_comp, hLdom]
  have hΦΨ_cod : ((Φ ≫ Ψ) ≫ qcatCommaArrow L) ≫ qcatArrowCod B =
      (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫ qcatArrowCod B := by
    rw [hΦΨ_arr, Category.assoc, harrL_cod, hΦ_snd, Category.id_comp, hLcod]
  have hΦΨ_cell : twoCellOfQCatArrow ((Φ ≫ Ψ) ≫ qcatCommaArrow L) =
      eqToHom hΦΨ_dom ≫ twoCellOfQCatArrow (𝟙 (qcatComma L) ≫ qcatCommaArrow L) ≫
        eqToHom hΦΨ_cod.symm := by
    have harrL_cell' : twoCellOfQCatArrow arrL =
        eqToHom harrL_dom ≫ δL ≫ eqToHom harrL_cod.symm := by
      have := congrArg (eqToHom harrL_dom ≫ · ≫ eqToHom harrL_cod.symm) harrL_cell
      simpa [Category.assoc] using this
    have hΦγ : Φ ◁ γR =
        eqToHom hΦ_fst ≫ βR ≫ eqToHom (by rw [← Category.assoc, hΦ_snd] :
          qcatCommaSnd L ≫ R = Φ ≫ qcatCocommaSnd R ≫ R) := by
      dsimp only [γR]
      rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
        whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local]
      have hL2 := twoCellOfQCatArrow_comp_left Φ (qcatCocommaArrow R)
      have hL2' : Φ ◁ twoCellOfQCatArrow (qcatCocommaArrow R) =
          (α_ Φ (qcatCocommaArrow R) (qcatArrowDom A)).inv ≫
          twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) ≫
          (α_ Φ (qcatCocommaArrow R) (qcatArrowCod A)).hom := by
        rw [hL2]; simp [Category.assoc]
      have hcellR' : twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) =
          eqToHom hdomR ≫ βR ≫ eqToHom hcodR.symm := by
        have := congrArg (eqToHom hdomR ≫ · ≫ eqToHom hcodR.symm) hcellR
        dsimp only [βR, αL]
        simpa [Category.assoc] using this
      rw [hL2', hcellR']
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hΦδ : Φ ◁ δL =
        eqToHom (by rw [← Category.assoc, hΦ_fst] :
          Φ ≫ qcatCocommaFst R ≫ L = qcatCommaFst L ≫ L) ≫
        αL ≫ eqToHom hΦ_snd.symm :=
      whiskerLeft_mate_right_cancel adj Φ (qcatCommaFst L) (qcatCommaSnd L)
        (qcatCocommaFst R) (qcatCocommaSnd R) hΦ_fst hΦ_snd αL γR hΦγ
    rw [twoCellOfQCatArrow_eq_of_eq hΦΨ_arr, twoCellOfQCatArrow_comp_left Φ arrL, harrL_cell',
      Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
      whiskerLeft_eqToHom_local, whiskerLeft_eqToHom_local, hΦδ,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow L))]
    dsimp only [αL]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨e1⟩ := qcatComma_twoIso_of_arrow_twoCell_eq (Φ ≫ Ψ) (𝟙 (qcatComma L))
    hΦΨ_fst hΦΨ_snd hΦΨ_dom hΦΨ_cod hΦΨ_cell
  have hΨ_eq : IsBicategoricalEquivalence Ψ :=
    IsBicategoricalEquivalence.of_comp_left hΦ_eq
      (IsBicategoricalEquivalence.of_iso
        ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
          (Bicategory.leftUnitor (𝟙 (qcatComma L))).symm
          (Bicategory.leftUnitor (𝟙 (qcatComma L))), rfl⟩ e1.symm)
  refine ⟨Ψ, hΨ_eq, hΨ_fst, hΨ_snd, by rw [hΨ_arr, harrL_dom], by rw [hΨ_arr, harrL_cod], hRcod, ?_⟩
  rw [twoCellOfQCatArrow_eq_of_eq hΨ_arr]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact harrL_cell

/-- Variant of `isRightAdjoint_of_cocommaCommaEquiv` taking an equivalence in the direction
`qcatCocomma R ⟶ qcatComma L`. -/
private theorem isRightAdjoint_of_cocommaToCommaEquiv
    {A B : SSet.QCat.{u}} (L : A ⟶ B) (R : B ⟶ A)
    (g : qcatCocomma R ⟶ qcatComma L)
    (hg : IsBicategoricalEquivalence g)
    (hFst : g ≫ qcatCommaFst L ≅ qcatCocommaFst R)
    (hSnd : g ≫ qcatCommaSnd L ≅ qcatCocommaSnd R) :
    Bicategory.IsRightAdjoint R := by
  obtain ⟨e, he⟩ := hg
  have hFst' : e.inv ≫ qcatCocommaFst R ≅ qcatCommaFst L :=
    (Bicategory.whiskerLeftIso e.inv hFst.symm) ≪≫
      (Bicategory.associator e.inv g (qcatCommaFst L)).symm ≪≫
      (Bicategory.whiskerRightIso (eqToIso (congrArg (e.inv ≫ ·) he.symm) ≪≫ e.counit)
        (qcatCommaFst L)) ≪≫
      (Bicategory.leftUnitor (qcatCommaFst L))
  have hSnd' : e.inv ≫ qcatCocommaSnd R ≅ qcatCommaSnd L :=
    (Bicategory.whiskerLeftIso e.inv hSnd.symm) ≪≫
      (Bicategory.associator e.inv g (qcatCommaSnd L)).symm ≪≫
      (Bicategory.whiskerRightIso (eqToIso (congrArg (e.inv ≫ ·) he.symm) ≪≫ e.counit)
        (qcatCommaSnd L)) ≪≫
      (Bicategory.leftUnitor (qcatCommaSnd L))
  exact isRightAdjoint_of_cocommaCommaEquiv L R e.inv
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm, rfl⟩ hFst' hSnd'

/-- Any bicategorical adjunction `L ⊣ R` in `SSet.QCat` induces a bicategorical equivalence
`qcatComma L ≃ qcatCocomma R` commuting strictly with the projections `qcatCommaFst L` /
`qcatCocommaFst R` and `qcatCommaSnd L` / `qcatCocommaSnd R`. -/
theorem qcatAdjunction_to_commaCocommaEquiv
    {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) :
    ∃ Φ : qcatComma L ⟶ qcatCocomma R,
      IsBicategoricalEquivalence Φ ∧
      Φ ≫ qcatCocommaFst R = qcatCommaFst L ∧
      Φ ≫ qcatCocommaSnd R = qcatCommaSnd L := by
  obtain ⟨Φ, hEq, hFst, hSnd, _⟩ := qcatAdjunction_to_commaCocommaEquiv_with_cell adj
  exact ⟨Φ, hEq, hFst, hSnd⟩

end CommaCocommaConverse

/-! ## Section 1C: General Mono-Pushout Limit & Colimit Gluing from Corner Extensions -/

section MonoPushoutGluingHelpers

universe u

attribute [local instance] SSet.QCat.bicategory

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The unique morphism `Q.obj ⟶ 𝟙_ SSet` from any quasicategory is a `QCatIsofibration`. -/
private theorem qcatIsofibration_toUnit (Q : SSet.QCat.{u}) :
    QCatIsofibration (CartesianMonoidalCategory.toUnit Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hInner : SSet.InnerFibration (CartesianMonoidalCategory.toUnit Q.obj) :=
    (SSet.quasicategory_iff_of_isTerminal (CartesianMonoidalCategory.toUnit Q.obj)
      CartesianMonoidalCategory.isTerminalTensorUnit).1 Q.property
  refine ⟨hInner, ?_⟩
  constructor
  intro u v sq
  let l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q.obj :=
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ u
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · dsimp only [l]
    rw [← Category.assoc]
    have h1 : equivalenceIntervalZeroInclusion.{u} ≫
        SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}) =
        𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp]
  · apply CartesianMonoidalCategory.toUnit_unique

/-- For any `Q : SSet.QCat`, the endpoint map `⟨dom, cod⟩ : (qcatArrow Q).obj ⟶ Q.obj ⊗ Q.obj`
is a `QCatIsofibration`. -/
private lemma monoidalClosed_pre_comp_app {X Y Z W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (MonoidalClosed.pre g).app W ≫ (MonoidalClosed.pre f).app W =
      (MonoidalClosed.pre (f ≫ g)).app W := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.comp_whiskerRight]

private theorem qcatIsofibration_qcatArrowDomCod (Q : SSet.QCat.{u}) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (qcatArrowDom Q).hom (qcatArrowCod Q).hom) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let d1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalZero.{u}
  let d0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalOne.{u}
  let S : (Δ[1] : SSet.{u}).Subcomplex := SSet.Subcomplex.range d1 ⊔ SSet.Subcomplex.range d0
  have hd1_val : ∀ (U : SimplexCategoryᵒᵖ) (y : (𝟙_ SSet.{u}).obj U),
      (SSet.stdSimplex.objEquiv (d1.app U y)).toOrderHom 0 = 0 := fun _ _ ↦ rfl
  have hd0_val : ∀ (U : SimplexCategoryᵒᵖ) (y : (𝟙_ SSet.{u}).obj U),
      (SSet.stdSimplex.objEquiv (d0.app U y)).toOrderHom 0 = 1 := fun _ _ ↦ rfl
  have hdom_eq : (qcatArrowDom Q).hom =
      (MonoidalClosed.pre d1).app Q.obj ≫ (MonoidalClosed.unitIsoSelf Q.obj).hom := by
    rw [← Iso.comp_inv_eq]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
    change (𝟙_ SSet.{u} ◁ (qcatArrowDom Q).hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩
    rfl
  have hcod_eq : (qcatArrowCod Q).hom =
      (MonoidalClosed.pre d0).app Q.obj ≫ (MonoidalClosed.unitIsoSelf Q.obj).hom := by
    rw [← Iso.comp_inv_eq]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
    change (𝟙_ SSet.{u} ◁ (qcatArrowCod Q).hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩
    rfl
  let hiso : (ihom (S : SSet.{u})).obj Q.obj ≅ Q.obj ⊗ Q.obj :=
    { hom := CartesianMonoidalCategory.lift
        ((MonoidalClosed.pre (SSet.Subcomplex.toRange d1 ≫
          SSet.Subcomplex.homOfLE (le_sup_left : SSet.Subcomplex.range d1 ≤ S))).app Q.obj ≫
          (MonoidalClosed.unitIsoSelf Q.obj).hom)
        ((MonoidalClosed.pre (SSet.Subcomplex.toRange d0 ≫
          SSet.Subcomplex.homOfLE (le_sup_right : SSet.Subcomplex.range d0 ≤ S))).app Q.obj ≫
          (MonoidalClosed.unitIsoSelf Q.obj).hom)
      inv := MonoidalClosed.curry
        { app := fun U ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun U V f ↦ by
            ext ⟨⟨x, hx⟩, q1, q2⟩
            rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
            · have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := by
                rw [← hy]; exact hd1_val U y
              have hfx0 : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0 := by
                have := ConcreteCategory.congr_hom (d1.naturality f) y
                change (Δ[1] : SSet.{u}).map f (d1.app U y) = d1.app V ((𝟙_ SSet.{u}).map f y) at this
                rw [← hy, this]; exact hd1_val V _
              change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0
                then Q.obj.map f q1 else Q.obj.map f q2) =
                Q.obj.map f (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then q1 else q2)
              rw [hx0, hfx0]; simp
            · have hx1 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 1 := by
                rw [← hy]; exact hd0_val U y
              have hfx1 : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 1 := by
                have := ConcreteCategory.congr_hom (d0.naturality f) y
                change (Δ[1] : SSet.{u}).map f (d0.app U y) = d0.app V ((𝟙_ SSet.{u}).map f y) at this
                rw [← hy, this]; exact hd0_val V _
              change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0
                then Q.obj.map f q1 else Q.obj.map f q2) =
                Q.obj.map f (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then q1 else q2)
              rw [hx1, hfx1]; simp }
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
        rintro ⟨⟨x, hx⟩, f⟩
        rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
        · have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := by
            rw [← hy]; exact hd1_val U y
          have hx_eq : (⟨x, Or.inl ⟨y, hy⟩⟩ : (S : SSet.{u}).obj U) =
              ⟨d1.app U PUnit.unit, Or.inl ⟨PUnit.unit, rfl⟩⟩ := Subtype.ext hy.symm
          change (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0
            then _ else _) =
            (MonoidalClosed.uncurry (𝟙 ((ihom (S : SSet.{u})).obj Q.obj))).app U
              (⟨x, Or.inl ⟨y, hy⟩⟩, f)
          rw [hx0]; simp only [↓reduceIte]; rw [hx_eq]
          rfl
        · have hx1 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 1 := by
            rw [← hy]; exact hd0_val U y
          have hx_eq : (⟨x, Or.inr ⟨y, hy⟩⟩ : (S : SSet.{u}).obj U) =
              ⟨d0.app U PUnit.unit, Or.inr ⟨PUnit.unit, rfl⟩⟩ := Subtype.ext hy.symm
          change (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0
            then _ else _) =
            (MonoidalClosed.uncurry (𝟙 ((ihom (S : SSet.{u})).obj Q.obj))).app U
              (⟨x, Or.inr ⟨y, hy⟩⟩, f)
          rw [hx1]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; rw [hx_eq]
          rfl
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
            ← Category.assoc, ← Iso.eq_comp_inv]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left]
          change _ = (𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.fst Q.obj Q.obj) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom)
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, q1, q2⟩
          rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
            ← Category.assoc, ← Iso.eq_comp_inv]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left]
          change _ = (𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.snd Q.obj Q.obj) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom)
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, q1, q2⟩
          rfl }
  have hfac : (functorQCatRestriction S.ι Q).hom ≫ hiso.hom =
      CartesianMonoidalCategory.lift (qcatArrowDom Q).hom (qcatArrowCod Q).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      rw [hdom_eq, ← Category.assoc]
      change ((MonoidalClosed.pre S.ι).app Q.obj ≫
        (MonoidalClosed.pre (SSet.Subcomplex.toRange d1 ≫
          SSet.Subcomplex.homOfLE (le_sup_left : SSet.Subcomplex.range d1 ≤ S))).app Q.obj) ≫ _ = _
      rw [monoidalClosed_pre_comp_app]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      rw [hcod_eq, ← Category.assoc]
      change ((MonoidalClosed.pre S.ι).app Q.obj ≫
        (MonoidalClosed.pre (SSet.Subcomplex.toRange d0 ≫
          SSet.Subcomplex.homOfLE (le_sup_right : SSet.Subcomplex.range d0 ≤ S))).app Q.obj) ≫ _ = _
      rw [monoidalClosed_pre_comp_app]
      rfl
  rw [← hfac]
  exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction S.ι Q)
    (qcatIsofibration_of_iso hiso)

/-- For any `L : A ⟶ B` in `SSet.QCat`, the second projection `(qcatCommaSnd L).hom` is a
`QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCommaSnd {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    QCatIsofibration (qcatCommaSnd L).hom := by
  let pB := CartesianMonoidalCategory.lift (qcatArrowDom B).hom (qcatArrowCod B).hom
  have hpB : QCatIsofibration pB := qcatIsofibration_qcatArrowDomCod B
  let fstMap : (qcatComma L).obj ⟶ A.obj ⊗ B.obj :=
    CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom
  have hfstMap_fst : fstMap ≫ CartesianMonoidalCategory.fst A.obj B.obj = (qcatCommaFst L).hom :=
    CartesianMonoidalCategory.lift_fst _ _
  have hfstMap_snd : fstMap ≫ CartesianMonoidalCategory.snd A.obj B.obj = (qcatCommaSnd L).hom :=
    CartesianMonoidalCategory.lift_snd _ _
  have hpb : IsPullback fstMap (qcatCommaArrow L).hom (L.hom ▷ B.obj) pB := by
    have hcomm : fstMap ≫ (L.hom ▷ B.obj) = (qcatCommaArrow L).hom ≫ pB := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
          hfstMap_fst, Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, hfstMap_snd,
          Category.assoc, CartesianMonoidalCategory.lift_snd]
        rfl
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s ↦
      Limits.pullback.lift (s.fst ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.snd (by
        have hw := congrArg (· ≫ CartesianMonoidalCategory.fst B.obj B.obj) s.condition
        simpa [pB, Category.assoc] using hw))
      (fun s ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · change Limits.pullback.lift _ _ _ ≫ fstMap ≫ CartesianMonoidalCategory.fst A.obj B.obj = _
          rw [hfstMap_fst]
          exact Limits.pullback.lift_fst _ _ _
        · change Limits.pullback.lift _ _ _ ≫ fstMap ≫ CartesianMonoidalCategory.snd A.obj B.obj = _
          rw [hfstMap_snd]
          change Limits.pullback.lift _ _ _ ≫
              Limits.pullback.snd L.hom (qcatArrowDom B).hom ≫ (qcatArrowCod B).hom =
            s.fst ≫ CartesianMonoidalCategory.snd A.obj B.obj
          rw [← Category.assoc, Limits.pullback.lift_snd]
          have hw := congrArg (· ≫ CartesianMonoidalCategory.snd B.obj B.obj) s.condition
          simpa [pB, Category.assoc] using hw.symm)
      (fun s ↦ Limits.pullback.lift_snd _ _ _)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · change m ≫ fstMap = s.fst at hm1
          have := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) hm1
          rw [Category.assoc, hfstMap_fst] at this
          exact this.trans (Limits.pullback.lift_fst _ _ _).symm
        · exact hm2.trans (Limits.pullback.lift_snd _ _ _).symm))
  have hfst : QCatIsofibration fstMap := qcatIsofibration_of_isPullback hpb hpB
  have hsnd : QCatIsofibration (CartesianMonoidalCategory.snd A.obj B.obj) := by
    have hpb2 : IsPullback (CartesianMonoidalCategory.snd A.obj B.obj)
        (CartesianMonoidalCategory.fst A.obj B.obj)
        (CartesianMonoidalCategory.toUnit B.obj)
        (CartesianMonoidalCategory.toUnit A.obj) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (CartesianMonoidalCategory.toUnit_unique _ _)
        (fun s ↦ CartesianMonoidalCategory.lift s.snd s.fst)
        (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun s m hm1 hm2 ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · exact hm2.trans (CartesianMonoidalCategory.lift_fst _ _).symm
          · exact hm1.trans (CartesianMonoidalCategory.lift_snd _ _).symm))
    exact qcatIsofibration_of_isPullback hpb2 (qcatIsofibration_toUnit A)
  have hcomp : fstMap ≫ CartesianMonoidalCategory.snd A.obj B.obj = (qcatCommaSnd L).hom := by
    simp [fstMap]
  rw [← hcomp]
  exact qcatIsofibration_comp hfst hsnd

/-- For any `R : B ⟶ A` in `SSet.QCat`, the first projection `(qcatCocommaFst R).hom` is a
`QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCocommaFst {A B : SSet.QCat.{u}} (R : B ⟶ A) :
    QCatIsofibration (qcatCocommaFst R).hom := by
  let pA := CartesianMonoidalCategory.lift (qcatArrowDom A).hom (qcatArrowCod A).hom
  have hpA : QCatIsofibration pA := qcatIsofibration_qcatArrowDomCod A
  let fstMap : (qcatCocomma R).obj ⟶ A.obj ⊗ B.obj :=
    CartesianMonoidalCategory.lift (qcatCocommaFst R).hom (qcatCocommaSnd R).hom
  have hfstMap_fst : fstMap ≫ CartesianMonoidalCategory.fst A.obj B.obj = (qcatCocommaFst R).hom :=
    CartesianMonoidalCategory.lift_fst _ _
  have hfstMap_snd : fstMap ≫ CartesianMonoidalCategory.snd A.obj B.obj = (qcatCocommaSnd R).hom :=
    CartesianMonoidalCategory.lift_snd _ _
  have hpb : IsPullback fstMap (qcatCocommaArrow R).hom (A.obj ◁ R.hom) pA := by
    have hcomm : fstMap ≫ (A.obj ◁ R.hom) = (qcatCocommaArrow R).hom ≫ pA := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, hfstMap_fst,
          Category.assoc, CartesianMonoidalCategory.lift_fst]
        rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          hfstMap_snd, Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact (Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)).symm
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s ↦
      Limits.pullback.lift s.snd (s.fst ≫ CartesianMonoidalCategory.snd A.obj B.obj) (by
        have hw := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
        simpa [pA, Category.assoc] using hw.symm))
      (fun s ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · change Limits.pullback.lift _ _ _ ≫ fstMap ≫ CartesianMonoidalCategory.fst A.obj B.obj = _
          rw [hfstMap_fst]
          change Limits.pullback.lift _ _ _ ≫
              Limits.pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowDom A).hom =
            s.fst ≫ CartesianMonoidalCategory.fst A.obj B.obj
          rw [← Category.assoc, Limits.pullback.lift_fst]
          have hw := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
          simpa [pA, Category.assoc] using hw.symm
        · change Limits.pullback.lift _ _ _ ≫ fstMap ≫ CartesianMonoidalCategory.snd A.obj B.obj = _
          rw [hfstMap_snd]
          exact Limits.pullback.lift_snd _ _ _)
      (fun s ↦ Limits.pullback.lift_fst _ _ _)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · exact hm2.trans (Limits.pullback.lift_fst _ _ _).symm
        · change m ≫ fstMap = s.fst at hm1
          have := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj B.obj) hm1
          rw [Category.assoc, hfstMap_snd] at this
          exact this.trans (Limits.pullback.lift_snd _ _ _).symm))
  have hfst : QCatIsofibration fstMap := qcatIsofibration_of_isPullback hpb hpA
  have hproj : QCatIsofibration (CartesianMonoidalCategory.fst A.obj B.obj) := by
    have hpb2 : IsPullback (CartesianMonoidalCategory.fst A.obj B.obj)
        (CartesianMonoidalCategory.snd A.obj B.obj)
        (CartesianMonoidalCategory.toUnit A.obj)
        (CartesianMonoidalCategory.toUnit B.obj) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (CartesianMonoidalCategory.toUnit_unique _ _)
        (fun s ↦ CartesianMonoidalCategory.lift s.fst s.snd)
        (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s m hm1 hm2 ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · exact hm1.trans (CartesianMonoidalCategory.lift_fst _ _).symm
          · exact hm2.trans (CartesianMonoidalCategory.lift_snd _ _).symm))
    exact qcatIsofibration_of_isPullback hpb2 (qcatIsofibration_toUnit B)
  have hcomp : fstMap ≫ CartesianMonoidalCategory.fst A.obj B.obj = (qcatCocommaFst R).hom := by
    simp [fstMap]
  rw [← hcomp]
  exact qcatIsofibration_comp hfst hproj

/-- Pushout-product isofibration lemma: for any two monomorphisms `i : K ⟶ L` and `j : A ⟶ C`
of simplicial sets and any quasicategory `Q`, the pullback-hom map
`Q^{L ⊗ C} ⟶ Q^{L ⊗ A} ×_{Q^{K ⊗ A}} Q^{K ⊗ C}` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_pushoutProduct_restriction
    {K L A C P : SSet.{u}} (i : K ⟶ L) (j : A ⟶ C) [Mono i] [Mono j] (Q : SSet.QCat.{u})
    {fst : P ⟶ (ihom (L ⊗ A)).obj Q.obj} {snd : P ⟶ (ihom (K ⊗ C)).obj Q.obj}
    (hpb : IsPullback fst snd
      ((MonoidalClosed.pre (i ▷ A)).app Q.obj)
      ((MonoidalClosed.pre (K ◁ j)).app Q.obj)) :
    QCatIsofibration
      (hpb.lift ((MonoidalClosed.pre (L ◁ j)).app Q.obj) ((MonoidalClosed.pre (i ▷ C)).app Q.obj) (by
        rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app]
        rw [MonoidalCategory.whisker_exchange i j])) := by
  classical
  let S : (L ⊗ C).Subcomplex :=
    SSet.Subcomplex.range (L ◁ j) ⊔ SSet.Subcomplex.range (i ▷ C)
  let toS₁ : L ⊗ A ⟶ (S : SSet.{u}) :=
    SSet.Subcomplex.toRange (L ◁ j) ≫
      SSet.Subcomplex.homOfLE (le_sup_left : SSet.Subcomplex.range (L ◁ j) ≤ S)
  let toS₂ : K ⊗ C ⟶ (S : SSet.{u}) :=
    SSet.Subcomplex.toRange (i ▷ C) ≫
      SSet.Subcomplex.homOfLE (le_sup_right : SSet.Subcomplex.range (i ▷ C) ≤ S)
  have hsqS : (i ▷ A) ≫ toS₁ = (K ◁ j) ≫ toS₂ := by
    apply (CategoryTheory.cancel_mono S.ι).1
    rw [Category.assoc, Category.assoc]
    change (i ▷ A) ≫ (L ◁ j) = (K ◁ j) ≫ (i ▷ C)
    exact MonoidalCategory.whisker_exchange i j
  have hi_inj : ∀ (U : SimplexCategoryᵒᵖ), Function.Injective (i.app U) :=
    fun U ↦ (CategoryTheory.mono_iff_injective (i.app U)).1 inferInstance
  have hj_inj : ∀ (U : SimplexCategoryᵒᵖ), Function.Injective (j.app U) :=
    fun U ↦ (CategoryTheory.mono_iff_injective (j.app U)).1 inferInstance
  have hpbS : IsPullback ((MonoidalClosed.pre toS₁).app Q.obj)
      ((MonoidalClosed.pre toS₂).app Q.obj)
      ((MonoidalClosed.pre (i ▷ A)).app Q.obj)
      ((MonoidalClosed.pre (K ◁ j)).app Q.obj) := by
    have hcommS : (MonoidalClosed.pre toS₁).app Q.obj ≫ (MonoidalClosed.pre (i ▷ A)).app Q.obj =
        (MonoidalClosed.pre toS₂).app Q.obj ≫ (MonoidalClosed.pre (K ◁ j)).app Q.obj := by
      rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app, hsqS]
    let liftS : ∀ (s : PullbackCone ((MonoidalClosed.pre (i ▷ A)).app Q.obj)
        ((MonoidalClosed.pre (K ◁ j)).app Q.obj)), (S : SSet.{u}) ⊗ s.pt ⟶ Q.obj := fun s ↦
      { app := fun U ↦ TypeCat.ofHom fun p ↦
          if h : ∃ a : A.obj U, j.app U a = p.1.1.2 then
            (MonoidalClosed.uncurry s.fst).app U ((p.1.1.1, h.choose), p.2)
          else
            let hk : ∃ k : K.obj U, i.app U k = p.1.1.1 := by
              rcases p.1.2 with ⟨⟨l, a⟩, hla⟩ | ⟨⟨k, c⟩, hkc⟩
              · exact absurd ⟨a, congrArg Prod.snd hla⟩ h
              · exact ⟨k, congrArg Prod.fst hkc⟩
            (MonoidalClosed.uncurry s.snd).app U ((hk.choose, p.1.1.2), p.2)
        naturality := fun U V f ↦ by
            ext ⟨⟨⟨l, c⟩, hx⟩, z⟩
            have hcond := congrArg MonoidalClosed.uncurry s.condition
            rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at hcond
            have hagree : ∀ (W : SimplexCategoryᵒᵖ) (k : K.obj W) (a : A.obj W) (w : s.pt.obj W),
                (MonoidalClosed.uncurry s.fst).app W ((i.app W k, a), w) =
                (MonoidalClosed.uncurry s.snd).app W ((k, j.app W a), w) := fun W k a w ↦
              ConcreteCategory.congr_hom (NatTrans.congr_app hcond W)
                (((k, a), w) : ((K ⊗ A) ⊗ s.pt).obj W)
            have hj_nat : ∀ (a : A.obj U), C.map f (j.app U a) = j.app V (A.map f a) := fun a ↦
              ConcreteCategory.congr_hom (j.naturality f).symm a
            have hi_nat : ∀ (k : K.obj U), L.map f (i.app U k) = i.app V (K.map f k) := fun k ↦
              ConcreteCategory.congr_hom (i.naturality f).symm k
            rcases hx with ⟨⟨l', a'⟩, hla⟩ | ⟨⟨k', c'⟩, hkc⟩
            · have hl : l' = l := congrArg Prod.fst hla
              have hc : j.app U a' = c := congrArg Prod.snd hla
              have h1 : ∃ a : A.obj U, j.app U a = c := ⟨a', hc⟩
              have h2 : ∃ a : A.obj V, j.app V a = C.map f c :=
                ⟨A.map f a', by rw [← hc, hj_nat a']⟩
              change (if h : ∃ a : A.obj V, j.app V a = C.map f c then
                  (MonoidalClosed.uncurry s.fst).app V ((L.map f l, h.choose), s.pt.map f z)
                else _) =
                Q.obj.map f (if h : ∃ a : A.obj U, j.app U a = c then
                  (MonoidalClosed.uncurry s.fst).app U ((l, h.choose), z)
                else _)
              simp only [h1, h2, ↓reduceDIte]
              have ha1 : h1.choose = a' := hj_inj U (h1.choose_spec.trans hc.symm)
              have ha2 : h2.choose = A.map f a' :=
                hj_inj V (h2.choose_spec.trans (by rw [← hc, hj_nat a']))
              rw [ha1, ha2]
              exact ConcreteCategory.congr_hom
                ((MonoidalClosed.uncurry s.fst).naturality f)
                (((l, a'), z) : ((L ⊗ A) ⊗ s.pt).obj U)
            · have hk : i.app U k' = l := congrArg Prod.fst hkc
              have hc : c' = c := congrArg Prod.snd hkc
              change (if h : ∃ a : A.obj V, j.app V a = C.map f c then
                  (MonoidalClosed.uncurry s.fst).app V ((L.map f l, h.choose), s.pt.map f z)
                else
                  let hkV : ∃ k : K.obj V, i.app V k = L.map f l := _
                  (MonoidalClosed.uncurry s.snd).app V ((hkV.choose, C.map f c), s.pt.map f z)) =
                Q.obj.map f (if h : ∃ a : A.obj U, j.app U a = c then
                  (MonoidalClosed.uncurry s.fst).app U ((l, h.choose), z)
                else
                  let hkU : ∃ k : K.obj U, i.app U k = l := _
                  (MonoidalClosed.uncurry s.snd).app U ((hkU.choose, c), z))
              by_cases h1 : ∃ a : A.obj U, j.app U a = c
              · obtain ⟨a₁, ha₁⟩ := h1
                have h1' : ∃ a : A.obj U, j.app U a = c := ⟨a₁, ha₁⟩
                have h2 : ∃ a : A.obj V, j.app V a = C.map f c :=
                  ⟨A.map f a₁, by rw [← ha₁, hj_nat a₁]⟩
                simp only [h1', h2, ↓reduceDIte]
                have ha1_eq : h1'.choose = a₁ := hj_inj U (h1'.choose_spec.trans ha₁.symm)
                have ha2 : h2.choose = A.map f a₁ :=
                  hj_inj V (h2.choose_spec.trans (by rw [← ha₁, hj_nat a₁]))
                rw [ha1_eq, ha2]
                exact ConcreteCategory.congr_hom
                  ((MonoidalClosed.uncurry s.fst).naturality f)
                  (((l, a₁), z) : ((L ⊗ A) ⊗ s.pt).obj U)
              · by_cases h2 : ∃ a : A.obj V, j.app V a = C.map f c
                · simp only [h1, h2, ↓reduceDIte]
                  have hk1 : ∀ (p : ∃ k : K.obj U, i.app U k = l), p.choose = k' :=
                    fun p ↦ hi_inj U (p.choose_spec.trans hk.symm)
                  simp only [hk1]
                  have hli : L.map f l = i.app V (K.map f k') := by rw [← hk, hi_nat k']
                  rw [hli, hagree V (K.map f k') h2.choose (s.pt.map f z), h2.choose_spec]
                  exact ConcreteCategory.congr_hom
                    ((MonoidalClosed.uncurry s.snd).naturality f)
                    (((k', c), z) : ((K ⊗ C) ⊗ s.pt).obj U)
                · simp only [h1, h2, ↓reduceDIte]
                  have hnat := ConcreteCategory.congr_hom
                    ((MonoidalClosed.uncurry s.snd).naturality f)
                    (((k', c), z) : ((K ⊗ C) ⊗ s.pt).obj U)
                  have hk1 : ∀ (p : ∃ k : K.obj U, i.app U k = l), p.choose = k' :=
                    fun p ↦ hi_inj U (p.choose_spec.trans hk.symm)
                  have hk2 : ∀ (p : ∃ k : K.obj V, i.app V k = L.map f l),
                      p.choose = K.map f k' := fun p ↦
                    hi_inj V (p.choose_spec.trans (by rw [← hk, hi_nat k']))
                  simp only [hk1, hk2]
                  exact hnat }
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcommS
      (fun s ↦ MonoidalClosed.curry (liftS s))
      (fun s ↦ by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
        rintro ⟨⟨l, a⟩, z⟩
        have h1 : ∃ a' : A.obj U, j.app U a' = j.app U a := ⟨a, rfl⟩
        change (if h : ∃ a' : A.obj U, j.app U a' = j.app U a then
            (MonoidalClosed.uncurry s.fst).app U ((l, h.choose), z)
          else _) = _
        simp only [h1, ↓reduceDIte, hj_inj U h1.choose_spec])
      (fun s ↦ by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
        rintro ⟨⟨k, c⟩, z⟩
        change (if h : ∃ a : A.obj U, j.app U a = c then
            (MonoidalClosed.uncurry s.fst).app U ((i.app U k, h.choose), z)
          else
            let hk : ∃ k' : K.obj U, i.app U k' = i.app U k := _
            (MonoidalClosed.uncurry s.snd).app U ((hk.choose, c), z)) = _
        by_cases h1 : ∃ a : A.obj U, j.app U a = c
        · simp only [h1, ↓reduceDIte]
          have hcond := congrArg MonoidalClosed.uncurry s.condition
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at hcond
          have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hcond U)
            (((k, h1.choose), z) : ((K ⊗ A) ⊗ s.pt).obj U)
          change (MonoidalClosed.uncurry s.fst).app U ((i.app U k, h1.choose), z) =
            (MonoidalClosed.uncurry s.snd).app U ((k, j.app U h1.choose), z) at hpt
          rw [hpt, h1.choose_spec]
        · simp only [h1, ↓reduceDIte]
          have hk : ∀ (p : ∃ k' : K.obj U, i.app U k' = i.app U k), p.choose = k :=
            fun p ↦ hi_inj U p.choose_spec
          simp only [hk])
      (fun s m hm1 hm2 ↦ by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
        rintro ⟨⟨⟨l, c⟩, hx⟩, z⟩
        change m ≫ (MonoidalClosed.pre toS₁).app Q.obj = s.fst at hm1
        change m ≫ (MonoidalClosed.pre toS₂).app Q.obj = s.snd at hm2
        have hm1' := congrArg MonoidalClosed.uncurry hm1
        rw [MonoidalClosed.uncurry_pre_app] at hm1'
        have hm2' := congrArg MonoidalClosed.uncurry hm2
        rw [MonoidalClosed.uncurry_pre_app] at hm2'
        change (MonoidalClosed.uncurry m).app U (⟨(l, c), hx⟩, z) =
          if h : ∃ a : A.obj U, j.app U a = c then _ else _
        by_cases h1 : ∃ a : A.obj U, j.app U a = c
        · simp only [h1, ↓reduceDIte]
          have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hm1' U)
            (((l, h1.choose), z) : ((L ⊗ A) ⊗ s.pt).obj U)
          have hx_eq : (⟨(l, c), hx⟩ : (S : SSet.{u}).obj U) = toS₁.app U (l, h1.choose) := by
            apply Subtype.ext; exact Prod.ext rfl h1.choose_spec.symm
          rw [hx_eq]; exact hpt
        · simp only [h1, ↓reduceDIte]
          have hk : ∃ k : K.obj U, i.app U k = l := by
            rcases hx with ⟨⟨l', a'⟩, hla⟩ | ⟨⟨k', c'⟩, hkc⟩
            · exact absurd ⟨a', congrArg Prod.snd hla⟩ h1
            · exact ⟨k', congrArg Prod.fst hkc⟩
          have hk_eq : ∀ (p : ∃ k : K.obj U, i.app U k = l), p.choose = hk.choose :=
            fun p ↦ hi_inj U (p.choose_spec.trans hk.choose_spec.symm)
          simp only [hk_eq]
          have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hm2' U)
            (((hk.choose, c), z) : ((K ⊗ C) ⊗ s.pt).obj U)
          have hx_eq : (⟨(l, c), hx⟩ : (S : SSet.{u}).obj U) = toS₂.app U (hk.choose, c) := by
            apply Subtype.ext; exact Prod.ext hk.choose_spec.symm rfl
          rw [hx_eq]; exact hpt))
  let eIso : (ihom (S : SSet.{u})).obj Q.obj ≅ P :=
    IsLimit.conePointUniqueUpToIso hpbS.isLimit hpb.isLimit
  have heIso_fst : eIso.hom ≫ fst = (MonoidalClosed.pre toS₁).app Q.obj :=
    IsLimit.conePointUniqueUpToIso_hom_comp hpbS.isLimit hpb.isLimit WalkingCospan.left
  have heIso_snd : eIso.hom ≫ snd = (MonoidalClosed.pre toS₂).app Q.obj :=
    IsLimit.conePointUniqueUpToIso_hom_comp hpbS.isLimit hpb.isLimit WalkingCospan.right
  have hfac : (functorQCatRestriction S.ι Q).hom ≫ eIso.hom =
      hpb.lift ((MonoidalClosed.pre (L ◁ j)).app Q.obj) ((MonoidalClosed.pre (i ▷ C)).app Q.obj)
        (by rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app,
              MonoidalCategory.whisker_exchange i j]) := by
    apply hpb.hom_ext
    · rw [Category.assoc, heIso_fst, hpb.lift_fst]
      exact monoidalClosed_pre_comp_app toS₁ S.ι
    · rw [Category.assoc, heIso_snd, hpb.lift_snd]
      exact monoidalClosed_pre_comp_app toS₂ S.ι
  rw [← hfac]
  exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction S.ι Q)
    (qcatIsofibration_of_iso eIso)

/-- Given a `2`-simplex `τ` in `(ihom Z.obj).obj W.obj` whose faces are `d₂ τ = a₁`, `d₀ τ = a₂`,
and `d₁ τ = a₁₂`, the `2`-cell represented by `a₁₂` is the vertical composite of those represented
by `a₁` and `a₂`. -/
private lemma edgeHomotopyClass_eq_comp_of_twoSimplex {X : SSet.{u}} [SSet.Quasicategory X]
    {x y z : X _⦋0⦌} (e₁ : SSet.Edge x y) (e₂ : SSet.Edge y z) (e₁₂ : SSet.Edge x z)
    (τ : X _⦋2⦌) (hd2 : X.δ (2 : Fin 3) τ = e₁.edge)
    (hd0 : X.δ (0 : Fin 3) τ = e₂.edge) (hd1 : X.δ (1 : Fin 3) τ = e₁₂.edge) :
    edgeHomotopyClass e₁₂ = edgeHomotopyClass e₁ ≫ edgeHomotopyClass e₂ :=
  (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    ({ simplex := τ, d₂ := hd2, d₀ := hd0, d₁ := hd1 } :
      SSet.Truncated.Edge.CompStruct e₁.toTruncated e₂.toTruncated e₁₂.toTruncated)).symm

private lemma twoCellOfQCatArrow_eq_comp_of_twoSimplex
    {Z W : SSet.QCat.{u}} (a₁ a₂ a₁₂ : Z ⟶ qcatArrow W)
    (hmid : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowDom W)
    (hdom : a₁₂ ≫ qcatArrowDom W = a₁ ≫ qcatArrowDom W)
    (hcod : a₁₂ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W)
    (τ : ((ihom Z.obj).obj W.obj) _⦋2⦌)
    (hd2 : ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) τ = qcatArrowToEdgeSimplex a₁)
    (hd0 : ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) τ = qcatArrowToEdgeSimplex a₂)
    (hd1 : ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) τ = qcatArrowToEdgeSimplex a₁₂) :
    twoCellOfQCatArrow a₁₂ =
      eqToHom hdom ≫ (twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂) ≫
        eqToHom hcod.symm := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  have hmid_v : SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowCod W).hom) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₂ ≫ qcatArrowDom W).hom) := by
    rw [hmid]
  have hdom_v : SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₁₂ ≫ qcatArrowDom W).hom) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₁ ≫ qcatArrowDom W).hom) := by
    rw [hdom]
  have hcod_v : SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₁₂ ≫ qcatArrowCod W).hom) =
      SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' (a₂ ≫ qcatArrowCod W).hom) := by
    rw [hcod]
  let e₁ := qcatArrowToEdge a₁
  let e₂ := SSet.Edge.castEndpoints hmid_v rfl (qcatArrowToEdge a₂)
  let e₁₂ := SSet.Edge.castEndpoints hdom_v.symm hcod_v.symm (qcatArrowToEdge a₁₂)
  have hcs : edgeHomotopyClass e₁₂ = edgeHomotopyClass e₁ ≫ edgeHomotopyClass e₂ :=
    edgeHomotopyClass_eq_comp_of_twoSimplex e₁ e₂ e₁₂ τ hd2
      (hd0.trans (castEndpoints_edge hmid_v rfl (qcatArrowToEdge a₂)).symm)
      (hd1.trans (castEndpoints_edge hdom_v.symm hcod_v.symm (qcatArrowToEdge a₁₂)).symm)
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  apply eq_of_heq
  have h1 : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (twoCellOfQCatArrow a₁₂))
      (edgeHomotopyClass e₁₂) :=
    (edgeHomotopyClass_castEndpoints_heq hdom_v.symm hcod_v.symm (qcatArrowToEdge a₁₂)).symm
  have h2 : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (eqToHom hdom ≫
        (twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂) ≫
        eqToHom hcod.symm))
      (edgeHomotopyClass e₁ ≫ edgeHomotopyClass e₂) := by
    have hcast : ∀ {p₁ p₂ q₁ q₂ : Z ⟶ W} (hp : p₁ = p₂) (hq : q₁ = q₂) (θ : p₂ ⟶ q₁),
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom hp ≫ θ ≫ eqToHom hq))
          (CategoryTheory.CatEnrichedOrdinary.Hom.base θ) := by
      rintro _ _ _ _ rfl rfl θ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    refine (hcast _ _ _).trans ?_
    have hmid_heq : ∀ {p q r s : Z ⟶ W} (hm : q = r) (θ₁ : p ⟶ q) (θ₂ : r ⟶ s)
        (e₁' : SSet.Edge (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' p.hom))
          (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' q.hom)))
        (e₂' : SSet.Edge (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' r.hom))
          (SSet.unitHomEquiv ((ihom Z.obj).obj W.obj) (MonoidalClosed.curry' s.hom))),
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base θ₁)
          (edgeHomotopyClass e₁') →
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base θ₂)
          (edgeHomotopyClass e₂') →
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (θ₁ ≫ eqToHom hm ≫ θ₂))
          (edgeHomotopyClass e₁' ≫
            edgeHomotopyClass (SSet.Edge.castEndpoints (by rw [hm]) rfl e₂')) := by
      rintro _ _ _ _ rfl θ₁ θ₂ e₁' e₂' h₁ h₂
      simp only [eqToHom_refl, Category.id_comp]
      have hce : SSet.Edge.castEndpoints rfl rfl e₂' = e₂' := by ext; rfl
      rw [hce]
      have h₁' := eq_of_heq h₁
      have h₂' := eq_of_heq h₂
      exact heq_of_eq (by
        change CategoryTheory.CatEnrichedOrdinary.Hom.base θ₁ ≫
          CategoryTheory.CatEnrichedOrdinary.Hom.base θ₂ = _
        rw [h₁', h₂'])
    exact hmid_heq hmid (twoCellOfQCatArrow a₁) (twoCellOfQCatArrow a₂)
      e₁ (qcatArrowToEdge a₂) HEq.rfl HEq.rfl
  exact h1.trans ((heq_of_eq hcs).trans h2.symm)

/-- Helper: compose two composable arrow morphisms `a₁, a₂ : Z ⟶ qcatArrow W` via an inner
`2`-horn filler `τ₁` in `(ihom Z.obj).obj W.obj`, producing a composite arrow morphism `a₁₂`
whose represented `2`-cell equals `twoCell(a₁) ≫ twoCell(a₂)`. -/
private theorem exists_twoSimplex_comp_witness
    {Z W : SSet.QCat.{u}} (a₁ a₂ : Z ⟶ qcatArrow W)
    (hmid : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowDom W) :
    ∃ (τ₁ : ((ihom Z.obj).obj W.obj) _⦋2⦌) (a₁₂ : Z ⟶ qcatArrow W)
      (hdom : a₁₂ ≫ qcatArrowDom W = a₁ ≫ qcatArrowDom W)
      (hcod : a₁₂ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W),
      ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) τ₁ = qcatArrowToEdgeSimplex a₁ ∧
      ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) τ₁ = qcatArrowToEdgeSimplex a₂ ∧
      ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) τ₁ = qcatArrowToEdgeSimplex a₁₂ ∧
      twoCellOfQCatArrow a₁₂ =
        eqToHom hdom ≫ (twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂) ≫
          eqToHom hcod.symm := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  let X := (ihom Z.obj).obj W.obj
  let h21 : (Λ[2, 1] : SSet.{u}) ⟶ X :=
    SSet.horn₂₁.isPushout.desc
      (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₁))
      (SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₂))
      (by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_local, yonedaEquiv_delta_comp_local,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          qcatArrowToEdgeSimplex_tgt, qcatArrowToEdgeSimplex_src, hmid])
  obtain ⟨τ₁Map, hτ₁Map⟩ := SSet.Quasicategory.hornFilling (by simp) (by simp) h21
  let τ₁ : X _⦋2⦌ := SSet.yonedaEquiv τ₁Map
  have hτ₁_d0 : X.δ (0 : Fin 3) τ₁ = qcatArrowToEdgeSimplex a₂ := by
    have h := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hτ₁Map
    have h' : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ₁Map =
        SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₂) := by
      simpa [h21, ← Category.assoc] using h.symm
    have h2 := congrArg SSet.yonedaEquiv h'
    rw [Equiv.apply_symm_apply] at h2
    simpa [τ₁, yonedaEquiv_delta_comp_local] using h2
  have hτ₁_d2 : X.δ (2 : Fin 3) τ₁ = qcatArrowToEdgeSimplex a₁ := by
    have h := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hτ₁Map
    have h' : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ₁Map =
        SSet.yonedaEquiv.symm (qcatArrowToEdgeSimplex a₁) := by
      simpa [h21, ← Category.assoc] using h.symm
    have h2 := congrArg SSet.yonedaEquiv h'
    rw [Equiv.apply_symm_apply] at h2
    simpa [τ₁, yonedaEquiv_delta_comp_local] using h2
  let a₁₂ : Z ⟶ qcatArrow W := qcatArrowOfEdgeSimplex (X.δ (1 : Fin 3) τ₁)
  have ha₁₂_edge : qcatArrowToEdgeSimplex a₁₂ = X.δ (1 : Fin 3) τ₁ :=
    qcatArrowToEdgeSimplex_ofEdgeSimplex (X.δ (1 : Fin 3) τ₁)
  have ha₁₂_dom : a₁₂ ≫ qcatArrowDom W = a₁ ≫ qcatArrowDom W := by
    have hsrc : X.δ (1 : Fin 2) (qcatArrowToEdgeSimplex a₁₂) =
        X.δ (1 : Fin 2) (qcatArrowToEdgeSimplex a₁) := by
      rw [ha₁₂_edge, ← hτ₁_d2]
      exact (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl τ₁).symm
    rw [qcatArrowToEdgeSimplex_src, qcatArrowToEdgeSimplex_src] at hsrc
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact MonoidalClosed.curry'_injective (SSet.unitHomEquiv X |>.injective hsrc)
  have ha₁₂_cod : a₁₂ ≫ qcatArrowCod W = a₂ ≫ qcatArrowCod W := by
    have htgt : X.δ (0 : Fin 2) (qcatArrowToEdgeSimplex a₁₂) =
        X.δ (0 : Fin 2) (qcatArrowToEdgeSimplex a₂) := by
      rw [ha₁₂_edge, ← hτ₁_d0]
      exact X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl τ₁
    rw [qcatArrowToEdgeSimplex_tgt, qcatArrowToEdgeSimplex_tgt] at htgt
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact MonoidalClosed.curry'_injective (SSet.unitHomEquiv X |>.injective htgt)
  exact ⟨τ₁, a₁₂, ha₁₂_dom, ha₁₂_cod, hτ₁_d2, hτ₁_d0, ha₁₂_edge.symm,
    twoCellOfQCatArrow_eq_comp_of_twoSimplex a₁ a₂ a₁₂ hmid ha₁₂_dom ha₁₂_cod
      τ₁ hτ₁_d2 hτ₁_d0 ha₁₂_edge.symm⟩

/-- Given three arrow morphisms `a₁, a₂, a₃ : Z ⟶ qcatArrow W` forming a composable triangle
whose represented `2`-cells satisfy `twoCell(a₁) ≫ twoCell(a₂) = twoCell(a₃)`, there exists a
`2`-simplex `σ` in `(ihom Z.obj).obj W.obj` with `d₂ σ = a₁`, `d₀ σ = a₂`, and `d₁ σ = a₃`. -/
private theorem exists_twoSimplex_of_twoCell_comp
    {Z W : SSet.QCat.{u}} (a₁ a₂ a₃ : Z ⟶ qcatArrow W)
    (hmid : a₁ ≫ qcatArrowCod W = a₂ ≫ qcatArrowDom W)
    (hdom : a₁ ≫ qcatArrowDom W = a₃ ≫ qcatArrowDom W)
    (hcod : a₂ ≫ qcatArrowCod W = a₃ ≫ qcatArrowCod W)
    (hcell : twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂ =
      eqToHom hdom ≫ twoCellOfQCatArrow a₃ ≫ eqToHom hcod.symm) :
    ∃ σ : ((ihom Z.obj).obj W.obj) _⦋2⦌,
      ((ihom Z.obj).obj W.obj).δ (2 : Fin 3) σ = qcatArrowToEdgeSimplex a₁ ∧
      ((ihom Z.obj).obj W.obj).δ (0 : Fin 3) σ = qcatArrowToEdgeSimplex a₂ ∧
      ((ihom Z.obj).obj W.obj).δ (1 : Fin 3) σ = qcatArrowToEdgeSimplex a₃ := by
  have : SSet.Quasicategory ((ihom Z.obj).obj W.obj) :=
    @quasicategory_ihom Z.obj W.obj W.property
  let X := (ihom Z.obj).obj W.obj
  obtain ⟨τ₁, a₁₂, ha₁₂_dom0, ha₁₂_cod0, hτ₁_d2, hτ₁_d0, hτ₁_d1, ha₁₂_cell0⟩ :=
    exists_twoSimplex_comp_witness a₁ a₂ hmid
  have ha₁₂_dom : a₁₂ ≫ qcatArrowDom W = a₃ ≫ qcatArrowDom W := ha₁₂_dom0.trans hdom
  have ha₁₂_cod : a₁₂ ≫ qcatArrowCod W = a₃ ≫ qcatArrowCod W := ha₁₂_cod0.trans hcod
  have ha₁₂_cell : twoCellOfQCatArrow a₁₂ =
      eqToHom ha₁₂_dom ≫ twoCellOfQCatArrow a₃ ≫ eqToHom ha₁₂_cod.symm := by
    rw [ha₁₂_cell0, hcell]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨τ₂, hτ₂_d2, hτ₂_d1, hτ₂_d0⟩ :=
    exists_qcatArrow_homotopyL_of_twoCell_eq a₁₂ a₃ ha₁₂_dom ha₁₂_cod ha₁₂_cell
  -- Fill inner 3-horn `Λ[3, 2]` with `p₀ = σ₁ a₂`, `p₁ = τ₂`, `p₃ = τ₁`.
  let p₀ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (X.σ (1 : Fin 2) (qcatArrowToEdgeSimplex a₂))
  let p₁ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm τ₂
  let p₃ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm τ₁
  have h01 : SSet.stdSimplex.δ (0 : Fin 3) ≫ p₀ = SSet.stdSimplex.δ (0 : Fin 3) ≫ p₁ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    have hL : X.δ (0 : Fin 3) (X.σ (1 : Fin 2) (qcatArrowToEdgeSimplex a₂)) =
        X.σ 0 (X.δ (0 : Fin 2) (qcatArrowToEdgeSimplex a₂)) := by
      change (X.map (SimplexCategory.σ (1 : Fin 2)).op ≫ X.map (SimplexCategory.δ (0 : Fin 3)).op)
          (qcatArrowToEdgeSimplex a₂) =
        (X.map (SimplexCategory.δ (0 : Fin 2)).op ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op)
          (qcatArrowToEdgeSimplex a₂)
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      have hsim : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k <;> rfl
      rw [hsim]
    rw [hL, qcatArrowToEdgeSimplex_tgt, hτ₂_d0, ha₁₂_cod, hcod]
    rfl
  have h03 : SSet.stdSimplex.δ (2 : Fin 3) ≫ p₀ = SSet.stdSimplex.δ (0 : Fin 3) ≫ p₃ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    have hL : X.δ (2 : Fin 3) (X.σ (1 : Fin 2) (qcatArrowToEdgeSimplex a₂)) =
        qcatArrowToEdgeSimplex a₂ :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 1)) (qcatArrowToEdgeSimplex a₂)
    rw [hL, hτ₁_d0]
  have h13 : SSet.stdSimplex.δ (2 : Fin 3) ≫ p₁ = SSet.stdSimplex.δ (1 : Fin 3) ≫ p₃ := by
    rw [stdSimplex_delta_comp_yonedaEquiv_symm, stdSimplex_delta_comp_yonedaEquiv_symm]
    congr 1
    rw [hτ₂_d2, hτ₁_d1]
  let horn : (Λ[3, 2] : SSet.{u}) ⟶ X := SSet.horn₃₂.desc p₀ p₁ p₃ h13 h03 h01
  obtain ⟨Θ, hΘ⟩ := SSet.Quasicategory.hornFilling (by simp) (by simp) horn
  have hΘ0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ Θ = p₀ := by
    have h := congrArg (fun k ↦ SSet.horn₃₂.ι₀ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  have hΘ1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ Θ = p₁ := by
    have h := congrArg (fun k ↦ SSet.horn₃₂.ι₁ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  have hΘ3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ Θ = p₃ := by
    have h := congrArg (fun k ↦ SSet.horn₃₂.ι₃ ≫ k) hΘ
    simpa [horn, ← Category.assoc] using h.symm
  let s : X _⦋3⦌ := SSet.yonedaEquiv Θ
  have hs0 : X.δ (0 : Fin 4) s = X.σ (1 : Fin 2) (qcatArrowToEdgeSimplex a₂) := by
    have h := congrArg SSet.yonedaEquiv hΘ0
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply] at h
    exact h
  have hs1 : X.δ (1 : Fin 4) s = τ₂ := by
    have h := congrArg SSet.yonedaEquiv hΘ1
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply] at h
    exact h
  have hs3 : X.δ (3 : Fin 4) s = τ₁ := by
    have h := congrArg SSet.yonedaEquiv hΘ3
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨X.δ (2 : Fin 4) s, ?_, ?_, ?_⟩
  · change X.δ (2 : Fin 3) (X.δ (2 : Fin 4) s) = qcatArrowToEdgeSimplex a₁
    rw [← hτ₁_d2, ← hs3]
    exact (X.δ_comp_δ_apply (i := 2) (j := 2) le_rfl s).symm
  · change X.δ (0 : Fin 3) (X.δ (2 : Fin 4) s) = qcatArrowToEdgeSimplex a₂
    have hself : X.δ (1 : Fin 3) (X.σ (1 : Fin 2) (qcatArrowToEdgeSimplex a₂)) =
        qcatArrowToEdgeSimplex a₂ :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 1)) (qcatArrowToEdgeSimplex a₂)
    rw [← hself, ← hs0]
    exact X.δ_comp_δ_apply (i := 0) (j := 1) (by simp) s
  · change X.δ (1 : Fin 3) (X.δ (2 : Fin 4) s) = qcatArrowToEdgeSimplex a₃
    rw [← hτ₂_d1, ← hs1]
    exact X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s

private lemma ihomTensorIso_natural_left {X₁ X₂ : SSet.{u}} (f : X₁ ⟶ X₂) (Y Z : SSet.{u}) :
    (MonoidalClosed.pre (f ▷ Y)).app Z ≫ (ihomTensorIso X₁ Y Z).hom =
      (ihomTensorIso X₂ Y Z).hom ≫ (ihom Y).map ((MonoidalClosed.pre f).app Z) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  have hL : MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso X₁ Y Z).hom) =
      (α_ X₁ Y ((ihom (X₁ ⊗ Y)).obj Z)).inv ≫ (ihom.ev (X₁ ⊗ Y)).app Z := by
    simp only [ihomTensorIso, MonoidalClosed.uncurry_curry]
  have hR : MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso X₂ Y Z).hom) =
      (α_ X₂ Y ((ihom (X₂ ⊗ Y)).obj Z)).inv ≫ (ihom.ev (X₂ ⊗ Y)).app Z := by
    simp only [ihomTensorIso, MonoidalClosed.uncurry_curry]
  rw [hL, ← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  rw [MonoidalClosed.uncurry_pre, ← Category.assoc (X₁ ◁ _),
    MonoidalCategory.whisker_exchange,
    Category.assoc, ← MonoidalClosed.uncurry_eq, hR, ← Category.assoc,
    ← Category.assoc (f ▷ _), MonoidalCategory.associator_inv_naturality_left]

private lemma qcatArrowDom_naturality_local {X Y : SSet.QCat.{u}} (k : X ⟶ Y) :
    MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k ≫ qcatArrowDom Y =
      qcatArrowDom X ≫ k := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (ihom (Δ[1] : SSet.{u})).map k.hom ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app Y.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Y.obj)).hom) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).app X.obj ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := X.obj)).hom) ≫ k.hom
  rw [← Category.assoc,
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero.{u}).naturality k.hom,
    Category.assoc, Category.assoc]
  congr 1

private lemma qcatArrowCod_naturality_local {X Y : SSet.QCat.{u}} (k : X ⟶ Y) :
    MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) k ≫ qcatArrowCod Y =
      qcatArrowCod X ≫ k := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (ihom (Δ[1] : SSet.{u})).map k.hom ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app Y.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Y.obj)).hom) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).app X.obj ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := X.obj)).hom) ≫ k.hom
  rw [← Category.assoc,
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne.{u}).naturality k.hom,
    Category.assoc, Category.assoc]
  congr 1

private lemma mono_of_domain_unit_local {X : SSet.{u}} (f : (𝟙_ SSet.{u}) ⟶ X) : Mono f := by
  refine ⟨fun {Z} a b _ ↦ ?_⟩
  exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b

/-- Any pushout square in `SSet` induces a strict pullback square of functor quasicategories. -/
private theorem functorQCat_isPullback_of_isPushout
    {A B C D : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (hpo : IsPushout t l r b) (Q : SSet.QCat.{u}) :
    IsPullback
      (functorQCatRestriction r Q)
      (functorQCatRestriction b Q)
      (functorQCatRestriction t Q)
      (functorQCatRestriction l Q) := by
  apply IsPullback.of_map_of_faithful (ObjectProperty.ι SSet.Quasicategory)
  exact ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback hpo.op).flip

/-- Functorial restriction `qcatComma (const_{K'}) ⟶ qcatComma (const_K)` induced by `f : K ⟶ K'`. -/
private noncomputable def qcatCommaConstantRes {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatComma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatComma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) :=
  ObjectProperty.homMk <|
    Limits.pullback.lift
      (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).hom
      (qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction f Q)).hom
      (by
        have h1 : (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom =
          (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            constantDiagram K' Q (canonicalFunctorQuasicategory K' Q) ≫
            functorQCatRestriction f Q).hom := by
          rw [constantDiagram_comp_restriction f Q]
        have h2 : (qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
              (functorQCatRestriction f Q) ≫
            qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
          (qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            qcatArrowDom (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            functorQCatRestriction f Q).hom := by
          rw [qcatArrowDom_naturality_local (functorQCatRestriction f Q)]
        change (qcatCommaFst _ ≫ constantDiagram K Q _).hom =
          (qcatCommaArrow _ ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction f Q) ≫ qcatArrowDom _).hom
        rw [h1, h2]
        change (Limits.pullback.fst _ _ ≫ (constantDiagram K' Q _).hom) ≫
            (functorQCatRestriction f Q).hom =
          (Limits.pullback.snd _ _ ≫ (qcatArrowDom (functorQCat K' Q _)).hom) ≫
            (functorQCatRestriction f Q).hom
        rw [Limits.pullback.condition])

private lemma qcatCommaConstantRes_fst {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCommaConstantRes f Q ≫
      qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

private lemma qcatCommaConstantRes_arrow {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCommaConstantRes f Q ≫
      qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction f Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

private lemma qcatCommaConstantRes_snd {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCommaConstantRes f Q ≫
      qcatCommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        functorQCatRestriction f Q := by
  dsimp only [qcatCommaSnd]
  rw [← Category.assoc, qcatCommaConstantRes_arrow, Category.assoc,
    qcatArrowCod_naturality_local (functorQCatRestriction f Q), ← Category.assoc]

/-- For any pushout `hpo : IsPushout t l r b`, `qcatComma (const_D)` is the strict pullback of
`qcatComma (const_B) ⟶ qcatComma (const_A) ⟵ qcatComma (const_C)`. -/
private theorem qcatCommaConstantRes_isPullback
    {A B C D : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (hpo : IsPushout t l r b) (Q : SSet.QCat.{u}) :
    IsPullback
      (qcatCommaConstantRes r Q).hom
      (qcatCommaConstantRes b Q).hom
      (qcatCommaConstantRes t Q).hom
      (qcatCommaConstantRes l Q).hom := by
  have hpbSSet : IsPullback
      (functorQCatRestriction r Q).hom (functorQCatRestriction b Q).hom
      (functorQCatRestriction t Q).hom (functorQCatRestriction l Q).hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback hpo.op).flip
  have hpbArr : IsPullback
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction r Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction b Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction t Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction l Q)).hom :=
    hpbSSet.map (ihom (Δ[1] : SSet.{u}))
  have hfst_hom : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (qcatCommaConstantRes g Q).hom ≫ (qcatCommaFst _).hom = (qcatCommaFst _).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst g Q)
  have harrow_hom : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (qcatCommaConstantRes g Q).hom ≫ (qcatCommaArrow _).hom =
        (qcatCommaArrow _).hom ≫
          (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction g Q)).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_arrow g Q)
  have hw : (qcatCommaConstantRes r Q).hom ≫ (qcatCommaConstantRes t Q).hom =
      (qcatCommaConstantRes b Q).hom ≫ (qcatCommaConstantRes l Q).hom := by
    apply Limits.pullback.hom_ext
    · change (qcatCommaConstantRes r Q ≫ qcatCommaConstantRes t Q ≫ qcatCommaFst _).hom =
        (qcatCommaConstantRes b Q ≫ qcatCommaConstantRes l Q ≫ qcatCommaFst _).hom
      rw [qcatCommaConstantRes_fst, qcatCommaConstantRes_fst,
        qcatCommaConstantRes_fst, qcatCommaConstantRes_fst]
    · change (qcatCommaConstantRes r Q ≫ qcatCommaConstantRes t Q ≫ qcatCommaArrow _).hom =
        (qcatCommaConstantRes b Q ≫ qcatCommaConstantRes l Q ≫ qcatCommaArrow _).hom
      rw [qcatCommaConstantRes_arrow, qcatCommaConstantRes_arrow,
        ← Category.assoc, qcatCommaConstantRes_arrow,
        ← Category.assoc, qcatCommaConstantRes_arrow, Category.assoc, Category.assoc]
      change (qcatCommaArrow _).hom ≫
          ((MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction r Q)).hom ≫
          (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction t Q)).hom) =
        (qcatCommaArrow _).hom ≫
          ((MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction b Q)).hom ≫
          (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction l Q)).hom)
      rw [hpbArr.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ Limits.pullback.lift
      (s.fst ≫ (qcatCommaFst _).hom)
      (hpbArr.lift (s.fst ≫ (qcatCommaArrow _).hom) (s.snd ≫ (qcatCommaArrow _).hom) (by
        have hc := congrArg (· ≫ (qcatCommaArrow _).hom) s.condition
        simpa [Category.assoc, harrow_hom t, harrow_hom l] using hc))
      (by
        apply hpbSSet.hom_ext
        · rw [Category.assoc (hpbArr.lift _ _ _), ← qcatArrowDom_naturality_hom,
            ← Category.assoc, hpbArr.lift_fst, Category.assoc,
            Category.assoc s.fst, constantDiagram_comp_restriction_hom r Q]
          exact congrArg (s.fst ≫ ·) (Limits.pullback.condition)
        · rw [Category.assoc (hpbArr.lift _ _ _), ← qcatArrowDom_naturality_hom,
            ← Category.assoc, hpbArr.lift_snd, Category.assoc,
            Category.assoc s.fst, constantDiagram_comp_restriction_hom b Q]
          have hfst : s.fst ≫ (qcatCommaFst _).hom = s.snd ≫ (qcatCommaFst _).hom := by
            have hc := congrArg (· ≫ (qcatCommaFst _).hom) s.condition
            simpa [Category.assoc, hfst_hom t, hfst_hom l] using hc
          rw [← Category.assoc s.fst, hfst, Category.assoc]
          exact congrArg (s.snd ≫ ·) (Limits.pullback.condition)))
    (fun s ↦ by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ ((qcatCommaConstantRes r Q).hom ≫ (qcatCommaFst _).hom) = _
        rw [hfst_hom r]
        exact Limits.pullback.lift_fst _ _ _
      · rw [Category.assoc]
        change _ ≫ ((qcatCommaConstantRes r Q).hom ≫ (qcatCommaArrow _).hom) = _
        rw [harrow_hom r, ← Category.assoc]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ _ = _
        rw [Limits.pullback.lift_snd, hpbArr.lift_fst]
        rfl)
    (fun s ↦ by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ ((qcatCommaConstantRes b Q).hom ≫ (qcatCommaFst _).hom) = _
        rw [hfst_hom b]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
        rw [Limits.pullback.lift_fst]
        have hc := congrArg (· ≫ (qcatCommaFst _).hom) s.condition
        simp only [Category.assoc, hfst_hom t, hfst_hom l] at hc
        exact hc
      · rw [Category.assoc]
        change _ ≫ ((qcatCommaConstantRes b Q).hom ≫ (qcatCommaArrow _).hom) = _
        rw [harrow_hom b, ← Category.assoc]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ _ = _
        rw [Limits.pullback.lift_snd, hpbArr.lift_snd]
        rfl)
    (fun s m hm1 hm2 ↦ by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, ← hm1, Category.assoc]
        exact (congrArg (m ≫ ·) (hfst_hom r)).symm
      · rw [Limits.pullback.lift_snd]
        apply hpbArr.hom_ext
        · rw [hpbArr.lift_fst, ← hm1, Category.assoc]
          exact (congrArg (m ≫ ·) (harrow_hom r)).symm
        · rw [hpbArr.lift_snd, ← hm2, Category.assoc]
          exact (congrArg (m ≫ ·) (harrow_hom b)).symm))
where
  qcatArrowDom_naturality_hom {X Y : SSet.QCat.{u}} (g : X ⟶ Y) :
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) g).hom ≫
        (qcatArrowDom Y).hom =
      (qcatArrowDom X).hom ≫ g.hom :=
    congrArg (fun k ↦ k.hom) (qcatArrowDom_naturality_local g)
  constantDiagram_comp_restriction_hom {X Y : SSet.{u}} (g : X ⟶ Y) (Q : SSet.QCat.{u}) :
      (constantDiagram Y Q (canonicalFunctorQuasicategory Y Q)).hom ≫
        (functorQCatRestriction g Q).hom =
      (constantDiagram X Q (canonicalFunctorQuasicategory X Q)).hom :=
    congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction g Q)

/-- Helper: for any monomorphism `l : A ⟶ C`, the arrow-domain/restriction comparison map
`Fun(Δ[1], Fun(C, Q)) ⟶ Fun(C, Q) ×_{Fun(A, Q)} Fun(Δ[1], Fun(A, Q))` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_arrowRestriction
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration (Limits.pullback.lift
      (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction l Q)).hom
      (congrArg (fun k ↦ k.hom)
        (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm)) := by
  let z : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalZero
  have : Mono z := mono_of_domain_unit_local z
  let P := Limits.pullback
    ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
    ((MonoidalClosed.pre (A ◁ z)).app Q.obj)
  have hpbP : IsPullback
      (Limits.pullback.fst
        ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ z)).app Q.obj))
      (Limits.pullback.snd
        ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ z)).app Q.obj))
      ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
      ((MonoidalClosed.pre (A ◁ z)).app Q.obj) :=
    IsPullback.of_hasPullback _ _
  have hIsoM := qcatIsofibration_pushoutProduct_restriction l z Q hpbP
  let eC0 : (ihom (C ⊗ (𝟙_ SSet.{u}))).obj Q.obj ≅
      (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj :=
    ihomTensorIso C (𝟙_ SSet.{u}) Q.obj ≪≫
      (ObjectProperty.ι SSet.Quasicategory).mapIso
        (functorQCatUnitIso (functorQCat C Q (canonicalFunctorQuasicategory C Q)))
  let eA0 : (ihom (A ⊗ (𝟙_ SSet.{u}))).obj Q.obj ≅
      (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj :=
    ihomTensorIso A (𝟙_ SSet.{u}) Q.obj ≪≫
      (ObjectProperty.ι SSet.Quasicategory).mapIso
        (functorQCatUnitIso (functorQCat A Q (canonicalFunctorQuasicategory A Q)))
  let eC1 : (ihom (C ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat C Q (canonicalFunctorQuasicategory C Q))).obj :=
    ihomTensorIso C (Δ[1] : SSet.{u}) Q.obj
  let eA1 : (ihom (A ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat A Q (canonicalFunctorQuasicategory A Q))).obj :=
    ihomTensorIso A (Δ[1] : SSet.{u}) Q.obj
  have hpre_z : ∀ (K : SSet.{u}),
      (MonoidalClosed.pre (K ◁ z)).app Q.obj ≫ (ihomTensorIso K (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom.hom =
      (ihomTensorIso K (Δ[1] : SSet.{u}) Q.obj).hom ≫
        (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom := by
    intro K
    have hnr := ihomTensorIso_natural_right K z Q.obj
    rw [MonoidalCategory.id_tensorHom] at hnr
    rw [← Category.assoc, hnr, Category.assoc]
    rfl
  have hpre_l0 : (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj ≫ eA0.hom =
      eC0.hom ≫ (functorQCatRestriction l Q).hom := by
    change (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj ≫
        (ihomTensorIso A (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom.hom =
      ((ihomTensorIso C (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom.hom) ≫
        (functorQCatRestriction l Q).hom
    rw [← Category.assoc, ihomTensorIso_natural_left l (𝟙_ SSet.{u}) Q.obj, Category.assoc,
      Category.assoc]
    rfl
  have hpre_l1 : (MonoidalClosed.pre (MonoidalCategory.whiskerRight l (Δ[1] : SSet.{u}))).app Q.obj ≫
        eA1.hom =
      eC1.hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom :=
    ihomTensorIso_natural_left l (Δ[1] : SSet.{u}) Q.obj
  have hpre_l0_inv : (functorQCatRestriction l Q).hom ≫ eA0.inv =
      eC0.inv ≫ (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre_l0, Iso.inv_hom_id_assoc]
  have hpre_zA_inv : (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom ≫ eA0.inv =
      eA1.inv ≫ (MonoidalClosed.pre (A ◁ z)).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc]
    rw [show (MonoidalClosed.pre (A ◁ z)).app Q.obj ≫ eA0.hom =
        eA1.hom ≫ (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom from
      hpre_z A, Iso.inv_hom_id_assoc]
  let eP : P ≅ Limits.pullback (functorQCatRestriction l Q).hom
      (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom :=
    { hom := Limits.pullback.map _ _ _ _ eC0.hom eA1.hom eA0.hom hpre_l0 (hpre_z A)
      inv := Limits.pullback.map _ _ _ _ eC0.inv eA1.inv eA0.inv hpre_l0_inv hpre_zA_inv
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  have hfac : eC1.inv ≫
      hpbP.lift
        ((MonoidalClosed.pre (C ◁ z)).app Q.obj)
        ((MonoidalClosed.pre (l ▷ (Δ[1] : SSet.{u}))).app Q.obj)
        (by rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app,
          MonoidalCategory.whisker_exchange l z]) ≫
      eP.hom =
      Limits.pullback.lift
        (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom
        (congrArg (fun k ↦ k.hom)
          (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm) := by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, eP, Limits.pullback.lift_fst]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_fst]
      rw [show (MonoidalClosed.pre (C ◁ z)).app Q.obj ≫ eC0.hom =
          eC1.hom ≫ (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom from
        hpre_z C]
      exact Iso.inv_hom_id_assoc eC1 _
    · simp only [Category.assoc, eP, Limits.pullback.lift_snd]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_snd]
      rw [hpre_l1]
      exact Iso.inv_hom_id_assoc eC1 _
  rw [← hfac]
  exact qcatIsofibration_comp (qcatIsofibration_of_iso eC1.symm)
    (qcatIsofibration_comp hIsoM (qcatIsofibration_of_iso eP))

/-- For any monomorphism `l : A ⟶ C`, `qcatCommaConstantRes l Q` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCommaConstantRes
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration (qcatCommaConstantRes l Q).hom := by
  let m := Limits.pullback.lift
    (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
    (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
      (functorQCatRestriction l Q)).hom
    (congrArg (fun k ↦ k.hom)
      (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm)
  have hm : QCatIsofibration m := qcatIsofibration_arrowRestriction l Q
  let bot : (qcatComma (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).obj ⟶
      Limits.pullback (functorQCatRestriction l Q).hom
        (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom :=
    Limits.pullback.lift
      ((qcatCommaFst (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom ≫
        (constantDiagram C Q (canonicalFunctorQuasicategory C Q)).hom)
      (qcatCommaArrow (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom
      (by
        rw [Category.assoc,
          show (constantDiagram C Q (canonicalFunctorQuasicategory C Q)).hom ≫
              (functorQCatRestriction l Q).hom =
            (constantDiagram A Q (canonicalFunctorQuasicategory A Q)).hom from
            congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction l Q)]
        exact Limits.pullback.condition)
  have hfst_l : (qcatCommaConstantRes l Q).hom ≫
      (qcatCommaFst (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom =
      (qcatCommaFst (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom :=
    congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst l Q)
  have harrow_l : (qcatCommaConstantRes l Q).hom ≫
      (qcatCommaArrow (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom =
      (qcatCommaArrow (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom :=
    congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_arrow l Q)
  have hw : (qcatCommaConstantRes l Q).hom ≫ bot =
      (qcatCommaArrow (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom ≫ m := by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, bot, m, Limits.pullback.lift_fst]
      rw [← Category.assoc, hfst_l]
      exact Limits.pullback.condition
    · simp only [Category.assoc, bot, m, Limits.pullback.lift_snd]
      exact harrow_l
  have hpb : IsPullback (qcatCommaConstantRes l Q).hom
      (qcatCommaArrow (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom bot m := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
      (fun s ↦ Limits.pullback.lift
        (s.fst ≫ (qcatCommaFst (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom)
        s.snd
        (by
          have h1 := congrArg (· ≫ Limits.pullback.fst _ _) s.condition
          simpa only [Category.assoc, bot, m, Limits.pullback.lift_fst] using h1))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change _ ≫ ((qcatCommaConstantRes l Q).hom ≫
            (qcatCommaFst (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom) = _
          rw [hfst_l]
          exact Limits.pullback.lift_fst _ _ _
        · change _ ≫ ((qcatCommaConstantRes l Q).hom ≫
            (qcatCommaArrow (constantDiagram A Q (canonicalFunctorQuasicategory A Q))).hom) = _
          rw [harrow_l, ← Category.assoc]
          change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ _ = _
          rw [Limits.pullback.lift_snd]
          have h2 := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
          simp only [Category.assoc, bot, m, Limits.pullback.lift_snd] at h2
          exact h2.symm)
      (fun s ↦ Limits.pullback.lift_snd _ _ _)
      (fun s k hk1 hk2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, ← hk1, Category.assoc]
          exact (congrArg (k ≫ ·) hfst_l).symm
        · rw [Limits.pullback.lift_snd, ← hk2]; rfl))
  exact qcatIsofibration_of_isPullback hpb hm

end MonoPushoutGluingHelpers

/-! ### Section 1C.3: Mono-Pushout Limit Gluing -/

section MonoPushoutLimitGluing

universe u

attribute [local instance] SSet.QCat.bicategory

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Canonical isomorphism `Δ[0] ≅ 𝟙_ SSet`. -/
private def stdSimplexZeroIsoUnit : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) where
  hom := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})
  inv := SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := CartesianMonoidalCategory.toUnit_unique _ _

/-- Canonical isomorphism `functorQCat Δ[0] Q ≅ Q`. -/
private def functorQCatDelta0Iso (Q : SSet.QCat.{u}) :
    functorQCat (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q) ≅ Q :=
  (functorQCatIsoOfShapeIso stdSimplexZeroIsoUnit Q).symm ≪≫ functorQCatUnitIso Q

private theorem stdSimplexZeroIsoUnit_inv_comp_delta0 :
    stdSimplexZeroIsoUnit.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2) =
      EnrichedMappingCylinder.standardIntervalOne.{u} := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  rfl

private theorem stdSimplexZeroIsoUnit_inv_comp_delta1 :
    stdSimplexZeroIsoUnit.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2) =
      EnrichedMappingCylinder.standardIntervalZero.{u} := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  rfl

private theorem functorQCatRestriction_delta0_comp_delta0Iso (Q : SSet.QCat.{u}) :
    functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q ≫ (functorQCatDelta0Iso Q).hom =
      qcatArrowCod Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q.obj ≫
      (MonoidalClosed.pre stdSimplexZeroIsoUnit.{u}.inv).app Q.obj) ≫
      (MonoidalClosed.unitIsoSelf Q.obj).hom = (qcatArrowCod Q).hom
  rw [monoidalClosed_pre_comp_app, stdSimplexZeroIsoUnit_inv_comp_delta0]
  symm
  rw [← Iso.comp_inv_eq]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
  change (𝟙_ SSet.{u} ◁ (qcatArrowCod Q).hom) ≫
      MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
  rw [MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩
  rfl

private theorem functorQCatRestriction_delta1_comp_delta0Iso (Q : SSet.QCat.{u}) :
    functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q ≫ (functorQCatDelta0Iso Q).hom =
      qcatArrowDom Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q.obj ≫
      (MonoidalClosed.pre stdSimplexZeroIsoUnit.{u}.inv).app Q.obj) ≫
      (MonoidalClosed.unitIsoSelf Q.obj).hom = (qcatArrowDom Q).hom
  rw [monoidalClosed_pre_comp_app, stdSimplexZeroIsoUnit_inv_comp_delta1]
  symm
  rw [← Iso.comp_inv_eq]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
  change (𝟙_ SSet.{u} ◁ (qcatArrowDom Q).hom) ≫
      MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
  rw [MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩
  rfl

private theorem constantDiagram_delta0_comp_delta0Iso (Q : SSet.QCat.{u}) :
    constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q) ≫
        (functorQCatDelta0Iso Q).hom = 𝟙 Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change ((MonoidalClosed.unitIsoSelf Q.obj).inv ≫
      (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))).app Q.obj ≫
      (MonoidalClosed.pre stdSimplexZeroIsoUnit.{u}.inv).app Q.obj) ≫
      (MonoidalClosed.unitIsoSelf Q.obj).hom = 𝟙 Q.obj
  rw [Category.assoc, monoidalClosed_pre_comp_app,
    show stdSimplexZeroIsoUnit.{u}.inv ≫ CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) =
      𝟙 (𝟙_ SSet.{u}) from CartesianMonoidalCategory.toUnit_unique _ _]
  have hid : (MonoidalClosed.pre (𝟙 (𝟙_ SSet.{u}))).app Q.obj = 𝟙 _ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalClosed.uncurry_id_eq_ev]
  rw [hid, Category.id_comp, Iso.inv_hom_id]

/-- For any monomorphism `l : A ⟶ C`, the arrow-boundary restriction map
`qcatArrow F_C ⟶ (F_C ⊗ F_C) ×_{(F_A ⊗ F_A)} qcatArrow F_A` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_arrowRestriction_domCod
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration
      (Limits.pullback.lift
        (f := (functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom)
        (g := CartesianMonoidalCategory.lift
          (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
          (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom)
        (CartesianMonoidalCategory.lift
          (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
          (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom)
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom
        (by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
              ← Category.assoc, CartesianMonoidalCategory.lift_fst,
              Category.assoc, CartesianMonoidalCategory.lift_fst]
            exact congrArg (fun k ↦ k.hom)
              (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm
          · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
              ← Category.assoc, CartesianMonoidalCategory.lift_snd,
              Category.assoc, CartesianMonoidalCategory.lift_snd]
            exact congrArg (fun k ↦ k.hom)
              (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm)) := by
  let d1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalZero.{u}
  let d0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalOne.{u}
  let S : (Δ[1] : SSet.{u}).Subcomplex := SSet.Subcomplex.range d1 ⊔ SSet.Subcomplex.range d0
  have hd1_val : ∀ (U : SimplexCategoryᵒᵖ) (y : (𝟙_ SSet.{u}).obj U),
      (SSet.stdSimplex.objEquiv (d1.app U y)).toOrderHom 0 = 0 := fun _ _ ↦ rfl
  have hd0_val : ∀ (U : SimplexCategoryᵒᵖ) (y : (𝟙_ SSet.{u}).obj U),
      (SSet.stdSimplex.objEquiv (d0.app U y)).toOrderHom 0 = 1 := fun _ _ ↦ rfl
  let P := Limits.pullback
    ((MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj)
    ((MonoidalClosed.pre (A ◁ S.ι)).app Q.obj)
  have hpbP : IsPullback
      (Limits.pullback.fst ((MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ S.ι)).app Q.obj))
      (Limits.pullback.snd ((MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ S.ι)).app Q.obj))
      ((MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj)
      ((MonoidalClosed.pre (A ◁ S.ι)).app Q.obj) :=
    IsPullback.of_hasPullback _ _
  have hIsoM := qcatIsofibration_pushoutProduct_restriction l S.ι Q hpbP
  -- Build the isomorphism `(ihom (S : SSet)).obj X ≅ X ⊗ X` for any `X : SSet`.
  let eS : ∀ (X : SSet.{u}), (ihom (S : SSet.{u})).obj X ≅ X ⊗ X := fun X ↦
    { hom := CartesianMonoidalCategory.lift
        ((MonoidalClosed.pre (SSet.Subcomplex.toRange d1 ≫
          SSet.Subcomplex.homOfLE (le_sup_left : SSet.Subcomplex.range d1 ≤ S))).app X ≫
          (MonoidalClosed.unitIsoSelf X).hom)
        ((MonoidalClosed.pre (SSet.Subcomplex.toRange d0 ≫
          SSet.Subcomplex.homOfLE (le_sup_right : SSet.Subcomplex.range d0 ≤ S))).app X ≫
          (MonoidalClosed.unitIsoSelf X).hom)
      inv := MonoidalClosed.curry
        { app := fun U ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun U V f ↦ by
            ext ⟨⟨x, hx⟩, q1, q2⟩
            rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
            · have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := by
                rw [← hy]; exact hd1_val U y
              have hfx0 : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0 := by
                have := ConcreteCategory.congr_hom (d1.naturality f) y
                change (Δ[1] : SSet.{u}).map f (d1.app U y) = d1.app V ((𝟙_ SSet.{u}).map f y) at this
                rw [← hy, this]; exact hd1_val V _
              change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0
                then X.map f q1 else X.map f q2) =
                X.map f (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then q1 else q2)
              rw [hx0, hfx0]; simp
            · have hx1 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 1 := by
                rw [← hy]; exact hd0_val U y
              have hfx1 : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 1 := by
                have := ConcreteCategory.congr_hom (d0.naturality f) y
                change (Δ[1] : SSet.{u}).map f (d0.app U y) = d0.app V ((𝟙_ SSet.{u}).map f y) at this
                rw [← hy, this]; exact hd0_val V _
              change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x)).toOrderHom 0 = 0
                then X.map f q1 else X.map f q2) =
                X.map f (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then q1 else q2)
              rw [hx1, hfx1]; simp }
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
        rintro ⟨⟨x, hx⟩, f⟩
        rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
        · have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := by
            rw [← hy]; exact hd1_val U y
          have hx_eq : (⟨x, Or.inl ⟨y, hy⟩⟩ : (S : SSet.{u}).obj U) =
              ⟨d1.app U PUnit.unit, Or.inl ⟨PUnit.unit, rfl⟩⟩ := Subtype.ext hy.symm
          change (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then _ else _) =
            (MonoidalClosed.uncurry (𝟙 ((ihom (S : SSet.{u})).obj X))).app U
              (⟨x, Or.inl ⟨y, hy⟩⟩, f)
          rw [hx0]; simp only [↓reduceIte]; rw [hx_eq]; rfl
        · have hx1 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 1 := by
            rw [← hy]; exact hd0_val U y
          have hx_eq : (⟨x, Or.inr ⟨y, hy⟩⟩ : (S : SSet.{u}).obj U) =
              ⟨d0.app U PUnit.unit, Or.inr ⟨PUnit.unit, rfl⟩⟩ := Subtype.ext hy.symm
          change (if (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 then _ else _) =
            (MonoidalClosed.uncurry (𝟙 ((ihom (S : SSet.{u})).obj X))).app U
              (⟨x, Or.inr ⟨y, hy⟩⟩, f)
          rw [hx1]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; rw [hx_eq]; rfl
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
            ← Category.assoc, ← Iso.eq_comp_inv]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left]
          change _ = (𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.fst X X) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ X).hom)
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, q1, q2⟩; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
            ← Category.assoc, ← Iso.eq_comp_inv]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left]
          change _ = (𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.snd X X) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ X).hom)
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, q1, q2⟩; rfl }
  let eCS : (ihom (C ⊗ (S : SSet.{u}))).obj Q.obj ≅
      (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj ⊗
        (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj :=
    ihomTensorIso C (S : SSet.{u}) Q.obj ≪≫ eS _
  let eAS : (ihom (A ⊗ (S : SSet.{u}))).obj Q.obj ≅
      (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj ⊗
        (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj :=
    ihomTensorIso A (S : SSet.{u}) Q.obj ≪≫ eS _
  let eC1 : (ihom (C ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat C Q (canonicalFunctorQuasicategory C Q))).obj :=
    ihomTensorIso C (Δ[1] : SSet.{u}) Q.obj
  let eA1 : (ihom (A ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat A Q (canonicalFunctorQuasicategory A Q))).obj :=
    ihomTensorIso A (Δ[1] : SSet.{u}) Q.obj
  have hpre_S : ∀ (K : SSet.{u}),
      (MonoidalClosed.pre (K ◁ S.ι)).app Q.obj ≫
          (ihomTensorIso K (S : SSet.{u}) Q.obj ≪≫ eS _).hom =
        (ihomTensorIso K (Δ[1] : SSet.{u}) Q.obj).hom ≫
          CartesianMonoidalCategory.lift
            (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom
            (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom := by
    intro K
    have h1 : (MonoidalClosed.pre (K ◁ S.ι)).app Q.obj ≫
          (ihomTensorIso K (S : SSet.{u}) Q.obj).hom =
        (ihomTensorIso K (Δ[1] : SSet.{u}) Q.obj).hom ≫
          (MonoidalClosed.pre S.ι).app ((ihom K).obj Q.obj) := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left]
      have hLS : MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso K (S : SSet.{u}) Q.obj).hom) =
          (α_ K (S : SSet.{u}) ((ihom (K ⊗ (S : SSet.{u}))).obj Q.obj)).inv ≫
            (ihom.ev (K ⊗ (S : SSet.{u}))).app Q.obj := by
        simp only [ihomTensorIso, MonoidalClosed.uncurry_curry]
      have hL1 : MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso K (Δ[1] : SSet.{u}) Q.obj).hom) =
          (α_ K (Δ[1] : SSet.{u}) ((ihom (K ⊗ (Δ[1] : SSet.{u}))).obj Q.obj)).inv ≫
            (ihom.ev (K ⊗ (Δ[1] : SSet.{u}))).app Q.obj := by
        simp only [ihomTensorIso, MonoidalClosed.uncurry_curry]
      rw [hLS, ← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
      rw [← Category.assoc (K ◁ _), ← MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whisker_exchange, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, ← MonoidalClosed.uncurry_natural_left,
        ← MonoidalClosed.uncurry_eq, hL1, ← Category.assoc,
        ← MonoidalCategory.associator_inv_naturality_middle, Category.assoc]
    rw [Iso.trans_hom, ← Category.assoc, h1, Category.assoc]
    congr 1
  have hpre_lS : (MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj ≫ eAS.hom =
      eCS.hom ≫ ((functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom) := by
    rw [Iso.trans_hom, ← Category.assoc, ihomTensorIso_natural_left l (S : SSet.{u}) Q.obj,
      Category.assoc, Iso.trans_hom, Category.assoc]
    congr 1
  have hpre_l1 : (MonoidalClosed.pre (MonoidalCategory.whiskerRight l (Δ[1] : SSet.{u}))).app Q.obj ≫
        eA1.hom =
      eC1.hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom :=
    ihomTensorIso_natural_left l (Δ[1] : SSet.{u}) Q.obj
  have hpre_lS_inv : ((functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom) ≫ eAS.inv =
      eCS.inv ≫ (MonoidalClosed.pre (l ▷ (S : SSet.{u}))).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre_lS, Iso.inv_hom_id_assoc]
  have hpre_SA_inv : CartesianMonoidalCategory.lift
        (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
        (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom ≫ eAS.inv =
      eA1.inv ≫ (MonoidalClosed.pre (A ◁ S.ι)).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc,
      show (MonoidalClosed.pre (A ◁ S.ι)).app Q.obj ≫ eAS.hom =
          eA1.hom ≫ CartesianMonoidalCategory.lift
            (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
            (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom from
        hpre_S A,
      Iso.inv_hom_id_assoc]
  let eP : P ≅ Limits.pullback
      ((functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom)
      (CartesianMonoidalCategory.lift
        (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
        (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom) :=
    { hom := Limits.pullback.map _ _ _ _ eCS.hom eA1.hom eAS.hom hpre_lS (hpre_S A)
      inv := Limits.pullback.map _ _ _ _ eCS.inv eA1.inv eAS.inv hpre_lS_inv hpre_SA_inv
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  have hfac : eC1.inv ≫
      hpbP.lift
        ((MonoidalClosed.pre (C ◁ S.ι)).app Q.obj)
        ((MonoidalClosed.pre (l ▷ (Δ[1] : SSet.{u}))).app Q.obj)
        (by rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app,
          MonoidalCategory.whisker_exchange l S.ι]) ≫
      eP.hom =
      Limits.pullback.lift
        (f := (functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom)
        (g := CartesianMonoidalCategory.lift
          (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
          (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom)
        (CartesianMonoidalCategory.lift
          (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
          (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom)
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom
        (by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
              ← Category.assoc, CartesianMonoidalCategory.lift_fst,
              Category.assoc, CartesianMonoidalCategory.lift_fst]
            exact congrArg (fun k ↦ k.hom)
              (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm
          · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
              ← Category.assoc, CartesianMonoidalCategory.lift_snd,
              Category.assoc, CartesianMonoidalCategory.lift_snd]
            exact congrArg (fun k ↦ k.hom)
              (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm) := by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, eP, Limits.pullback.lift_fst]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_fst]
      rw [show (MonoidalClosed.pre (C ◁ S.ι)).app Q.obj ≫ eCS.hom =
          eC1.hom ≫ CartesianMonoidalCategory.lift
            (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
            (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom from
        hpre_S C]
      exact Iso.inv_hom_id_assoc eC1 _
    · simp only [Category.assoc, eP, Limits.pullback.lift_snd]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_snd, hpre_l1]
      exact Iso.inv_hom_id_assoc eC1 _
  rw [← hfac]
  exact qcatIsofibration_comp (qcatIsofibration_of_iso eC1.symm)
    (qcatIsofibration_comp hIsoM (qcatIsofibration_of_iso eP))

/-- For any monomorphism `l : A ⟶ C`, the pullback-corner map
`qcatComma c_C ⟶ F_C ×_{F_A} qcatComma c_A` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCommaConstantRes_snd
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration
      (Limits.pullback.lift
        (qcatCommaSnd (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom
        (qcatCommaConstantRes l Q).hom
        (congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd l Q).symm)) := by
  let m := Limits.pullback.lift
    (f := (functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom)
    (g := CartesianMonoidalCategory.lift
      (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
      (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom)
    (CartesianMonoidalCategory.lift
      (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
      (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom)
    (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
      (functorQCatRestriction l Q)).hom
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact congrArg (fun k ↦ k.hom)
          (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact congrArg (fun k ↦ k.hom)
          (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm)
  have hm : QCatIsofibration m := qcatIsofibration_arrowRestriction_domCod l Q
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let resL := functorQCatRestriction l Q
  let P := Limits.pullback resL.hom (qcatCommaSnd cA).hom
  let top := Limits.pullback.lift (qcatCommaSnd cC).hom (qcatCommaConstantRes l Q).hom
    (congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd l Q).symm)
  let bot : P ⟶ Limits.pullback (resL.hom ⊗ₘ resL.hom)
      (CartesianMonoidalCategory.lift
        (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
        (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom) :=
    Limits.pullback.lift
      (CartesianMonoidalCategory.lift
        (Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ (qcatCommaFst cA).hom ≫ cC.hom)
        (Limits.pullback.fst resL.hom (qcatCommaSnd cA).hom))
      (Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ (qcatCommaArrow cA).hom)
      (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            ← Category.assoc, CartesianMonoidalCategory.lift_fst,
            Category.assoc, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
            show cC.hom ≫ resL.hom = cA.hom from
              congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction l Q)]
          exact congrArg (Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ ·)
            (Limits.pullback.condition (f := cA.hom) (g := (qcatArrowDom _).hom))
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            ← Category.assoc, CartesianMonoidalCategory.lift_snd,
            Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd]
          exact Limits.pullback.condition)
  have hfst_l : (qcatCommaConstantRes l Q).hom ≫ (qcatCommaFst cA).hom = (qcatCommaFst cC).hom :=
    congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst l Q)
  have harrow_l : (qcatCommaConstantRes l Q).hom ≫ (qcatCommaArrow cA).hom =
      (qcatCommaArrow cC).hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom :=
    congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_arrow l Q)
  have hw : top ≫ bot = (qcatCommaArrow cC).hom ≫ m := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc, ← Category.assoc, Limits.pullback.lift_snd, hfst_l]
        exact Limits.pullback.condition (f := cC.hom) (g := (qcatArrowDom _).hom)
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Limits.pullback.lift_fst]
        rfl
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        ← Category.assoc, Limits.pullback.lift_snd]
      exact harrow_l
  have hpb : IsPullback top (qcatCommaArrow cC).hom bot m := by
    have hbot_ff : bot ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
        Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ (qcatCommaFst cA).hom ≫ cC.hom := by
      dsimp only [bot]
      rw [Limits.pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    have hbot_fs : bot ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
        Limits.pullback.fst resL.hom (qcatCommaSnd cA).hom := by
      dsimp only [bot]
      rw [Limits.pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]
    have hbot_s : bot ≫ Limits.pullback.snd _ _ =
        Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ (qcatCommaArrow cA).hom :=
      Limits.pullback.lift_snd _ _ _
    have hm_ff : m ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
        (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom := by
      dsimp only [m]
      rw [Limits.pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    have hm_fs : m ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
        (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom := by
      dsimp only [m]
      rw [Limits.pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]
    have hm_s : m ≫ Limits.pullback.snd _ _ =
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom :=
      Limits.pullback.lift_snd _ _ _
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
      (fun s ↦ Limits.pullback.lift
        (s.fst ≫ Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom ≫ (qcatCommaFst cA).hom)
        s.snd
        (by
          have h1 := congrArg (· ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
            s.condition
          rw [Category.assoc, hbot_ff, Category.assoc, hm_ff] at h1
          simpa only [Category.assoc] using h1))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change _ ≫ (top ≫ Limits.pullback.fst _ _) = _
          simp only [top, Limits.pullback.lift_fst]
          change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod _).hom = _
          rw [Limits.pullback.lift_snd]
          have h2 := congrArg (· ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
            s.condition
          rw [Category.assoc, hbot_fs, Category.assoc, hm_fs] at h2
          exact h2.symm
        · change _ ≫ (top ≫ Limits.pullback.snd _ _) = _
          simp only [top, Limits.pullback.lift_snd]
          apply Limits.pullback.hom_ext
          · change _ ≫ ((qcatCommaConstantRes l Q).hom ≫ (qcatCommaFst cA).hom) = _
            rw [hfst_l]
            exact Limits.pullback.lift_fst _ _ _
          · change _ ≫ ((qcatCommaConstantRes l Q).hom ≫ (qcatCommaArrow cA).hom) = _
            rw [harrow_l, ← Category.assoc]
            change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ _ = _
            rw [Limits.pullback.lift_snd]
            have h3 := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
            rw [Category.assoc, hbot_s, Category.assoc, hm_s] at h3
            rw [← Category.assoc] at h3
            exact h3.symm)
      (fun s ↦ Limits.pullback.lift_snd _ _ _)
      (fun s k hk1 hk2 ↦ by
        apply Limits.pullback.hom_ext
        · change k ≫ (qcatCommaFst cC).hom = _
          rw [Limits.pullback.lift_fst, ← hk1, Category.assoc]
          have h1 : top ≫ Limits.pullback.snd resL.hom (qcatCommaSnd cA).hom =
              (qcatCommaConstantRes l Q).hom := Limits.pullback.lift_snd _ _ _
          congr 1
          rw [← Category.assoc, h1, hfst_l]
        · rw [Limits.pullback.lift_snd, ← hk2]; rfl))
  exact qcatIsofibration_of_isPullback hpb hm

/-- Direct evaluation map `qcatComma c_{Δ[1]} ⟶ qcatCocomma (qcatArrowDom Q)` given by
restricting arrows in `Fun(Δ[1], Q)` to vertex `0` (via `qcatArrowDom Q`). -/
private def qcatCommaDelta1Eval0 (Q : SSet.QCat.{u}) :
    qcatComma (constantDiagram (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ⟶
      qcatCocomma (qcatArrowDom Q) :=
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let arr0 : qcatComma c1 ⟶ qcatArrow Q :=
    qcatCommaArrow c1 ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)
  have hcond : arr0 ≫ qcatArrowCod Q = qcatCommaSnd c1 ≫ qcatArrowDom Q := by
    dsimp only [arr0]
    rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
    rfl
  ObjectProperty.homMk (Limits.pullback.lift arr0.hom (qcatCommaSnd c1).hom
    (congrArg (fun f ↦ f.hom) hcond))

private lemma qcatCommaDelta1Eval0_arrow (Q : SSet.QCat.{u}) :
    qcatCommaDelta1Eval0 Q ≫ qcatCocommaArrow (qcatArrowDom Q) =
      qcatCommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

private lemma qcatCommaDelta1Eval0_snd (Q : SSet.QCat.{u}) :
    qcatCommaDelta1Eval0 Q ≫ qcatCocommaSnd (qcatArrowDom Q) =
      qcatCommaSnd (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

private lemma constantDiagram_delta1_comp_qcatArrowDom (Q : SSet.QCat.{u}) :
    constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q) ≫
        qcatArrowDom Q = 𝟙 Q := by
  rw [← functorQCatRestriction_delta1_comp_delta0Iso Q, ← Category.assoc,
    constantDiagram_comp_restriction, constantDiagram_delta0_comp_delta0Iso]

private lemma qcatCommaDelta1Eval0_fst (Q : SSet.QCat.{u}) :
    qcatCommaDelta1Eval0 Q ≫ qcatCocommaFst (qcatArrowDom Q) =
      qcatCommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) := by
  dsimp only [qcatCocommaFst]
  rw [← Category.assoc, qcatCommaDelta1Eval0_arrow, Category.assoc,
    qcatArrowDom_naturality_local, ← Category.assoc]
  have hdom : qcatCommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
      qcatArrowDom (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
      qcatCommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
      constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (Limits.pullback.condition).symm
  rw [hdom, Category.assoc, constantDiagram_delta1_comp_qcatArrowDom, Category.comp_id]

private lemma eqToHom_comp_cancel_local {C : Type*} [Category C] {X Y Z : C}
    {p : X = Y} {q : X = Z} {f : Y ⟶ Z} (h : eqToHom p ≫ f = eqToHom q) :
    f = eqToHom (p.symm.trans q) := by
  subst p
  simpa using h

private noncomputable def qcatConstantDelta1Adj (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))
      (qcatArrowDom Q) := by
  have hR_eq : functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫
        (functorQCatUnitIso Q).hom = qcatArrowDom Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (stdSimplexInitialVertex.{u} 1)).app Q.obj ≫
        (MonoidalClosed.unitIsoSelf Q.obj).hom = (qcatArrowDom Q).hom
    have hv : stdSimplexInitialVertex.{u} 1 = EnrichedMappingCylinder.standardIntervalZero.{u} := by
      ext m x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rfl
    rw [hv]
    symm
    rw [← Iso.comp_inv_eq]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
    change (𝟙_ SSet.{u} ◁ (qcatArrowDom Q).hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩; rfl
  let hBase := functorQCatRestriction_adj_of_initialHomotopy
    (stdSimplexInitialVertex.{u} 1)
    (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))
    (CartesianMonoidalCategory.toUnit_unique _ _)
    (stdSimplexInitialHomotopy.{u} 1)
    (by
      ext m x; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rfl)
    (by
      ext m x; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      change (if (1 : Fin 2) = 0 then (0 : Fin 2)
        else (SSet.stdSimplex.objEquiv x).toOrderHom a) = _; simp)
    (by
      ext m p; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then (0 : Fin 2) else 0) = 0
      simp)
    (CartesianMonoidalCategory.toUnit_unique _ _) Q
  let e := functorQCatUnitIso Q
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  have hc1_eq : c1 = e.inv ≫ functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q :=
    constantDiagram_eq_unitIso_comp_restriction (Δ[1] : SSet.{u}) Q
  have hRL : qcatArrowDom Q ≫ c1 =
      functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫
        functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q := by
    rw [← hR_eq, hc1_eq, Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  have hcomp_id : functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
        functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))).app Q.obj ≫
        (MonoidalClosed.pre (stdSimplexInitialVertex.{u} 1)).app Q.obj = 𝟙 _
    rw [monoidalClosed_pre_comp_app,
      CartesianMonoidalCategory.toUnit_unique (stdSimplexInitialVertex.{u} 1 ≫ CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) (𝟙 _)]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalClosed.uncurry_id_eq_ev]
  exact
    { unit := eqToHom (constantDiagram_delta1_comp_qcatArrowDom Q).symm
      counit := eqToHom hRL ≫ hBase.counit
      left_triangle := by
        have hlt := hBase.left_triangle
        have hL1 : c1 ◁ (eqToHom hRL ≫ hBase.counit) =
            eqToHom (by rw [hRL, hc1_eq, Category.assoc]) ≫
              (e.inv ◁ (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
                hBase.counit)) ≫
              eqToHom (by rw [hc1_eq, Category.comp_id, Category.comp_id]) := by
          rw [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local,
            whiskerLeft_eq_local hc1_eq hBase.counit]
          have h1 : (e.inv ≫ functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q) ◁
                hBase.counit =
              (Bicategory.associator e.inv _ _).hom ≫
                (e.inv ◁ (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
                  hBase.counit)) ≫
                (Bicategory.associator e.inv _ _).inv := by
            have hnat := Bicategory.associator_naturality_right e.inv
              (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              hBase.counit
            simpa only [Category.assoc] using (Iso.eq_comp_inv _).mpr hnat
          rw [h1]
          simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
            Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hbase_counit : functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
              hBase.counit =
            eqToHom (by
              rw [← Category.assoc, hcomp_id, Category.id_comp, Category.comp_id]) := by
          dsimp only [Bicategory.leftZigzag] at hlt
          have hu : hBase.unit = eqToHom hcomp_id.symm := rfl
          rw [hu, bicategoricalComp] at hlt
          have hbic : (BicategoricalCoherence.iso
              (f := (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q) ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              (g := functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)).hom =
              eqToHom (Category.assoc _ _ _) := by
            change (Bicategory.associator _ _ _).hom = eqToHom _
            exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _)
          rw [hbic] at hlt
          simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight_local,
            eqToHom_trans_assoc, eqToHom_trans] at hlt
          exact eqToHom_comp_cancel_local hlt
        dsimp only [Bicategory.leftZigzag]
        rw [bicategoricalComp, hL1, hbase_counit, whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local]
        have hbic : (BicategoricalCoherence.iso
            (f := (c1 ≫ qcatArrowDom Q) ≫ c1)
            (g := c1 ≫ qcatArrowDom Q ≫ c1)).hom =
            eqToHom (Category.assoc _ _ _) := by
          change (Bicategory.associator _ _ _).hom = eqToHom _
          exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _)
        rw [hbic]
        simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          eqToIso.hom, eqToIso.inv, eqToHom_trans]
      right_triangle := by
        have hrt := hBase.right_triangle
        have hR1 : (eqToHom hRL ≫ hBase.counit) ▷ qcatArrowDom Q =
            eqToHom (by rw [hRL, ← hR_eq, Category.assoc, Category.assoc]; rfl) ≫
              ((hBase.counit ▷ functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q) ▷ e.hom) ≫
              eqToHom (by rw [Category.id_comp, ← hR_eq, Category.id_comp]) := by
          rw [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local]
          have hwr : hBase.counit ▷ qcatArrowDom Q =
              eqToHom (by rw [← hR_eq]) ≫
                (hBase.counit ▷ (functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫ e.hom)) ≫
                eqToHom (by rw [← hR_eq]) := by
            generalize_proofs p1 p2
            revert p1 p2
            dsimp only [e]
            rw [← hR_eq]; intro _ _; simp
          rw [hwr]
          have h1 : hBase.counit ▷
                (functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫ e.hom) =
              (Bicategory.associator _ _ e.hom).inv ≫
                ((hBase.counit ▷ functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q) ▷ e.hom) ≫
                (Bicategory.associator _ _ e.hom).hom := by
            rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_left]
          rw [h1]
          simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
            Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hbase_counit : hBase.counit ▷ functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q =
            eqToHom (by
              rw [Category.assoc, hcomp_id, Category.comp_id, Category.id_comp]) := by
          dsimp only [Bicategory.rightZigzag] at hrt
          have hu : hBase.unit = eqToHom hcomp_id.symm := rfl
          rw [hu, bicategoricalComp] at hrt
          have hbic : (BicategoricalCoherence.iso
              (f := functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q)
              (g := (functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q) ≫
                functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q)).hom =
              eqToHom (Category.assoc _ _ _).symm := by
            change (α_ (functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q)
              (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              (functorQCatRestriction (stdSimplexInitialVertex.{u} 1) Q)).inv = eqToHom _
            exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso _ _ _)
          rw [hbic] at hrt
          simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom_local,
            eqToHom_trans_assoc, eqToHom_trans] at hrt
          exact eqToHom_comp_cancel_local hrt
        dsimp only [Bicategory.rightZigzag]
        rw [bicategoricalComp, hR1, hbase_counit, eqToHom_whiskerRight_local, whiskerLeft_eqToHom_local]
        have hbic : (BicategoricalCoherence.iso
            (f := qcatArrowDom Q ≫ c1 ≫ qcatArrowDom Q)
            (g := (qcatArrowDom Q ≫ c1) ≫ qcatArrowDom Q)).hom =
            eqToHom (Category.assoc _ _ _).symm := by
          change (α_ (qcatArrowDom Q) c1 (qcatArrowDom Q)).inv = eqToHom _
          exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso _ _ _)
        rw [hbic]
        simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          eqToIso.hom, eqToIso.inv, eqToHom_trans] }

private lemma qcatConstantDelta1Adj_unit (Q : SSet.QCat.{u}) :
    (qcatConstantDelta1Adj Q).unit = eqToHom (constantDiagram_delta1_comp_qcatArrowDom Q).symm := rfl

/-- `qcatCommaDelta1Eval0 Q` is a bicategorical equivalence. -/
private theorem isBicategoricalEquivalence_qcatCommaDelta1Eval0 (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (qcatCommaDelta1Eval0 Q) := by
  let adj1 := qcatConstantDelta1Adj Q
  have hunit_eq : adj1.unit = eqToHom (constantDiagram_delta1_comp_qcatArrowDom Q).symm :=
    qcatConstantDelta1Adj_unit Q
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_fst, hΦ₁_snd, hdom, hcod, hLdom, hcell⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adj1
  have h2iso : Nonempty (Φ₁ ≅ qcatCommaDelta1Eval0 Q) := by
    refine qcatCocomma_twoIso_of_arrow_twoCell_eq Φ₁ (qcatCommaDelta1Eval0 Q)
      (hΦ₁_fst.trans (qcatCommaDelta1Eval0_fst Q).symm)
      (hΦ₁_snd.trans (qcatCommaDelta1Eval0_snd Q).symm)
      (by rw [hdom, ← qcatCommaDelta1Eval0_fst Q]; rfl)
      (by
        rw [hcod, ← qcatCommaDelta1Eval0_snd Q, Category.assoc]
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((qcatCommaDelta1Eval0 Q).hom ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom) ≫
            (qcatArrowDom Q).hom =
          ((qcatCommaDelta1Eval0 Q).hom ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom) ≫
            (qcatArrowCod Q).hom
        rw [Category.assoc, Category.assoc]
        congr 1
        exact (Limits.pullback.condition (f := (qcatArrowCod Q).hom) (g := (qcatArrowDom Q).hom)).symm)
      ?_
    have hL : twoCellOfQCatArrow (Φ₁ ≫ qcatCocommaArrow (qcatArrowDom Q)) =
        eqToHom hdom ≫
          (Bicategory.rightUnitor _).inv ≫
          (qcatCommaFst _ ◁ adj1.unit) ≫
          (Bicategory.associator _ _ _).inv ≫
          ((eqToHom hLdom.symm ≫ twoCellOfQCatArrow (qcatCommaArrow _) ≫
            eqToHom rfl) ▷ qcatArrowDom Q) ≫
          eqToHom hcod.symm := by
      have h' := congrArg (fun x ↦ eqToHom hdom ≫ x ≫ eqToHom hcod.symm) hcell
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    have hcr := twoCellOfQCatArrow_comp_right
      (qcatCommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)))
      (qcatArrowDom Q)
    rw [hL, hunit_eq,
      twoCellOfQCatArrow_eq_of_eq (qcatCommaDelta1Eval0_arrow Q)]
    simp only [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      eqToIso.inv, whiskerLeft_eqToHom_local, Bicategory.comp_whiskerRight,
      eqToHom_whiskerRight_local, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [← hcr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨e⟩ := h2iso
  exact hΦ₁_eq.of_iso e

/-- Limit mate `2`-cell `limK' ⟶ res_f ≫ limK` for `f : K ⟶ K'` and adjunctions
`c_K ⊣ limK`, `c_{K'} ⊣ limK'`. -/
private def limitMateTwoCell {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {limK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {limK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) limK)
    (adjK' : Bicategory.Adjunction
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) limK') :
    limK' ⟶ functorQCatRestriction f Q ≫ limK :=
  (Bicategory.rightUnitor limK').inv ≫
    (limK' ◁ adjK.unit) ≫
    (Bicategory.associator limK' _ limK).inv ≫
    (((eqToHom (by rw [← constantDiagram_comp_restriction f Q]) :
        limK' ≫ constantDiagram K Q (canonicalFunctorQuasicategory K Q) ⟶
        limK' ≫ constantDiagram K' Q (canonicalFunctorQuasicategory K' Q) ≫
          functorQCatRestriction f Q) ≫
      (Bicategory.associator limK' _ _).inv ≫
      (adjK'.counit ▷ functorQCatRestriction f Q) ≫
      (Bicategory.leftUnitor (functorQCatRestriction f Q)).hom) ▷ limK)

/-- The simplicial square-to-triangle map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending
`(0, 0) ↦ 0`, `(1, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 1) ↦ 2`. -/
private def sqToTriLimit : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) where
  app m := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦
      if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then (0 : Fin 3)
      else if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then (1 : Fin 3)
      else (2 : Fin 3),
     fun a b hab ↦ by
      dsimp only
      have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
      have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
      generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom a = a1 at h1 ⊢
      generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom b = b1 at h1 ⊢
      generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom a = a2 at h2 ⊢
      generalize (SSet.stdSimplex.objEquiv p.2).toOrderHom b = b2 at h2 ⊢
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp_all⟩)
  naturality _ _ _ := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    ext i; rfl

private lemma sqToTriLimit_zero_right :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
        ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero.{u}) ≫
        sqToTriLimit.{u} =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ stdSimplexInitialVertex.{u} 2 := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  rfl

private lemma sqToTriLimit_one_right :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
        ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne.{u}) ≫
        sqToTriLimit.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (if (1 : Fin 2) = 0 then (0 : Fin 3)
    else if (SSet.stdSimplex.objEquiv x).toOrderHom i = 0 then 1 else 2) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = k
  fin_cases k <;> rfl

private lemma sqToTriLimit_zero_left :
    (λ_ (Δ[1] : SSet.{u})).inv ≫
        (EnrichedMappingCylinder.standardIntervalZero.{u} ▷ (Δ[1] : SSet.{u})) ≫
        sqToTriLimit.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (if (SSet.stdSimplex.objEquiv x).toOrderHom i = 0 then (0 : Fin 3)
    else if (0 : Fin 2) = 0 then 1 else 2) =
    (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = k
  fin_cases k <;> rfl

private lemma sqToTriLimit_one_left :
    (λ_ (Δ[1] : SSet.{u})).inv ≫
        (EnrichedMappingCylinder.standardIntervalOne.{u} ▷ (Δ[1] : SSet.{u})) ≫
        sqToTriLimit.{u} =
      SSet.stdSimplex.δ (1 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (if (SSet.stdSimplex.objEquiv x).toOrderHom i = 0 then (0 : Fin 3)
    else if (1 : Fin 2) = 0 then 1 else 2) =
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = k
  fin_cases k <;> rfl

/-- Fundamental mate-unit identity: precomposing `c_{K'} ◁ limitMateTwoCell` with `adjK'.unit`
recovers `adjK.unit` (up to `c_K = c_{K'} ≫ res_f`). -/
private lemma unit_comp_whiskerLeft_limitMateTwoCell
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {limK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {limK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) limK)
    (adjK' : Bicategory.Adjunction
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) limK') :
    adjK'.unit ≫
        (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q) ◁
          limitMateTwoCell f Q adjK adjK') ≫
        eqToHom (by rw [← Category.assoc, constantDiagram_comp_restriction f Q]) =
      adjK.unit := by
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction f Q
  have hcK : cK' ≫ res = cK := constantDiagram_comp_restriction f Q
  -- Extract `cK' ◁ adjK'.counit` from `adjK'.left_triangle`:
  have hlt : adjK'.unit ▷ cK' ≫ eqToHom (Category.assoc cK' limK' cK') ≫
      (cK' ◁ adjK'.counit) = eqToHom (by rw [Category.id_comp, Category.comp_id]) := by
    have h := adjK'.left_triangle
    dsimp only [Bicategory.leftZigzag] at h
    rw [bicategoricalComp] at h
    have hbic : (BicategoricalCoherence.iso
        (f := (cK' ≫ limK') ≫ cK') (g := cK' ≫ limK' ≫ cK')).hom =
        eqToHom (Category.assoc cK' limK' cK') := by
      change (Bicategory.associator cK' limK' cK').hom = eqToHom _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso cK' limK' cK')
    rw [hbic] at h
    simpa only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_trans] using h
  -- Helper: associator conjugation for `f ◁ (g ◁ α)` in strict `SSet.QCat`.
  have hwl_assoc : ∀ {A B C D : SSet.QCat.{u}} (x : A ⟶ B) (y : B ⟶ C) {z₁ z₂ : C ⟶ D}
      (α : z₁ ⟶ z₂),
      x ◁ (y ◁ α) =
        eqToHom (Category.assoc x y z₁).symm ≫ ((x ≫ y) ◁ α) ≫
          eqToHom (Category.assoc x y z₂) := by
    intro A B C D x y z₁ z₂ α
    have hnat := Bicategory.associator_naturality_right x y α
    have h' := (Iso.eq_inv_comp (Bicategory.associator x y z₁)).mpr hnat.symm
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] using h'
  have hwr_assoc : ∀ {A B C D : SSet.QCat.{u}} {x₁ x₂ : A ⟶ B} (α : x₁ ⟶ x₂)
      (y : B ⟶ C) (z : C ⟶ D),
      (α ▷ y) ▷ z =
        eqToHom (Category.assoc x₁ y z) ≫ (α ▷ (y ≫ z)) ≫
          eqToHom (Category.assoc x₂ y z).symm := by
    intro A B C D x₁ x₂ α y z
    have hnat := Bicategory.associator_naturality_left α y z
    have h' := (Iso.eq_comp_inv (Bicategory.associator x₂ y z)).mpr hnat
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] using h'
  have hwl_wr : ∀ {A B C D : SSet.QCat.{u}} (x : A ⟶ B) {y₁ y₂ : B ⟶ C} (α : y₁ ⟶ y₂)
      (z : C ⟶ D),
      x ◁ (α ▷ z) =
        eqToHom (Category.assoc x y₁ z).symm ≫ ((x ◁ α) ▷ z) ≫
          eqToHom (Category.assoc x y₂ z) := by
    intro A B C D x y₁ y₂ α z
    have hnat := Bicategory.associator_naturality_middle x α z
    have h' := (Iso.eq_inv_comp (Bicategory.associator x y₁ z)).mpr hnat.symm
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] using h'
  dsimp only [limitMateTwoCell]
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local,
    Category.assoc, eqToHom_trans_assoc]
  -- Rewrite `cK' ◁ (limK' ◁ adjK.unit)` and apply `whisker_exchange` with `adjK'.unit`:
  rw [hwl_assoc cK' limK' adjK.unit]
  have hexch := Bicategory.whisker_exchange adjK'.unit adjK.unit
  have hstep1 : adjK'.unit ≫ eqToHom (Category.assoc cK' limK' (𝟙 Q)).symm ≫
      ((cK' ≫ limK') ◁ adjK.unit) =
      eqToHom (Category.id_comp (𝟙 Q)).symm ≫ (𝟙 Q ◁ adjK.unit) ≫
        (adjK'.unit ▷ (cK ≫ limK)) := by
    have h1 : adjK'.unit ≫ eqToHom (by rw [Category.comp_id] : cK' ≫ limK' = (cK' ≫ limK') ≫ 𝟙 Q) =
        eqToHom (Category.id_comp (𝟙 Q)).symm ≫ (adjK'.unit ▷ 𝟙 Q) := by
      have hnat := (Bicategory.rightUnitor_naturality adjK'.unit).symm
      simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom] at hnat
      have h' := congrArg (fun x ↦ eqToHom (Category.comp_id (𝟙 Q)).symm ≫ x ≫
        eqToHom (Category.comp_id (cK' ≫ limK')).symm) hnat
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    calc adjK'.unit ≫ eqToHom (Category.assoc cK' limK' (𝟙 Q)).symm ≫
            ((cK' ≫ limK') ◁ adjK.unit)
        = (adjK'.unit ≫ eqToHom (by rw [Category.comp_id])) ≫ ((cK' ≫ limK') ◁ adjK.unit) := by
            simp only [Category.assoc]
      _ = eqToHom (Category.id_comp (𝟙 Q)).symm ≫ (adjK'.unit ▷ 𝟙 Q) ≫
            ((cK' ≫ limK') ◁ adjK.unit) := by rw [h1]; exact Category.assoc _ _ _
      _ = eqToHom (Category.id_comp (𝟙 Q)).symm ≫ (𝟙 Q ◁ adjK.unit) ≫
            (adjK'.unit ▷ (cK ≫ limK)) := by rw [hexch]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [← Category.assoc (eqToHom (Category.assoc cK' limK' (𝟙 Q)).symm),
    ← Category.assoc adjK'.unit, hstep1]
  -- Now combine `adjK'.unit ▷ (cK ≫ limK)` with `cK' ◁ ((adjK'.counit ▷ res) ▷ limK)`:
  rw [hwl_wr cK' (adjK'.counit ▷ res) limK, hwl_wr cK' adjK'.counit res,
    Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
    eqToHom_whiskerRight_local, eqToHom_whiskerRight_local,
    hwr_assoc (cK' ◁ adjK'.counit) res limK]
  have hunit_split : adjK'.unit ▷ (cK ≫ limK) =
      eqToHom (by simp only [← hcK, Category.assoc]) ≫
        ((adjK'.unit ▷ cK') ▷ (res ≫ limK)) ≫
        eqToHom (by simp only [← hcK, Category.assoc]) := by
    have hwr_eq : ∀ {A B C : SSet.QCat.{u}} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C}
        (h : g₁ = g₂) (α : f₁ ⟶ f₂),
        α ▷ g₁ = eqToHom (by rw [h]) ≫ (α ▷ g₂) ≫ eqToHom (by rw [h]) := by
      intro _ _ _ _ _ _ _ h α; subst h; simp
    have hwr1 := hwr_eq (show cK ≫ limK = cK' ≫ res ≫ limK by rw [← hcK, Category.assoc])
      adjK'.unit
    have hwr2 : adjK'.unit ▷ (cK' ≫ res ≫ limK) =
        eqToHom (Category.assoc _ _ _).symm ≫ ((adjK'.unit ▷ cK') ▷ (res ≫ limK)) ≫
          eqToHom (Category.assoc _ _ _) := by
      have h' := congrArg (fun x ↦ eqToHom (Category.assoc _ _ _).symm ≫ x ≫
        eqToHom (Category.assoc _ _ _)) (hwr_assoc adjK'.unit cK' (res ≫ limK)).symm
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    rw [hwr1, hwr2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  -- Simplify the middle triangle using `hlt`:
  have hmid : (adjK'.unit ▷ (cK ≫ limK)) ≫
      eqToHom (by simp only [← hcK, Category.assoc]; rfl) ≫
      ((cK' ◁ adjK'.counit) ▷ (res ≫ limK)) =
      eqToHom (by simp only [← hcK, Category.assoc, Category.id_comp, Category.comp_id]) := by
    rw [hunit_split]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have htri : ((adjK'.unit ▷ cK') ▷ (res ≫ limK)) ≫
        (eqToHom (Category.assoc cK' limK' cK') ▷ (res ≫ limK)) ≫
        ((cK' ◁ adjK'.counit) ▷ (res ≫ limK)) =
        eqToHom (by rw [Category.id_comp, Category.comp_id]) ▷ (res ≫ limK) := by
      rw [← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, hlt]
    rw [eqToHom_whiskerRight_local, eqToHom_whiskerRight_local] at htri
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using
      congrArg (fun x ↦ eqToHom (by simp only [← hcK, Category.assoc]) ≫ x) htri
  have hmid_assoc : ∀ {X : Q ⟶ Q}
      (rest : ((cK' ≫ 𝟙 (functorQCat K' Q (canonicalFunctorQuasicategory K' Q))) ≫ res ≫ limK) ⟶ X),
      (adjK'.unit ▷ (cK ≫ limK)) ≫
        eqToHom (by simp only [← hcK, Category.assoc]; rfl) ≫
        ((cK' ◁ adjK'.counit) ▷ (res ≫ limK)) ≫ rest =
      eqToHom (by simp only [← hcK, Category.assoc, Category.id_comp, Category.comp_id]) ≫ rest := by
    intro X rest
    simpa only [Category.assoc] using congrArg (· ≫ rest) hmid
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [hmid_assoc]
  simp only [eqToHom_trans]
  have hlu := Bicategory.leftUnitor_naturality adjK.unit
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom] at hlu
  have h' := congrArg (fun x ↦ eqToHom (Category.id_comp (𝟙 Q)).symm ≫ x) hlu
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] using h'

/-- The 2-cell triangle relating `Φ_{K'}`, `limitMateTwoCell`, and `qcatCommaConstantRes f Q ≫ Φ_K`. -/
private lemma limitMate_comma_triangle
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {limK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {limK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) limK)
    (adjK' : Bicategory.Adjunction
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) limK')
    (g : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ qcatArrow Q)
    (hg_dom : g ≫ qcatArrowDom Q = limK')
    (hg_cod : g ≫ qcatArrowCod Q = functorQCatRestriction f Q ≫ limK)
    (hg_cell : eqToHom hg_dom.symm ≫ twoCellOfQCatArrow g ≫ eqToHom hg_cod =
      limitMateTwoCell f Q adjK adjK')
    (ΦK : qcatComma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ⟶
      qcatCocomma limK)
    (ΦK' : qcatComma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatCocomma limK')
    (hdomK : (ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowDom Q =
      qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (hcodK : (ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowCod Q =
      qcatCommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫ limK)
    (hLdomK : qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        constantDiagram K Q (canonicalFunctorQuasicategory K Q))
    (hcellK : eqToHom hdomK.symm ≫ twoCellOfQCatArrow (ΦK ≫ qcatCocommaArrow limK) ≫
        eqToHom hcodK =
      (Bicategory.rightUnitor (qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))).inv ≫
        (qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ◁ adjK.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom hLdomK.symm ≫
          twoCellOfQCatArrow (qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q))) ≫
          eqToHom (rfl : qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
            qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
            qcatCommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))) ▷ limK))
    (hdomK' : (ΦK' ≫ qcatCocommaArrow limK') ≫ qcatArrowDom Q =
      qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hcodK' : (ΦK' ≫ qcatCocommaArrow limK') ≫ qcatArrowCod Q =
      qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ limK')
    (hLdomK' : qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        qcatArrowDom (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))
    (hcellK' : eqToHom hdomK'.symm ≫ twoCellOfQCatArrow (ΦK' ≫ qcatCocommaArrow limK') ≫
        eqToHom hcodK' =
      (Bicategory.rightUnitor (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))).inv ≫
        (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ◁ adjK'.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom hLdomK'.symm ≫
          twoCellOfQCatArrow (qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) ≫
          eqToHom (rfl : qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))) ▷ limK')) :
    let a₁ := ΦK' ≫ qcatCocommaArrow limK'
    let a₂ := qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ g
    let a₃ := qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK
    ∃ (hmid : a₁ ≫ qcatArrowCod Q = a₂ ≫ qcatArrowDom Q)
      (hdom : a₁ ≫ qcatArrowDom Q = a₃ ≫ qcatArrowDom Q)
      (hcod : a₂ ≫ qcatArrowCod Q = a₃ ≫ qcatArrowCod Q),
      twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂ =
        eqToHom hdom ≫ twoCellOfQCatArrow a₃ ≫ eqToHom hcod.symm := by
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction f Q
  let a₁ := ΦK' ≫ qcatCocommaArrow limK'
  let a₂ := qcatCommaSnd cK' ≫ g
  let a₃ := qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK
  have hres_fst : qcatCommaConstantRes f Q ≫ qcatCommaFst cK = qcatCommaFst cK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hres_arrow : qcatCommaConstantRes f Q ≫ qcatCommaArrow cK =
      qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hres_snd : qcatCommaConstantRes f Q ≫ qcatCommaSnd cK = qcatCommaSnd cK' ≫ res := by
    change qcatCommaConstantRes f Q ≫ qcatCommaArrow cK ≫ qcatArrowCod _ =
      (qcatCommaArrow cK' ≫ qcatArrowCod _) ≫ res
    rw [← Category.assoc, hres_arrow, Category.assoc, qcatArrowCod_naturality_local,
      Category.assoc]
  have hmid : a₁ ≫ qcatArrowCod Q = a₂ ≫ qcatArrowDom Q := by
    dsimp only [a₁, a₂]
    rw [hcodK', Category.assoc, hg_dom]
  have hdom : a₁ ≫ qcatArrowDom Q = a₃ ≫ qcatArrowDom Q := by
    dsimp only [a₁, a₃]
    rw [hdomK', Category.assoc, hdomK, hres_fst]
  have hcod : a₂ ≫ qcatArrowCod Q = a₃ ≫ qcatArrowCod Q := by
    dsimp only [a₂, a₃]
    rw [Category.assoc, hg_cod, Category.assoc, hcodK, ← Category.assoc (qcatCommaSnd cK'),
      ← hres_snd, Category.assoc]
  refine ⟨hmid, hdom, hcod, ?_⟩
  -- Express `twoCellOfQCatArrow a₁`, `twoCellOfQCatArrow a₂`, `twoCellOfQCatArrow a₃`:
  have ha₁ : twoCellOfQCatArrow a₁ =
      eqToHom hdomK' ≫
        (Bicategory.rightUnitor (qcatCommaFst cK')).inv ≫
        (qcatCommaFst cK' ◁ adjK'.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom hLdomK'.symm ≫ twoCellOfQCatArrow (qcatCommaArrow cK') ≫ eqToHom rfl) ▷ limK') ≫
        eqToHom hcodK'.symm := by
    have h' := congrArg (fun x ↦ eqToHom hdomK' ≫ x ≫ eqToHom hcodK'.symm) hcellK'
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h'
  have ha₂ : twoCellOfQCatArrow a₂ =
      eqToHom (by rw [Category.assoc, hg_dom]) ≫
        (qcatCommaSnd cK' ◁ limitMateTwoCell f Q adjK adjK') ≫
        eqToHom (by rw [Category.assoc, hg_cod]) := by
    dsimp only [a₂]
    rw [twoCellOfQCatArrow_comp_left (qcatCommaSnd cK') g]
    have h' := congrArg (fun x ↦ qcatCommaSnd cK' ◁ x) hg_cell
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local] at h'
    have h'' := congrArg (fun x ↦
      eqToHom (show (qcatCommaSnd cK' ≫ g) ≫ qcatArrowDom Q = qcatCommaSnd cK' ≫ limK' by
        rw [Category.assoc, hg_dom]) ≫ x ≫
      eqToHom (show qcatCommaSnd cK' ≫ res ≫ limK = (qcatCommaSnd cK' ≫ g) ≫ qcatArrowCod Q by
        rw [Category.assoc, hg_cod])) h'
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h''
  have ha₃_step : twoCellOfQCatArrow (qcatCommaConstantRes f Q ≫ qcatCommaArrow cK) =
      eqToHom (by rw [hres_arrow, Category.assoc, qcatArrowDom_naturality_local,
          ← Category.assoc]) ≫
        (twoCellOfQCatArrow (qcatCommaArrow cK') ▷ res) ≫
        eqToHom (by rw [hres_arrow, Category.assoc, Category.assoc,
          qcatArrowCod_naturality_local]) := by
    have h1 := twoCellOfQCatArrow_comp_right (qcatCommaArrow cK') res
    have h2 : twoCellOfQCatArrow (qcatCommaConstantRes f Q ≫ qcatCommaArrow cK) =
        eqToHom (by rw [hres_arrow]) ≫
          twoCellOfQCatArrow
            (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
          eqToHom (by rw [hres_arrow]) := by
      have haux : ∀ {a b : qcatComma cK' ⟶ qcatArrow (functorQCat K Q (canonicalFunctorQuasicategory K Q))}
          (hab : a = b),
          twoCellOfQCatArrow a = eqToHom (by rw [hab]) ≫ twoCellOfQCatArrow b ≫ eqToHom (by rw [hab]) := by
        intro a b hab; subst hab; simp
      exact haux hres_arrow
    rw [h2]
    have h3 := congrArg (fun x ↦
      eqToHom (show (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
          qcatArrowDom _ = (qcatCommaArrow cK' ≫ qcatArrowDom _) ≫ res by
        rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]) ≫ x ≫
      eqToHom (show (qcatCommaArrow cK' ≫ qcatArrowCod _) ≫ res =
          (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
            qcatArrowCod _ by
        rw [Category.assoc, Category.assoc, qcatArrowCod_naturality_local])) h1
    have h4 : twoCellOfQCatArrow
        (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) =
        eqToHom (show (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
            qcatArrowDom _ = (qcatCommaArrow cK' ≫ qcatArrowDom _) ≫ res by
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]) ≫
          (twoCellOfQCatArrow (qcatCommaArrow cK') ▷ res) ≫
          eqToHom (show (qcatCommaArrow cK' ≫ qcatArrowCod _) ≫ res =
            (qcatCommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
              qcatArrowCod _ by
          rw [Category.assoc, Category.assoc, qcatArrowCod_naturality_local]) := by
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h3
    rw [h4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have ha₃ : twoCellOfQCatArrow a₃ =
      eqToHom (by rw [Category.assoc, hdomK, hres_fst]) ≫
        (Bicategory.rightUnitor (qcatCommaFst cK')).inv ≫
        (qcatCommaFst cK' ◁ adjK.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom (by rw [hLdomK', Category.assoc, constantDiagram_comp_restriction f Q]) ≫
          (twoCellOfQCatArrow (qcatCommaArrow cK') ▷ res) ≫
          eqToHom rfl) ▷ limK) ≫
        eqToHom (by
          dsimp only [a₃]
          rw [Category.assoc (qcatCommaConstantRes f Q), hcodK,
            ← Category.assoc (qcatCommaConstantRes f Q),
            hres_snd, Category.assoc]; rfl) := by
    dsimp only [a₃]
    rw [twoCellOfQCatArrow_comp_left (qcatCommaConstantRes f Q) (ΦK ≫ qcatCocommaArrow limK)]
    have h' := congrArg (fun x ↦ qcatCommaConstantRes f Q ◁ x) hcellK
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
      Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      eqToIso.inv] at h'
    -- Rewrite `qcatCommaConstantRes f Q ◁ (qcatCommaFst cK ◁ adjK.unit)` and
    -- `qcatCommaConstantRes f Q ◁ (twoCellOfQCatArrow (qcatCommaArrow cK) ▷ limK)`:
    have hwl_fst : qcatCommaConstantRes f Q ◁ (qcatCommaFst cK ◁ adjK.unit) =
        eqToHom (by rw [← Category.assoc, hres_fst]) ≫
          (qcatCommaFst cK' ◁ adjK.unit) ≫
          eqToHom (by rw [← hres_fst, Category.assoc]) := by
      have hnat := Bicategory.associator_naturality_right (qcatCommaConstantRes f Q)
        (qcatCommaFst cK) adjK.unit
      have h1 := (Iso.eq_inv_comp (Bicategory.associator _ _ _)).mpr hnat.symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h1
      rw [h1, whiskerLeft_eq_local hres_fst adjK.unit]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hwl_arr : qcatCommaConstantRes f Q ◁
          (twoCellOfQCatArrow (qcatCommaArrow cK) ▷ limK) =
        eqToHom (by
            rw [← Category.assoc (qcatCommaConstantRes f Q),
              ← Category.assoc (qcatCommaConstantRes f Q),
              hres_arrow, Category.assoc (qcatCommaArrow cK'),
              qcatArrowDom_naturality_local, ← Category.assoc]) ≫
          ((twoCellOfQCatArrow (qcatCommaArrow cK') ▷ res) ▷ limK) ≫
          eqToHom (by
            rw [← Category.assoc (qcatCommaConstantRes f Q),
              ← Category.assoc (qcatCommaConstantRes f Q),
              hres_arrow]
            exact congrArg (· ≫ limK) (by simp only [Category.assoc, qcatArrowCod_naturality_local])) := by
      have hnat := Bicategory.associator_naturality_middle (qcatCommaConstantRes f Q)
        (twoCellOfQCatArrow (qcatCommaArrow cK)) limK
      have h1 := (Iso.eq_inv_comp (Bicategory.associator _ _ _)).mpr hnat.symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h1
      rw [h1]
      have h2 := twoCellOfQCatArrow_comp_left (qcatCommaConstantRes f Q) (qcatCommaArrow cK)
      have h3 : qcatCommaConstantRes f Q ◁ twoCellOfQCatArrow (qcatCommaArrow cK) =
          eqToHom (Category.assoc _ _ _).symm ≫
            twoCellOfQCatArrow (qcatCommaConstantRes f Q ≫ qcatCommaArrow cK) ≫
            eqToHom (Category.assoc _ _ _) := by
        have h' := congrArg (fun x ↦ eqToHom (Category.assoc _ _ _).symm ≫ x ≫
          eqToHom (Category.assoc _ _ _)) h2.symm
        simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
          Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] using h'
      rw [h3, ha₃_step]
      simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hwl_fst, hwl_arr] at h'
    have h'' := congrArg (fun x ↦
      eqToHom (show (qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowDom Q =
          qcatCommaConstantRes f Q ≫ qcatCommaFst cK by rw [Category.assoc, hdomK]) ≫ x ≫
      eqToHom (show qcatCommaConstantRes f Q ≫ qcatCommaSnd cK ≫ limK =
          (qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowCod Q by
        rw [Category.assoc, hcodK])) h'
    simpa only [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h''
  -- Now combine `ha₁`, `ha₂`, `ha₃` using `whisker_exchange` + `unit_comp_whiskerLeft_limitMateTwoCell`!
  rw [ha₁, ha₂, ha₃]
  simp only [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
    eqToIso.inv, Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
    Category.assoc, eqToHom_trans_assoc]
  -- Apply `whisker_exchange` to `γ := twoCellOfQCatArrow (qcatCommaArrow cK')` and `limitMateTwoCell`:
  let γ := twoCellOfQCatArrow (qcatCommaArrow cK')
  have hexch := Bicategory.whisker_exchange γ (limitMateTwoCell f Q adjK adjK')
  have hwr_split : γ ▷ (res ≫ limK) =
      eqToHom (Category.assoc _ res limK).symm ≫ ((γ ▷ res) ▷ limK) ≫
        eqToHom (Category.assoc _ res limK) := by
    have hnat := Bicategory.associator_naturality_left γ res limK
    have h1 := (Iso.eq_inv_comp (Bicategory.associator _ res limK)).mpr hnat.symm
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] using h1
  have hlm_eq : (qcatCommaArrow cK' ≫ qcatArrowDom _) ◁ limitMateTwoCell f Q adjK adjK' =
      eqToHom (by rw [hLdomK', Category.assoc]) ≫
        (qcatCommaFst cK' ◁ (cK' ◁ limitMateTwoCell f Q adjK adjK')) ≫
        eqToHom (by rw [hLdomK', Category.assoc]) := by
    rw [whiskerLeft_eq_local hLdomK' (limitMateTwoCell f Q adjK adjK')]
    have hnat := Bicategory.associator_naturality_right (qcatCommaFst cK') cK'
      (limitMateTwoCell f Q adjK adjK')
    have h1 := (Iso.eq_comp_inv (Bicategory.associator _ _ _)).mpr hnat
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] at h1
    rw [h1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hmerge : (qcatCommaFst cK' ◁ adjK'.unit) ≫
      eqToHom rfl ≫
      (qcatCommaFst cK' ◁ (cK' ◁ limitMateTwoCell f Q adjK adjK')) ≫
      eqToHom (by rw [← Category.assoc cK', constantDiagram_comp_restriction f Q]) =
      qcatCommaFst cK' ◁ adjK.unit := by
    rw [← unit_comp_whiskerLeft_limitMateTwoCell f Q adjK adjK',
      Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local]
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  have hstep_full : (qcatCommaFst cK' ◁ adjK'.unit) ≫
      eqToHom (by rw [← Category.assoc, ← hLdomK', Category.assoc]) ≫
      (γ ▷ limK') ≫
      (qcatCommaSnd cK' ◁ limitMateTwoCell f Q adjK adjK') =
      (qcatCommaFst cK' ◁ adjK.unit) ≫
        eqToHom (by rw [← Category.assoc (qcatCommaFst cK'), ← constantDiagram_comp_restriction f Q, ← Category.assoc (qcatCommaFst cK'), ← hLdomK', Category.assoc, Category.assoc]) ≫
        ((γ ▷ res) ▷ limK) ≫
        eqToHom (Category.assoc _ res limK) := by
    calc (qcatCommaFst cK' ◁ adjK'.unit) ≫
            eqToHom (by rw [← Category.assoc, ← hLdomK', Category.assoc]) ≫
            (γ ▷ limK') ≫
            (qcatCommaSnd cK' ◁ limitMateTwoCell f Q adjK adjK')
        = (qcatCommaFst cK' ◁ adjK'.unit) ≫
            eqToHom (by rw [← Category.assoc, ← hLdomK', Category.assoc]) ≫
            ((qcatCommaArrow cK' ≫ qcatArrowDom _) ◁ limitMateTwoCell f Q adjK adjK') ≫
            eqToHom (Category.assoc _ res limK).symm ≫
            ((γ ▷ res) ▷ limK) ≫
            eqToHom (Category.assoc _ res limK) := by
              have hexch' : (γ ▷ limK') ≫
                  (qcatCommaSnd cK' ◁ limitMateTwoCell f Q adjK adjK') =
                  ((qcatCommaArrow cK' ≫ qcatArrowDom _) ◁ limitMateTwoCell f Q adjK adjK') ≫
                    (γ ▷ (res ≫ limK)) := hexch.symm
              rw [hexch', hwr_split]
      _ = ((qcatCommaFst cK' ◁ adjK'.unit) ≫
            eqToHom rfl ≫
            (qcatCommaFst cK' ◁ (cK' ◁ limitMateTwoCell f Q adjK adjK')) ≫
            eqToHom (by rw [← Category.assoc cK', constantDiagram_comp_restriction f Q])) ≫
            eqToHom (by rw [← Category.assoc (qcatCommaFst cK'), ← constantDiagram_comp_restriction f Q, ← Category.assoc (qcatCommaFst cK'), ← hLdomK', Category.assoc, Category.assoc]) ≫
            ((γ ▷ res) ▷ limK) ≫
            eqToHom (Category.assoc _ res limK) := by
              rw [hlm_eq]
              simp only [Category.assoc, eqToHom_trans_assoc]
      _ = (qcatCommaFst cK' ◁ adjK.unit) ≫
            eqToHom (by rw [← Category.assoc (qcatCommaFst cK'), ← constantDiagram_comp_restriction f Q, ← Category.assoc (qcatCommaFst cK'), ← hLdomK', Category.assoc, Category.assoc]) ≫
            ((γ ▷ res) ▷ limK) ≫
            eqToHom (Category.assoc _ res limK) := by rw [hmerge]
  -- Cleanly substitute `hstep_full` into the goal!
  have hgoal := congrArg (fun x ↦
    eqToHom (show a₁ ≫ qcatArrowDom Q = qcatCommaFst cK' ≫ 𝟙 Q by
      dsimp only [a₁]; rw [hdomK', Category.comp_id]) ≫ x ≫
      eqToHom (show qcatCommaSnd cK' ≫ res ≫ limK = a₂ ≫ qcatArrowCod Q by
        dsimp only [a₂]; rw [Category.assoc, hg_cod])) hstep_full
  simpa only [γ, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hgoal

/-- Given a map `f : K ⟶ K'` and limit adjunctions on `K` and `K'`, construct the mate arrow
`g_f : Fun(K', Q) ⟶ Fun(Δ[1], Q)` and the comparison map `ψ_f : qcatComma c_{K'} ⟶ qcatComma c_{Δ[1]}`
whose induced map into `Fun(K', Q) ×_{Fun(Δ[1], Q)} qcatComma c_{Δ[1]}` is a bicategorical
equivalence and commutes strictly with evaluation at `0` (`Φ_{K'}`) and at `1` (`Φ_K`). -/
private theorem qcatComma_to_delta1Pullback_equiv
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {limK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {limK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) limK)
    (adjK' : Bicategory.Adjunction
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) limK')
    (ΦK : qcatComma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ⟶
      qcatCocomma limK)
    (ΦK' : qcatComma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatCocomma limK')
    (hΦK'_eq : IsBicategoricalEquivalence ΦK')
    (hΦK'_snd : ΦK' ≫ qcatCocommaSnd limK' =
      qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hdomK : (ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowDom Q =
      qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (hcodK : (ΦK ≫ qcatCocommaArrow limK) ≫ qcatArrowCod Q =
      qcatCommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫ limK)
    (hLdomK : qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        constantDiagram K Q (canonicalFunctorQuasicategory K Q))
    (hcellK : eqToHom hdomK.symm ≫ twoCellOfQCatArrow (ΦK ≫ qcatCocommaArrow limK) ≫
        eqToHom hcodK =
      (Bicategory.rightUnitor (qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))).inv ≫
        (qcatCommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ◁ adjK.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom hLdomK.symm ≫
          twoCellOfQCatArrow (qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q))) ≫
          eqToHom (rfl : qcatCommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
            qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
            qcatCommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))) ▷ limK))
    (hdomK' : (ΦK' ≫ qcatCocommaArrow limK') ≫ qcatArrowDom Q =
      qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hcodK' : (ΦK' ≫ qcatCocommaArrow limK') ≫ qcatArrowCod Q =
      qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ limK')
    (hLdomK' : qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        qcatArrowDom (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))
    (hcellK' : eqToHom hdomK'.symm ≫ twoCellOfQCatArrow (ΦK' ≫ qcatCocommaArrow limK') ≫
        eqToHom hcodK' =
      (Bicategory.rightUnitor (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))).inv ≫
        (qcatCommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ◁ adjK'.unit) ≫
        (Bicategory.associator _ _ _).inv ≫
        ((eqToHom hLdomK'.symm ≫
          twoCellOfQCatArrow (qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) ≫
          eqToHom (rfl : qcatCommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            qcatCommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))) ▷ limK')) :
    let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
    let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
    ∃ (g : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ qcatArrow Q)
      (ψ : qcatComma cK' ⟶ qcatComma c1)
      (_hg_dom : g ≫ qcatArrowDom Q = limK')
      (_hg_cod : g ≫ qcatArrowCod Q = functorQCatRestriction f Q ≫ limK)
      (_hψ_fst : ψ ≫ qcatCommaFst c1 = qcatCommaFst cK')
      (hψ_snd : ψ ≫ qcatCommaSnd c1 = qcatCommaSnd cK' ≫ g)
      (_hψ_cod : ψ ≫ qcatCommaArrow c1 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) =
        qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK),
      ∀ (P : SSet.{u}) [SSet.Quasicategory P]
        (fstP : P ⟶ (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj)
        (sndP : P ⟶ (qcatComma c1).obj)
        (hpbP : IsPullback fstP sndP g.hom (qcatCommaSnd c1).hom),
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (hpbP.lift (qcatCommaSnd cK').hom ψ.hom
              (by
                change (qcatCommaSnd cK' ≫ g).hom = (ψ ≫ qcatCommaSnd c1).hom
                rw [hψ_snd])) :
            qcatComma cK' ⟶ ⟨P, inferInstance⟩) := by
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let Z := qcatComma cK'
  obtain ⟨g, hg_dom, hg_cod, hg_cell⟩ := exists_qcatArrow_of_twoCell (limitMateTwoCell f Q adjK adjK')
  obtain ⟨hmid, hdom, hcod, htri⟩ :=
    limitMate_comma_triangle f Q adjK adjK' g hg_dom hg_cod hg_cell
      ΦK ΦK' hdomK hcodK hLdomK hcellK hdomK' hcodK' hLdomK' hcellK'
  let a₁ : Z ⟶ qcatArrow Q := ΦK' ≫ qcatCocommaArrow limK'
  let a₂ : Z ⟶ qcatArrow Q := qcatCommaSnd cK' ≫ g
  let a₃ : Z ⟶ qcatArrow Q := qcatCommaConstantRes f Q ≫ ΦK ≫ qcatCocommaArrow limK
  obtain ⟨σ, hσ2, hσ0, hσ1⟩ := exists_twoSimplex_of_twoCell_comp a₁ a₂ a₃ hmid hdom hcod htri
  let σ_map : Z.obj ⊗ (Δ[2] : SSet.{u}) ⟶ Q.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)
  have hσ_face : ∀ (k : Fin 3) (a : Z ⟶ qcatArrow Q),
      ((ihom Z.obj).obj Q.obj).δ k σ = qcatArrowToEdgeSimplex a →
      (Z.obj ◁ SSet.stdSimplex.δ k) ≫ σ_map =
        (β_ Z.obj (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry a.hom := by
    intro k a hk
    dsimp only [σ_map]
    rw [← MonoidalClosed.uncurry_natural_left]
    have hd : SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm (((ihom Z.obj).obj Q.obj).δ k σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    rw [hd, hk]
    dsimp only [qcatArrowToEdgeSimplex]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  let arr_hom : Z.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    MonoidalClosed.curry (MonoidalClosed.curry
      ((α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) Z.obj).inv ≫
        (β_ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) Z.obj).hom ≫
        (Z.obj ◁ sqToTriLimit) ≫ σ_map))
  let arr : Z ⟶ qcatArrow (functorQCat (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) :=
    ObjectProperty.homMk arr_hom
  have harr_eval : ∀ (U : SimplexCategoryᵒᵖ) (t₁ : (Δ[1] : SSet.{u}).obj U)
      (t₂ : (Δ[1] : SSet.{u}).obj U) (z : Z.obj.obj U),
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry arr.hom)).app U (t₁, (t₂, z)) =
        σ_map.app U (z, sqToTriLimit.app U (t₁, t₂)) := by
    intro U t₁ t₂ z
    change (MonoidalClosed.uncurry (MonoidalClosed.uncurry arr_hom)).app U (t₁, (t₂, z)) = _
    dsimp only [arr_hom]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  -- Boundary 1: `arr ≫ qcatArrowDom (Fun(Δ[1], Q)) = qcatCommaFst cK' ≫ c1`
  have harr_dom : arr ≫ qcatArrowDom (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
      qcatCommaFst cK' ≫ c1 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ qcatArrowDom (functorQCat (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom).app U (t, z) =
        σ_map.app U (z, sqToTriLimit.app U (t, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit)) :=
      harr_eval U t (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) z
    have hsq : sqToTriLimit.app U (t, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) =
        (SSet.stdSimplex.δ (2 : Fin 3)).app U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) := by
      have h1 := congrFun (congrArg (fun k ↦ k.app U) sqToTriLimit_zero_right) t
      change sqToTriLimit.app U (t, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) =
        (stdSimplexInitialVertex.{u} 2).app U PUnit.unit at h1
      rw [h1]
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rfl
    rw [hL, hsq]
    have hf := congrFun (congrArg (fun k ↦ k.app U) (hσ_face 2 a₁ hσ2))
      (z, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit)
    change σ_map.app U (z, (SSet.stdSimplex.δ (2 : Fin 3)).app U
        (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit)) =
      (MonoidalClosed.uncurry a₁.hom).app U
        (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, z) at hf
    rw [hf]
    have hL' : (MonoidalClosed.uncurry a₁.hom).app U
        (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, z) =
        (a₁ ≫ qcatArrowDom Q).hom.app U z := rfl
    have hR' : (MonoidalClosed.uncurry (qcatCommaFst cK' ≫ c1).hom).app U (t, z) =
        (qcatCommaFst cK').hom.app U z := by
      change (MonoidalClosed.uncurry ((qcatCommaFst cK').hom ≫ c1.hom)).app U (t, z) = _
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [c1, constantDiagram]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    rw [hL', hR']
    exact congrFun (congrArg (fun k ↦ k.hom.app U) hdomK') z
  -- Boundary 2: `arr ≫ qcatArrowCod (Fun(Δ[1], Q)) = a₂`
  have harr_cod : arr ≫ qcatArrowCod (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) = a₂ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ qcatArrowCod (functorQCat (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom).app U (t, z) =
        σ_map.app U (z, sqToTriLimit.app U (t, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit)) :=
      harr_eval U t (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) z
    have hsq : sqToTriLimit.app U (t, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) =
        (SSet.stdSimplex.δ (0 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriLimit_one_right) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 0 a₂ hσ0)) (z, t)
  -- Boundary 3: `arr ≫ functorQCatPostcomp Δ[1] (qcatArrowDom Q) = a₁`
  have harr_post_dom : arr ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q) = a₁ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom).app U (t, z) =
        σ_map.app U (z, sqToTriLimit.app U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, t)) :=
      harr_eval U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) t z
    have hsq : sqToTriLimit.app U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, t) =
        (SSet.stdSimplex.δ (2 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriLimit_zero_left) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 2 a₁ hσ2)) (z, t)
  -- Boundary 4: `arr ≫ functorQCatPostcomp Δ[1] (qcatArrowCod Q) = a₃`
  have harr_post_cod : arr ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) = a₃ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom).app U (t, z) =
        σ_map.app U (z, sqToTriLimit.app U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, t)) :=
      harr_eval U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) t z
    have hsq : sqToTriLimit.app U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, t) =
        (SSet.stdSimplex.δ (1 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriLimit_one_left) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 1 a₃ hσ1)) (z, t)
  -- Construct `ψ : qcatComma cK' ⟶ qcatComma c1`
  let ψ : Z ⟶ qcatComma c1 :=
    ObjectProperty.homMk (Limits.pullback.lift (qcatCommaFst cK').hom arr.hom
      (congrArg (fun k ↦ k.hom) harr_dom.symm))
  have hψ_fst : ψ ≫ qcatCommaFst c1 = qcatCommaFst cK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hψ_arr : ψ ≫ qcatCommaArrow c1 = arr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hψ_snd : ψ ≫ qcatCommaSnd c1 = qcatCommaSnd cK' ≫ g := by
    change ψ ≫ qcatCommaArrow c1 ≫ qcatArrowCod _ = a₂
    rw [← Category.assoc, hψ_arr, harr_cod]
  have hψ_cod : ψ ≫ qcatCommaArrow c1 ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) = a₃ := by
    rw [← Category.assoc, hψ_arr, harr_post_cod]
  refine ⟨g, ψ, hg_dom, hg_cod, hψ_fst, hψ_snd, hψ_cod, ?_⟩
  intro P _ fstP sndP hpbP
  -- Show `qcatCocomma limK'` is the pullback of `g` and `qcatCocommaSnd (qcatArrowDom Q)`.
  let cocommaMap : qcatCocomma limK' ⟶ qcatCocomma (qcatArrowDom Q) :=
    ObjectProperty.homMk (Limits.pullback.lift (qcatCocommaArrow limK').hom
      (qcatCocommaSnd limK' ≫ g).hom (by
        change (qcatCocommaArrow limK' ≫ qcatArrowCod Q).hom =
          ((qcatCocommaSnd limK' ≫ g) ≫ qcatArrowDom Q).hom
        rw [Category.assoc, hg_dom]
        exact Limits.pullback.condition))
  have hcocommaMap_arr : cocommaMap ≫ qcatCocommaArrow (qcatArrowDom Q) = qcatCocommaArrow limK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hcocommaMap_snd : cocommaMap ≫ qcatCocommaSnd (qcatArrowDom Q) = qcatCocommaSnd limK' ≫ g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hpbCocomma : IsPullback (qcatCocommaSnd limK').hom cocommaMap.hom
      g.hom (qcatCocommaSnd (qcatArrowDom Q)).hom := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (congrArg (fun k ↦ k.hom) hcocommaMap_snd.symm)
      (fun s ↦ Limits.pullback.lift (s.snd ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom) s.fst (by
        rw [Category.assoc]
        have hcond : (qcatCocommaArrow (qcatArrowDom Q)).hom ≫ (qcatArrowCod Q).hom =
            (qcatCocommaSnd (qcatArrowDom Q)).hom ≫ (qcatArrowDom Q).hom :=
          Limits.pullback.condition
        rw [hcond, ← Category.assoc]
        have hsnd : s.snd ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom = s.fst ≫ g.hom := s.condition.symm
        change (s.snd ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom) ≫ (qcatArrowDom Q).hom = _
        rw [hsnd, Category.assoc]
        exact congrArg (s.fst ≫ ·) (congrArg (fun k ↦ k.hom) hg_dom)))
      (fun s ↦ Limits.pullback.lift_snd _ _ _)
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change (Limits.pullback.lift _ _ _ ≫ cocommaMap.hom) ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom = _
          rw [Category.assoc]
          have h1 : cocommaMap.hom ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom = (qcatCocommaArrow limK').hom :=
            congrArg (fun k ↦ k.hom) hcocommaMap_arr
          rw [h1]
          exact Limits.pullback.lift_fst _ _ _
        · change (Limits.pullback.lift _ _ _ ≫ cocommaMap.hom) ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom = _
          rw [Category.assoc]
          have h2 : cocommaMap.hom ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom = (qcatCocommaSnd limK').hom ≫ g.hom :=
            congrArg (fun k ↦ k.hom) hcocommaMap_snd
          rw [h2, ← Category.assoc]
          change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ g.hom = _
          rw [Limits.pullback.lift_snd]
          exact s.condition)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have h1 : cocommaMap.hom ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom = (qcatCocommaArrow limK').hom :=
            congrArg (fun k ↦ k.hom) hcocommaMap_arr
          have := congrArg (· ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom) hm2
          rw [Category.assoc] at this
          change m ≫ cocommaMap.hom ≫ (qcatCocommaArrow (qcatArrowDom Q)).hom = _ at this
          rw [h1] at this
          exact this
        · rw [Limits.pullback.lift_snd]
          exact hm1))
  have : SSet.Quasicategory (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj :=
    (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).property
  have : SSet.Quasicategory (qcatComma c1).obj := (qcatComma c1).property
  have : SSet.Quasicategory (qcatCocomma (qcatArrowDom Q)).obj :=
    (qcatCocomma (qcatArrowDom Q)).property
  have : SSet.Quasicategory (qcatArrow Q).obj := (qcatArrow Q).property
  have hEvalEq := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpbP hpbCocomma
    (qcatIsofibration_qcatCommaSnd c1)
    (qcatIsofibration_qcatCocommaSnd (qcatArrowDom Q))
    (qcatCommaDelta1Eval0 Q).hom
    (congrArg (fun k ↦ k.hom) (qcatCommaDelta1Eval0_snd Q))
    (isBicategoricalEquivalence_qcatCommaDelta1Eval0 Q)
  let Ψ : Z ⟶ ⟨P, inferInstance⟩ :=
    ObjectProperty.homMk (hpbP.lift (qcatCommaSnd cK').hom ψ.hom (by
      change (qcatCommaSnd cK' ≫ g).hom = (ψ ≫ qcatCommaSnd c1).hom
      rw [hψ_snd]))
  have hEval_snd : (qcatCommaDelta1Eval0 Q).hom ≫ (qcatCocommaSnd (qcatArrowDom Q)).hom =
      (qcatCommaSnd c1).hom := congrArg (fun k ↦ k.hom) (qcatCommaDelta1Eval0_snd Q)
  let eval0P : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ qcatCocomma limK' :=
    ObjectProperty.homMk (hpbCocomma.lift fstP (sndP ≫ (qcatCommaDelta1Eval0 Q).hom) (by
      rw [Category.assoc, hEval_snd]
      exact hpbP.w))
  have hcomp : Ψ ≫ eval0P = ΦK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpbCocomma.hom_ext
    · change (Ψ.hom ≫ eval0P.hom) ≫ (qcatCocommaSnd limK').hom =
        ΦK'.hom ≫ (qcatCocommaSnd limK').hom
      change (hpbP.lift _ _ _ ≫ hpbCocomma.lift _ _ _) ≫ (qcatCocommaSnd limK').hom = _
      rw [Category.assoc, hpbCocomma.lift_fst, hpbP.lift_fst]
      exact (congrArg (fun k ↦ k.hom) hΦK'_snd).symm
    · change (Ψ.hom ≫ eval0P.hom) ≫ cocommaMap.hom = ΦK'.hom ≫ cocommaMap.hom
      change (hpbP.lift _ _ _ ≫ hpbCocomma.lift _ _ _) ≫ cocommaMap.hom = _
      rw [Category.assoc, hpbCocomma.lift_snd, ← Category.assoc, hpbP.lift_snd]
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        change ψ.hom ≫ (qcatCommaDelta1Eval0 Q ≫ qcatCocommaArrow (qcatArrowDom Q)).hom =
          ΦK'.hom ≫ (cocommaMap ≫ qcatCocommaArrow (qcatArrowDom Q)).hom
        rw [qcatCommaDelta1Eval0_arrow, hcocommaMap_arr]
        change (ψ ≫ qcatCommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom = a₁.hom
        rw [← Category.assoc, hψ_arr, harr_post_dom]
      · rw [Category.assoc, Category.assoc]
        change ψ.hom ≫ (qcatCommaDelta1Eval0 Q ≫ qcatCocommaSnd (qcatArrowDom Q)).hom =
          ΦK'.hom ≫ (cocommaMap ≫ qcatCocommaSnd (qcatArrowDom Q)).hom
        rw [qcatCommaDelta1Eval0_snd, hcocommaMap_snd]
        change (ψ ≫ qcatCommaSnd c1).hom = ((ΦK' ≫ qcatCocommaSnd limK') ≫ g).hom
        rw [hψ_snd, hΦK'_snd]
  have hfg : IsBicategoricalEquivalence (Ψ ≫ eval0P) := by
    rw [hcomp]; exact hΦK'_eq
  exact IsBicategoricalEquivalence.of_comp_right hEvalEq hfg

/-- The natural map `qcatComma c_{Δ[1]} ⟶ qcatCocomma (qcatArrowCod Q)` evaluating the arrow
component at vertex `1` (`qcatArrowCod Q`) is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCommaDelta1_eval1 (Q : SSet.QCat.{u}) :
    let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
    QCatIsofibration
      (Limits.pullback.lift
        (qcatCommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom
        (qcatCommaSnd c1).hom (by
          change ((qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
            qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          rfl) :
        (qcatComma c1).obj ⟶ (qcatCocomma (qcatArrowCod Q)).obj) := by
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  have : Mono d0 := by
    let e : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      (CartesianMonoidalCategory.isTerminalTensorUnit).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    have hm : Mono (e.hom ≫ d0) := mono_of_domain_unit_local (e.hom ≫ d0)
    rw [← Category.id_comp d0, ← e.inv_hom_id, Category.assoc]
    exact mono_comp e.inv (e.hom ≫ d0)
  let e0 := functorQCatDelta0Iso Q
  have hres_e0 : functorQCatRestriction d0 Q ≫ e0.hom = qcatArrowCod Q :=
    functorQCatRestriction_delta0_comp_delta0Iso Q
  have hc0_e0 : c0 ≫ e0.hom = 𝟙 Q := constantDiagram_delta0_comp_delta0Iso Q
  have hres_eq : functorQCatRestriction d0 Q = qcatArrowCod Q ≫ e0.inv := by
    rw [← hres_e0, Category.assoc, e0.hom_inv_id, Category.comp_id]
  have hc0_eq : c0 = e0.inv := by
    rw [← Category.comp_id c0, ← e0.hom_inv_id, ← Category.assoc, hc0_e0, Category.id_comp]
  -- Isofibration `qcatComma c1 ⟶ Fun(Δ[1], Q) ×_{Fun(Δ[0], Q)} qcatComma c0`
  have hbase := qcatIsofibration_qcatCommaConstantRes_snd d0 Q
  -- Isomorphism `Fun(Δ[1], Q) ×_{Fun(Δ[0], Q)} qcatComma c0 ≅ qcatCocomma (qcatArrowCod Q)`
  let pb0 := Limits.pullback (functorQCatRestriction d0 Q).hom (qcatCommaSnd c0).hom
  let p_fst : pb0 ⟶ (functorQCat (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)).obj :=
    Limits.pullback.fst _ _
  let p_snd : pb0 ⟶ (qcatComma c0).obj := Limits.pullback.snd _ _
  let iso_hom : pb0 ⟶ (qcatCocomma (qcatArrowCod Q)).obj :=
    Limits.pullback.lift
      (p_snd ≫ (qcatCommaArrow c0 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom)
      p_fst (by
        rw [Category.assoc]
        have h1 : (qcatCommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (qcatArrowCod Q).hom = (qcatCommaSnd c0).hom ≫ e0.hom.hom := by
          change ((qcatCommaArrow c0 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom) ≫
            qcatArrowCod Q).hom = (qcatCommaSnd c0 ≫ e0.hom).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc]
        have hcond : p_fst ≫ (functorQCatRestriction d0 Q).hom = p_snd ≫ (qcatCommaSnd c0).hom :=
          Limits.pullback.condition
        rw [← hcond, Category.assoc]
        exact congrArg (p_fst ≫ ·) (congrArg (fun k ↦ k.hom) hres_e0))
  let iso_inv : (qcatCocomma (qcatArrowCod Q)).obj ⟶ pb0 :=
    Limits.pullback.lift (qcatCocommaSnd (qcatArrowCod Q)).hom
      (Limits.pullback.lift (qcatCocommaFst (qcatArrowCod Q)).hom
        (qcatCocommaArrow (qcatArrowCod Q) ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom (by
          change (qcatCocommaFst (qcatArrowCod Q) ≫ c0).hom =
            ((qcatCocommaArrow (qcatArrowCod Q) ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv) ≫
              qcatArrowDom _).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc, hc0_eq]
          rfl)) (by
        change (qcatCocommaSnd (qcatArrowCod Q) ≫ functorQCatRestriction d0 Q).hom = _
        rw [hres_eq]
        change ((qcatCocommaSnd (qcatArrowCod Q)).hom ≫ (qcatArrowCod Q).hom) ≫ e0.inv.hom =
          (Limits.pullback.lift _ _ _ ≫ (qcatCommaArrow c0).hom) ≫ (qcatArrowCod _).hom
        change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod _).hom
        rw [Limits.pullback.lift_snd]
        have hcond : (qcatCocommaArrow (qcatArrowCod Q)).hom ≫ (qcatArrowCod Q).hom =
            (qcatCocommaSnd (qcatArrowCod Q)).hom ≫ (qcatArrowCod Q).hom :=
          Limits.pullback.condition
        rw [← hcond]
        change ((qcatCocommaArrow (qcatArrowCod Q) ≫ qcatArrowCod Q) ≫ e0.inv).hom =
          ((qcatCocommaArrow (qcatArrowCod Q) ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv) ≫
            qcatArrowCod _).hom
        rw [Category.assoc, Category.assoc, qcatArrowCod_naturality_local])
  have hiso_hom_inv : iso_hom ≫ iso_inv = 𝟙 pb0 := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact Limits.pullback.lift_snd _ _ _
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst]
        change (iso_hom ≫ (qcatCocommaArrow (qcatArrowCod Q)).hom) ≫ (qcatArrowDom Q).hom = _
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom Q).hom = _
        rw [Limits.pullback.lift_fst, Category.assoc]
        have h1 : (qcatCommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (qcatArrowDom Q).hom = (qcatCommaFst c0).hom := by
          change ((qcatCommaArrow c0 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom) ≫
            qcatArrowDom Q).hom = (qcatCommaFst c0).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          have hdom0 : qcatCommaArrow c0 ≫ qcatArrowDom _ = qcatCommaFst c0 ≫ c0 := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            exact (Limits.pullback.condition).symm
          rw [hdom0, Category.assoc, hc0_e0, Category.comp_id]
        rw [h1]; rfl
      · rw [Category.assoc, Limits.pullback.lift_snd]
        change (iso_hom ≫ (qcatCocommaArrow (qcatArrowCod Q)).hom) ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom = _
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom = _
        rw [Limits.pullback.lift_fst, Category.assoc]
        have h2 : (qcatCommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom =
            (qcatCommaArrow c0).hom := by
          change (qcatCommaArrow c0 ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv)).hom = _
          have hinv : MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv = 𝟙 _ := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change (ihom (Δ[1] : SSet.{u})).map e0.hom.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.inv.hom = _
            rw [← Functor.map_comp]
            have hhi : e0.hom.hom ≫ e0.inv.hom = 𝟙 _ := congrArg (fun k ↦ k.hom) e0.hom_inv_id
            rw [hhi]
            exact CategoryTheory.Functor.map_id _ _
          rw [hinv, Category.comp_id]
        rw [h2]; rfl
  have hiso_inv_hom : iso_inv ≫ iso_hom = 𝟙 _ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← Category.assoc,
        Limits.pullback.lift_snd]
      change (Limits.pullback.lift _ _ _ ≫ (qcatCommaArrow c0).hom) ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom = _
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom = _
      rw [Limits.pullback.lift_snd]
      change (qcatCocommaArrow (qcatArrowCod Q) ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom)).hom = _
      have hinv : MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom = 𝟙 _ := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (ihom (Δ[1] : SSet.{u})).map e0.inv.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.hom.hom = _
        rw [← Functor.map_comp]
        have hih : e0.inv.hom ≫ e0.hom.hom = 𝟙 _ := congrArg (fun k ↦ k.hom) e0.inv_hom_id
        rw [hih]
        exact CategoryTheory.Functor.map_id _ _
      rw [hinv, Category.comp_id]; rfl
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact Limits.pullback.lift_fst _ _ _
  have : IsIso iso_hom := ⟨iso_inv, hiso_hom_inv, hiso_inv_hom⟩
  have hcomp_eq : Limits.pullback.lift
      (qcatCommaArrow c1 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom
      (qcatCommaSnd c1).hom (by
        change ((qcatCommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
          qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
        rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
        rfl) =
      Limits.pullback.lift (qcatCommaSnd c1).hom (qcatCommaConstantRes d0 Q).hom
        (congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd d0 Q).symm) ≫ iso_hom := by
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        Limits.pullback.lift_snd]
      change (qcatCommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom =
        (qcatCommaConstantRes d0 Q ≫ qcatCommaArrow c0 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom
      have hpost : MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) =
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatRestriction d0 Q) ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (ihom (Δ[1] : SSet.{u})).map (qcatArrowCod Q).hom =
          (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction d0 Q).hom ≫
            (ihom (Δ[1] : SSet.{u})).map e0.hom.hom
        rw [← Functor.map_comp]
        have h : (functorQCatRestriction d0 Q).hom ≫ e0.hom.hom = (qcatArrowCod Q).hom :=
          congrArg (fun k ↦ k.hom) hres_e0
        rw [h]
      rw [← Category.assoc, qcatCommaConstantRes_arrow, Category.assoc, hpost]
    · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.lift_fst]
  dsimp only
  rw [hcomp_eq]
  exact qcatIsofibration_comp hbase (qcatIsofibration_of_isIso iso_hom)

set_option maxHeartbeats 1600000 in
/-- **Mono-pushout limit gluing**: for ANY quasicategory `Q : SSet.QCat.{u}`, existence of
`PullbackCornerShape`-limits implies `HasMonoPushoutLimitGluing Q`. -/
theorem hasMonoPushoutLimitGluing_of_pullbackCornerLimits (Q : SSet.QCat.{u})
    (hPullback : HasLimitsOfShape PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) :
    HasMonoPushoutLimitGluing Q := by
  intro A B C D t l r b hpo hl hA hB hC
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let cB := constantDiagram B Q (canonicalFunctorQuasicategory B Q)
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cD := constantDiagram D Q (canonicalFunctorQuasicategory D Q)
  let cP := constantDiagram PullbackCornerShape.{u} Q
    (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  have : Bicategory.IsLeftAdjoint cA := hA
  have : Bicategory.IsLeftAdjoint cB := hB
  have : Bicategory.IsLeftAdjoint cC := hC
  have : Bicategory.IsLeftAdjoint cP := hPullback
  let adjA := Bicategory.Adjunction.ofIsLeftAdjoint cA
  let adjB := Bicategory.Adjunction.ofIsLeftAdjoint cB
  let adjC := Bicategory.Adjunction.ofIsLeftAdjoint cC
  let adjP := Bicategory.Adjunction.ofIsLeftAdjoint cP
  let limA := Bicategory.rightAdjoint cA
  let limB := Bicategory.rightAdjoint cB
  let limC := Bicategory.rightAdjoint cC
  let limP := Bicategory.rightAdjoint cP
  obtain ⟨ΦA, hΦA_eq, hΦA_fst, hΦA_snd, hdomA, hcodA, hLdomA, hcellA⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adjA
  obtain ⟨ΦB, hΦB_eq, _hΦB_fst, hΦB_snd, hdomB, hcodB, hLdomB, hcellB⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adjB
  obtain ⟨ΦC, hΦC_eq, _hΦC_fst, hΦC_snd, hdomC, hcodC, hLdomC, hcellC⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adjC
  obtain ⟨ΦP, hΦP_eq, hΦP_fst, hΦP_snd, _hdomP, _hcodP, _hLdomP, _hcellP⟩ :=
    qcatAdjunction_to_commaCocommaEquiv_with_cell adjP
  obtain ⟨gt, ψt, hgt_dom, hgt_cod, hψt_fst, hψt_snd, hψt_cod, hΨt_eq⟩ :=
    qcatComma_to_delta1Pullback_equiv t Q adjA adjB ΦA ΦB hΦB_eq hΦB_snd
      hdomA hcodA hLdomA hcellA hdomB hcodB hLdomB hcellB
  obtain ⟨gl, ψl, hgl_dom, hgl_cod, hψl_fst, hψl_snd, hψl_cod, hΨl_eq⟩ :=
    qcatComma_to_delta1Pullback_equiv l Q adjA adjC ΦA ΦC hΦC_eq hΦC_snd
      hdomA hcodA hLdomA hcellA hdomC hcodC hLdomC hcellC
  -- Glue `res_r ≫ gt` and `res_b ≫ gl` into `Γ : Fun(D, Q) ⟶ Fun(PullbackCornerShape, Q)`.
  let res_t := functorQCatRestriction t Q
  let res_l := functorQCatRestriction l Q
  let res_r := functorQCatRestriction r Q
  let res_b := functorQCatRestriction b Q
  let res_left := functorQCatRestriction pullbackCornerLeftInclusion.{u} Q
  let res_right := functorQCatRestriction pullbackCornerRightInclusion.{u} Q
  let res_d0 := functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q
  have hpbD_fun : IsPullback res_r.hom res_b.hom res_t.hom res_l.hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback hpo.op).flip
  have hpbP_fun : IsPullback res_left.hom res_right.hom res_d0.hom res_d0.hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
      pullbackCornerShape_isPushout.{u}.op).flip
  have hpbD_comma := qcatCommaConstantRes_isPullback hpo Q
  have hpbP_comma := qcatCommaConstantRes_isPullback pullbackCornerShape_isPushout.{u} Q
  have hcompat_Γ : (res_r ≫ gt).hom ≫ res_d0.hom = (res_b ≫ gl).hom ≫ res_d0.hom := by
    change ((res_r ≫ gt) ≫ res_d0).hom = ((res_b ≫ gl) ≫ res_d0).hom
    congr 1
    have he0 := functorQCatRestriction_delta0_comp_delta0Iso Q
    rw [← cancel_mono (functorQCatDelta0Iso Q).hom]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, he0, hgt_cod, hgl_cod,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact ObjectProperty.hom_ext SSet.Quasicategory hpbD_fun.w
  let Γ : functorQCat D Q (canonicalFunctorQuasicategory D Q) ⟶
      functorQCat PullbackCornerShape.{u} Q
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) :=
    ObjectProperty.homMk (hpbP_fun.lift (res_r ≫ gt).hom (res_b ≫ gl).hom hcompat_Γ)
  have hΓ_left : Γ ≫ res_left = res_r ≫ gt := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpbP_fun.lift_fst _ _ _
  have hΓ_right : Γ ≫ res_right = res_b ≫ gl := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpbP_fun.lift_snd _ _ _
  -- Define the three pullbacks `Pt`, `Pl`, `PD` and the cospan maps `ptToA`, `plToA`.
  have : SSet.Quasicategory (functorQCat B Q (canonicalFunctorQuasicategory B Q)).obj :=
    (functorQCat B Q (canonicalFunctorQuasicategory B Q)).property
  have : SSet.Quasicategory (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj :=
    (functorQCat C Q (canonicalFunctorQuasicategory C Q)).property
  have : SSet.Quasicategory (functorQCat D Q (canonicalFunctorQuasicategory D Q)).obj :=
    (functorQCat D Q (canonicalFunctorQuasicategory D Q)).property
  have : SSet.Quasicategory (qcatComma c1).obj := (qcatComma c1).property
  have : SSet.Quasicategory (qcatComma cP).obj := (qcatComma cP).property
  have : SSet.Quasicategory (qcatComma cA).obj := (qcatComma cA).property
  have : SSet.Quasicategory (qcatComma cB).obj := (qcatComma cB).property
  have : SSet.Quasicategory (qcatComma cC).obj := (qcatComma cC).property
  have : SSet.Quasicategory (qcatComma cD).obj := (qcatComma cD).property
  have : SSet.Quasicategory (qcatCocomma limA).obj := (qcatCocomma limA).property
  have : SSet.Quasicategory (qcatCocomma limP).obj := (qcatCocomma limP).property
  let Pt := Limits.pullback gt.hom (qcatCommaSnd c1).hom
  let Pl := Limits.pullback gl.hom (qcatCommaSnd c1).hom
  let PD := Limits.pullback Γ.hom (qcatCommaSnd cP).hom
  have hpbPt : IsPullback (Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom)
      (Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom) gt.hom (qcatCommaSnd c1).hom :=
    IsPullback.of_hasPullback gt.hom (qcatCommaSnd c1).hom
  have hpbPl : IsPullback (Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom)
      (Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom) gl.hom (qcatCommaSnd c1).hom :=
    IsPullback.of_hasPullback gl.hom (qcatCommaSnd c1).hom
  have hpbPD_def : IsPullback (Limits.pullback.fst Γ.hom (qcatCommaSnd cP).hom)
      (Limits.pullback.snd Γ.hom (qcatCommaSnd cP).hom) Γ.hom (qcatCommaSnd cP).hom :=
    IsPullback.of_hasPullback Γ.hom (qcatCommaSnd cP).hom
  have : SSet.InnerFibration (Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom) :=
    (qcatIsofibration_of_isPullback hpbPt (qcatIsofibration_qcatCommaSnd c1)).innerFibration
  have : SSet.InnerFibration (Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom) :=
    (qcatIsofibration_of_isPullback hpbPl (qcatIsofibration_qcatCommaSnd c1)).innerFibration
  have : SSet.InnerFibration (Limits.pullback.fst Γ.hom (qcatCommaSnd cP).hom) :=
    (qcatIsofibration_of_isPullback hpbPD_def (qcatIsofibration_qcatCommaSnd cP)).innerFibration
  have : SSet.Quasicategory Pt :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom)
  have : SSet.Quasicategory Pl :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom)
  have : SSet.Quasicategory PD :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst Γ.hom (qcatCommaSnd cP).hom)
  let ptToA : Pt ⟶ (qcatCocomma limA).obj :=
    Limits.pullback.lift
      (Limits.pullback.snd _ _ ≫ (qcatCommaArrow c1 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom)
      (Limits.pullback.fst _ _ ≫ res_t.hom) (by
        rw [Category.assoc, Category.assoc]
        have h1 : (qcatCommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom ≫
            (qcatArrowCod Q).hom = (qcatCommaSnd c1).hom ≫ (qcatArrowCod Q).hom := by
          change ((qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
            qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgt_cod))
  let plToA : Pl ⟶ (qcatCocomma limA).obj :=
    Limits.pullback.lift
      (Limits.pullback.snd _ _ ≫ (qcatCommaArrow c1 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom)
      (Limits.pullback.fst _ _ ≫ res_l.hom) (by
        rw [Category.assoc, Category.assoc]
        have h1 : (qcatCommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom ≫
            (qcatArrowCod Q).hom = (qcatCommaSnd c1).hom ≫ (qcatArrowCod Q).hom := by
          change ((qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
            qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgl_cod))
  -- Prove `QCatIsofibration plToA` by factoring through `qcatCocomma (res_l ≫ limA)`.
  have hplToA_iso : QCatIsofibration plToA := by
    let plToMid : Pl ⟶ (qcatCocomma (res_l ≫ limA)).obj :=
      Limits.pullback.lift
        (Limits.pullback.snd _ _ ≫ (qcatCommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom)
        (Limits.pullback.fst _ _) (by
          rw [Category.assoc]
          have h1 : (qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom ≫
              (qcatArrowCod Q).hom = (qcatCommaSnd c1).hom ≫ (qcatArrowCod Q).hom := by
            change ((qcatCommaArrow c1 ≫
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
              qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
            rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
            rfl
          rw [h1, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
          exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgl_cod))
    let midToA : (qcatCocomma (res_l ≫ limA)).obj ⟶ (qcatCocomma limA).obj :=
      Limits.pullback.lift (qcatCocommaArrow (res_l ≫ limA)).hom
        ((qcatCocommaSnd (res_l ≫ limA)).hom ≫ res_l.hom) (by
          rw [Category.assoc]
          exact Limits.pullback.condition)
    have hfac : plToA = plToMid ≫ midToA := by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
        exact (Limits.pullback.lift_fst _ _ _).symm
      · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd, ← Category.assoc]
        change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ res_l.hom
        rw [Limits.pullback.lift_snd]
    -- `midToA` is a pullback of `res_l` (an isofibration since `Mono l`) along `qcatCocommaSnd limA`.
    have hpbMid : IsPullback (qcatCocommaSnd (res_l ≫ limA)).hom midToA
        res_l.hom (qcatCocommaSnd limA).hom := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (Limits.pullback.lift_snd _ _ _).symm
        (fun s ↦ Limits.pullback.lift (s.snd ≫ (qcatCocommaArrow limA).hom) s.fst (by
          rw [Category.assoc]
          have hcond : (qcatCocommaArrow limA).hom ≫ (qcatArrowCod Q).hom =
              (qcatCocommaSnd limA).hom ≫ limA.hom := Limits.pullback.condition
          rw [hcond, ← Category.assoc]
          have hsnd : s.snd ≫ (qcatCocommaSnd limA).hom = s.fst ≫ res_l.hom := s.condition.symm
          rw [hsnd, Category.assoc]
          rfl))
        (fun s ↦ Limits.pullback.lift_snd _ _ _)
        (fun s ↦ by
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, Limits.pullback.lift_fst]
            dsimp only [qcatCocommaArrow]
            exact Limits.pullback.lift_fst _ _ _
          · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc]
            rw [Limits.pullback.lift_snd]
            exact s.condition)
        (fun s m hm1 hm2 ↦ by
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst]
            have := congrArg (· ≫ (qcatCocommaArrow limA).hom) hm2
            rw [Category.assoc] at this
            change m ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _ at this
            rw [Limits.pullback.lift_fst] at this
            exact this
          · rw [Limits.pullback.lift_snd]
            exact hm1))
    have hmidToA_iso : QCatIsofibration midToA :=
      qcatIsofibration_of_isPullback hpbMid.flip (qcatIsofibration_functorQCatRestriction l Q)
    -- `plToMid` is a pullback of `eval1 : qcatComma c1 ⟶ qcatCocomma (qcatArrowCod Q)` along `gl`.
    let eval1 : (qcatComma c1).obj ⟶ (qcatCocomma (qcatArrowCod Q)).obj :=
      Limits.pullback.lift
        (qcatCommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom
        (qcatCommaSnd c1).hom (by
          change ((qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
            qcatArrowCod Q).hom = (qcatCommaSnd c1 ≫ qcatArrowCod Q).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          rfl)
    let midToCod : (qcatCocomma (res_l ≫ limA)).obj ⟶ (qcatCocomma (qcatArrowCod Q)).obj :=
      Limits.pullback.lift (qcatCocommaArrow (res_l ≫ limA)).hom
        ((qcatCocommaSnd (res_l ≫ limA)).hom ≫ gl.hom) (by
          rw [Category.assoc]
          have hgl_cod_hom : gl.hom ≫ (qcatArrowCod Q).hom = (res_l ≫ limA).hom :=
            congrArg (fun k ↦ k.hom) hgl_cod
          rw [hgl_cod_hom]
          exact Limits.pullback.condition)
    have hpbPlMid : IsPullback plToMid (Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom)
        midToCod eval1 := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (by
          apply Limits.pullback.hom_ext
          · have h1 : midToCod ≫ Limits.pullback.fst _ _ = (qcatCocommaArrow (res_l ≫ limA)).hom :=
              Limits.pullback.lift_fst _ _ _
            have h2 : eval1 ≫ Limits.pullback.fst _ _ =
                (qcatCommaArrow c1 ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom :=
              Limits.pullback.lift_fst _ _ _
            rw [Category.assoc _ midToCod, h1, Category.assoc _ eval1, h2]
            exact Limits.pullback.lift_fst _ _ _
          · have h1 : midToCod ≫ Limits.pullback.snd _ _ = (qcatCocommaSnd (res_l ≫ limA)).hom ≫ gl.hom :=
              Limits.pullback.lift_snd _ _ _
            have h2 : eval1 ≫ Limits.pullback.snd _ _ = (qcatCommaSnd c1).hom :=
              Limits.pullback.lift_snd _ _ _
            rw [Category.assoc _ midToCod, h1, Category.assoc _ eval1, h2, ← Category.assoc]
            change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ gl.hom = _
            rw [Limits.pullback.lift_snd]
            exact Limits.pullback.condition)
        (fun s ↦ Limits.pullback.lift (s.fst ≫ (qcatCocommaSnd (res_l ≫ limA)).hom) s.snd (by
          have h := congrArg (· ≫ (qcatCocommaSnd (qcatArrowCod Q)).hom) s.condition
          have h1 : midToCod ≫ (qcatCocommaSnd (qcatArrowCod Q)).hom =
              (qcatCocommaSnd (res_l ≫ limA)).hom ≫ gl.hom := Limits.pullback.lift_snd _ _ _
          have h2 : eval1 ≫ (qcatCocommaSnd (qcatArrowCod Q)).hom =
              (qcatCommaSnd c1).hom := Limits.pullback.lift_snd _ _ _
          rw [Category.assoc, h1, Category.assoc, h2, ← Category.assoc] at h
          exact h))
        (fun s ↦ by
          apply Limits.pullback.hom_ext
          · have hpl_fst : plToMid ≫ Limits.pullback.fst (qcatArrowCod Q).hom (res_l ≫ limA).hom =
                Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom ≫
                  (qcatCommaArrow c1 ≫ MetrizableBoundedComplexes.functorQCatPostcomp
                    (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom := Limits.pullback.lift_fst _ _ _
            change (Limits.pullback.lift _ _ _ ≫ plToMid) ≫
                Limits.pullback.fst (qcatArrowCod Q).hom (res_l ≫ limA).hom = _
            rw [Category.assoc, hpl_fst, ← Category.assoc, Limits.pullback.lift_snd]
            have h := congrArg (· ≫ (qcatCocommaArrow (qcatArrowCod Q)).hom) s.condition
            have h1 : midToCod ≫ (qcatCocommaArrow (qcatArrowCod Q)).hom =
                (qcatCocommaArrow (res_l ≫ limA)).hom := Limits.pullback.lift_fst _ _ _
            have h2 : eval1 ≫ (qcatCocommaArrow (qcatArrowCod Q)).hom =
                (qcatCommaArrow c1).hom ≫ (MetrizableBoundedComplexes.functorQCatPostcomp
                  (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom := Limits.pullback.lift_fst _ _ _
            rw [Category.assoc, h1, Category.assoc, h2] at h
            exact h.symm
          · have hpl_snd : plToMid ≫ Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom =
                Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom := Limits.pullback.lift_snd _ _ _
            change (Limits.pullback.lift _ _ _ ≫ plToMid) ≫
                Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom = _
            rw [Category.assoc, hpl_snd, Limits.pullback.lift_fst]
            rfl)
        (fun s ↦ Limits.pullback.lift_snd _ _ _)
        (fun s m hm1 hm2 ↦ by
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst]
            have hpl_snd : plToMid ≫ Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom =
                Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom := Limits.pullback.lift_snd _ _ _
            have h : (m ≫ plToMid) ≫ Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom =
                s.fst ≫ Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom :=
              congrArg (· ≫ Limits.pullback.snd (qcatArrowCod Q).hom (res_l ≫ limA).hom) hm1
            rw [Category.assoc, hpl_snd] at h
            exact h
          · rw [Limits.pullback.lift_snd]
            exact hm2))
    have hplToMid_iso : QCatIsofibration plToMid :=
      qcatIsofibration_of_isPullback hpbPlMid (qcatIsofibration_qcatCommaDelta1_eval1 Q)
    rw [hfac]
    exact qcatIsofibration_comp hplToMid_iso hmidToA_iso
  -- Show `PD` is the pullback of `ptToA` and `plToA`.
  let pdToPt : PD ⟶ Pt :=
    Limits.pullback.lift (Limits.pullback.fst _ _ ≫ res_r.hom)
      (Limits.pullback.snd _ _ ≫ (qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q).hom) (by
        have h1 : res_r.hom ≫ gt.hom = Γ.hom ≫ res_left.hom :=
          (congrArg (fun k ↦ k.hom) hΓ_left).symm
        rw [Category.assoc, Category.assoc, h1, ← Category.assoc, Limits.pullback.condition,
          Category.assoc]
        exact congrArg (Limits.pullback.snd _ _ ≫ ·)
          (congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd pullbackCornerLeftInclusion.{u} Q).symm))
  let pdToPl : PD ⟶ Pl :=
    Limits.pullback.lift (Limits.pullback.fst _ _ ≫ res_b.hom)
      (Limits.pullback.snd _ _ ≫ (qcatCommaConstantRes pullbackCornerRightInclusion.{u} Q).hom) (by
        have h1 : res_b.hom ≫ gl.hom = Γ.hom ≫ res_right.hom :=
          (congrArg (fun k ↦ k.hom) hΓ_right).symm
        rw [Category.assoc, Category.assoc, h1, ← Category.assoc, Limits.pullback.condition,
          Category.assoc]
        exact congrArg (Limits.pullback.snd _ _ ≫ ·)
          (congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd pullbackCornerRightInclusion.{u} Q).symm))
  have hpdToPt_fst : pdToPt ≫ Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom =
      Limits.pullback.fst Γ.hom (qcatCommaSnd cP).hom ≫ res_r.hom := Limits.pullback.lift_fst _ _ _
  have hpdToPt_snd : pdToPt ≫ Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom =
      Limits.pullback.snd Γ.hom (qcatCommaSnd cP).hom ≫
        (qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q).hom := Limits.pullback.lift_snd _ _ _
  have hpdToPl_fst : pdToPl ≫ Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom =
      Limits.pullback.fst Γ.hom (qcatCommaSnd cP).hom ≫ res_b.hom := Limits.pullback.lift_fst _ _ _
  have hpdToPl_snd : pdToPl ≫ Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom =
      Limits.pullback.snd Γ.hom (qcatCommaSnd cP).hom ≫
        (qcatCommaConstantRes pullbackCornerRightInclusion.{u} Q).hom := Limits.pullback.lift_snd _ _ _
  have hpbPD : IsPullback pdToPt pdToPl ptToA plToA := by
    have hcomm_pd : pdToPt ≫ ptToA = pdToPl ≫ plToA := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
          ← Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd,
          Category.assoc, Category.assoc]
        congr 1
        have hleft_eq : (qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q ≫
              qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) =
            (qcatCommaConstantRes pullbackCornerRightInclusion.{u} Q ≫
              qcatCommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) := by
          have hpbP_w : qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q ≫
                qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q =
              qcatCommaConstantRes pullbackCornerRightInclusion.{u} Q ≫
                qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q :=
            ObjectProperty.hom_ext SSet.Quasicategory hpbP_comma.w
          have h1 := congrArg (· ≫ qcatCommaArrow (constantDiagram (Δ[0] : SSet.{u}) Q
              (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)) ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatDelta0Iso Q).hom)
            hpbP_w
          have hrew : ∀ (k : (Δ[1] : SSet.{u}) ⟶ PullbackCornerShape.{u}),
              qcatCommaConstantRes k Q ≫
                qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q ≫
                qcatCommaArrow (constantDiagram (Δ[0] : SSet.{u}) Q
                  (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)) ≫
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatDelta0Iso Q).hom =
              qcatCommaConstantRes k Q ≫ qcatCommaArrow c1 ≫
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) := by
            intro k
            rw [← Category.assoc (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q),
              qcatCommaConstantRes_arrow, Category.assoc (qcatCommaArrow c1)]
            have hpost : MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q) ≫
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatDelta0Iso Q).hom =
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) := by
              apply ObjectProperty.hom_ext SSet.Quasicategory
              change (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                  (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).hom.hom =
                (ihom (Δ[1] : SSet.{u})).map (qcatArrowCod Q).hom
              rw [← Functor.map_comp]
              exact congrArg ((ihom (Δ[1] : SSet.{u})).map)
                (congrArg (fun k ↦ k.hom) (functorQCatRestriction_delta0_comp_delta0Iso Q))
            rw [hpost]
          simp only [Category.assoc] at h1
          rw [hrew, hrew] at h1
          exact h1
        exact congrArg (fun k ↦ k.hom) hleft_eq
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
          ← Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, Limits.pullback.lift_fst,
          Category.assoc, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) hpbD_fun.w
    have hliftD_cond : ∀ (s : PullbackCone ptToA plToA),
        (s.fst ≫ Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom) ≫ res_t.hom =
          (s.snd ≫ Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom) ≫ res_l.hom := by
      intro s
      have h := congrArg (· ≫ (qcatCocommaSnd limA).hom) s.condition
      rw [Category.assoc, Category.assoc] at h
      change s.fst ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) =
        s.snd ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) at h
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        ← Category.assoc, ← Category.assoc] at h
      exact h
    have hliftP_cond : ∀ (s : PullbackCone ptToA plToA),
        (s.fst ≫ Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom) ≫
            (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom =
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom) ≫
            (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom := by
          intro s; apply Limits.pullback.hom_ext
          · rw [Category.assoc, Category.assoc]
            have h1 : (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                (qcatCommaFst (constantDiagram (Δ[0] : SSet.{u}) Q
                  (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q))).hom =
                (qcatCommaFst c1).hom :=
              congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst (SSet.stdSimplex.δ (0 : Fin 2)) Q)
            change s.fst ≫ Limits.pullback.snd _ _ ≫
                ((qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                  (qcatCommaFst (constantDiagram (Δ[0] : SSet.{u}) Q
                    (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q))).hom) =
              s.snd ≫ Limits.pullback.snd _ _ ≫
                ((qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                  (qcatCommaFst (constantDiagram (Δ[0] : SSet.{u}) Q
                    (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q))).hom)
            rw [h1]
            have h := congrArg (· ≫ (qcatCocommaFst limA).hom) s.condition
            change (s.fst ≫ ptToA) ≫ (qcatCocommaArrow limA).hom ≫ (qcatArrowDom Q).hom =
              (s.snd ≫ plToA) ≫ (qcatCocommaArrow limA).hom ≫ (qcatArrowDom Q).hom at h
            rw [← Category.assoc (s.fst ≫ ptToA), Category.assoc s.fst ptToA,
              ← Category.assoc (s.snd ≫ plToA), Category.assoc s.snd plToA] at h
            have hp1 : ptToA ≫ (qcatCocommaArrow limA).hom =
                Limits.pullback.snd _ _ ≫ (qcatCommaArrow c1 ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom :=
              Limits.pullback.lift_fst _ _ _
            have hp2 : plToA ≫ (qcatCocommaArrow limA).hom =
                Limits.pullback.snd _ _ ≫ (qcatCommaArrow c1 ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom :=
              Limits.pullback.lift_fst _ _ _
            rw [hp1, hp2, Category.assoc, Category.assoc, Category.assoc, Category.assoc] at h
            have hdom_eval : (qcatCommaArrow c1 ≫
                MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom ≫
                (qcatArrowDom Q).hom = (qcatCommaFst c1).hom := by
              change ((qcatCommaArrow c1 ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
                qcatArrowDom Q).hom = (qcatCommaFst c1).hom
              rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
              have hdom1 : qcatCommaArrow c1 ≫ qcatArrowDom _ = qcatCommaFst c1 ≫ c1 := by
                apply ObjectProperty.hom_ext SSet.Quasicategory
                exact (Limits.pullback.condition).symm
              rw [hdom1, Category.assoc]
              have hc1_cod : c1 ≫ qcatArrowCod Q = 𝟙 Q := by
                rw [← functorQCatRestriction_delta0_comp_delta0Iso Q, ← Category.assoc,
                  constantDiagram_comp_restriction, constantDiagram_delta0_comp_delta0Iso]
              rw [hc1_cod, Category.comp_id]
            rw [hdom_eval] at h
            exact h
          · rw [Category.assoc, Category.assoc]
            have h := congrArg (· ≫ (qcatCocommaArrow limA).hom) s.condition
            rw [Category.assoc, Category.assoc] at h
            change s.fst ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) =
              s.snd ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) at h
            rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst] at h
            have he0 := functorQCatRestriction_delta0_comp_delta0Iso Q
            have hpost_iso : IsIso (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatDelta0Iso Q).hom).hom := by
              refine ⟨(MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                  (functorQCatDelta0Iso Q).inv).hom, ?_, ?_⟩
              · change (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).hom.hom ≫
                    (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).inv.hom = 𝟙 _
                rw [← Functor.map_comp]
                have hhi : (functorQCatDelta0Iso Q).hom.hom ≫ (functorQCatDelta0Iso Q).inv.hom = 𝟙 _ :=
                  congrArg (fun k ↦ k.hom) (functorQCatDelta0Iso Q).hom_inv_id
                rw [hhi]
                exact CategoryTheory.Functor.map_id _ _
              · change (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).inv.hom ≫
                    (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).hom.hom = 𝟙 _
                rw [← Functor.map_comp]
                have hih : (functorQCatDelta0Iso Q).inv.hom ≫ (functorQCatDelta0Iso Q).hom.hom = 𝟙 _ :=
                  congrArg (fun k ↦ k.hom) (functorQCatDelta0Iso Q).inv_hom_id
                rw [hih]
                exact CategoryTheory.Functor.map_id _ _
            rw [← cancel_mono (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatDelta0Iso Q).hom).hom]
            have hrew : (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                (qcatCommaArrow (constantDiagram (Δ[0] : SSet.{u}) Q
                  (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q))).hom ≫
                (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                  (functorQCatDelta0Iso Q).hom).hom =
                (qcatCommaArrow c1 ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom := by
              change (qcatCommaConstantRes (SSet.stdSimplex.δ (0 : Fin 2)) Q ≫
                  qcatCommaArrow _ ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                    (functorQCatDelta0Iso Q).hom).hom = _
              have hpost : MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                    (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q) ≫
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                    (functorQCatDelta0Iso Q).hom =
                  MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) := by
                apply ObjectProperty.hom_ext SSet.Quasicategory
                change (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                    (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).hom.hom =
                  (ihom (Δ[1] : SSet.{u})).map (qcatArrowCod Q).hom
                rw [← Functor.map_comp]
                have h2 : (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q).hom ≫
                    (functorQCatDelta0Iso Q).hom.hom = (qcatArrowCod Q).hom :=
                  congrArg (fun k ↦ k.hom) he0
                rw [h2]
              rw [← Category.assoc, qcatCommaConstantRes_arrow, Category.assoc, hpost]
            change ((s.fst ≫ Limits.pullback.snd _ _) ≫ (qcatCommaConstantRes _ Q).hom ≫
                (qcatCommaArrow _).hom) ≫ _ =
              ((s.snd ≫ Limits.pullback.snd _ _) ≫ (qcatCommaConstantRes _ Q).hom ≫
                (qcatCommaArrow _).hom) ≫ _
            rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
              Category.assoc, Category.assoc, hrew]
            exact h
    have hliftPD_cond : ∀ (s : PullbackCone ptToA plToA),
        hpbD_fun.lift (s.fst ≫ Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom)
            (s.snd ≫ Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom) (hliftD_cond s) ≫ Γ.hom =
          hpbP_comma.lift (s.fst ≫ Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom)
            (s.snd ≫ Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom) (hliftP_cond s) ≫
            (qcatCommaSnd cP).hom := by
          intro s; apply hpbP_fun.hom_ext
          · have h1 : Γ.hom ≫ res_left.hom = res_r.hom ≫ gt.hom :=
              congrArg (fun k ↦ k.hom) hΓ_left
            have h2 : (qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q).hom ≫ (qcatCommaSnd c1).hom =
                (qcatCommaSnd cP).hom ≫ res_left.hom :=
              congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd pullbackCornerLeftInclusion.{u} Q)
            conv_lhs =>
              rw [Category.assoc, h1, ← Category.assoc, hpbD_fun.lift_fst, Category.assoc,
                Limits.pullback.condition]
            conv_rhs =>
              rw [Category.assoc, ← h2, ← Category.assoc, hpbP_comma.lift_fst, Category.assoc]
          · have h1 : Γ.hom ≫ res_right.hom = res_b.hom ≫ gl.hom :=
              congrArg (fun k ↦ k.hom) hΓ_right
            have h2 : (qcatCommaConstantRes pullbackCornerRightInclusion.{u} Q).hom ≫ (qcatCommaSnd c1).hom =
                (qcatCommaSnd cP).hom ≫ res_right.hom :=
              congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd pullbackCornerRightInclusion.{u} Q)
            conv_lhs =>
              rw [Category.assoc, h1, ← Category.assoc, hpbD_fun.lift_snd, Category.assoc,
                Limits.pullback.condition]
            conv_rhs =>
              rw [Category.assoc, ← h2, ← Category.assoc, hpbP_comma.lift_snd, Category.assoc]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm_pd
      (fun s ↦ Limits.pullback.lift
        (hpbD_fun.lift (s.fst ≫ Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom)
          (s.snd ≫ Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom) (hliftD_cond s))
        (hpbP_comma.lift (s.fst ≫ Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom)
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom) (hliftP_cond s))
        (hliftPD_cond s))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, hpdToPt_fst, ← Category.assoc, Limits.pullback.lift_fst,
            hpbD_fun.lift_fst]
        · rw [Category.assoc, hpdToPt_snd, ← Category.assoc, Limits.pullback.lift_snd,
            hpbP_comma.lift_fst])
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, hpdToPl_fst, ← Category.assoc, Limits.pullback.lift_fst,
            hpbD_fun.lift_snd]
        · rw [Category.assoc, hpdToPl_snd, ← Category.assoc, Limits.pullback.lift_snd,
            hpbP_comma.lift_snd])
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          apply hpbD_fun.hom_ext
          · rw [hpbD_fun.lift_fst]
            have h := congrArg (· ≫ Limits.pullback.fst gt.hom (qcatCommaSnd c1).hom) hm1
            rw [Category.assoc, hpdToPt_fst, ← Category.assoc] at h
            exact h
          · rw [hpbD_fun.lift_snd]
            have h := congrArg (· ≫ Limits.pullback.fst gl.hom (qcatCommaSnd c1).hom) hm2
            rw [Category.assoc, hpdToPl_fst, ← Category.assoc] at h
            exact h
        · rw [Limits.pullback.lift_snd]
          apply hpbP_comma.hom_ext
          · rw [hpbP_comma.lift_fst]
            have h := congrArg (· ≫ Limits.pullback.snd gt.hom (qcatCommaSnd c1).hom) hm1
            rw [Category.assoc, hpdToPt_snd, ← Category.assoc] at h
            exact h
          · rw [hpbP_comma.lift_snd]
            have h := congrArg (· ≫ Limits.pullback.snd gl.hom (qcatCommaSnd c1).hom) hm2
            rw [Category.assoc, hpdToPl_snd, ← Category.assoc] at h
            exact h))
  -- Apply `isBicategoricalEquivalence_pullback_of_isofibrations` to `(Ψ_t, Φ_A, Ψ_l)`.
  let Ψt_hom : (qcatComma cB).obj ⟶ Pt :=
    hpbPt.lift (qcatCommaSnd cB).hom ψt.hom (by
      change (qcatCommaSnd cB ≫ gt).hom = (ψt ≫ qcatCommaSnd c1).hom; rw [hψt_snd])
  let Ψl_hom : (qcatComma cC).obj ⟶ Pl :=
    hpbPl.lift (qcatCommaSnd cC).hom ψl.hom (by
      change (qcatCommaSnd cC ≫ gl).hom = (ψl ≫ qcatCommaSnd c1).hom; rw [hψl_snd])
  have hΨt_comm : Ψt_hom ≫ ptToA = (qcatCommaConstantRes t Q).hom ≫ ΦA.hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, hpbPt.lift_snd]
      exact congrArg (fun k ↦ k.hom) hψt_cod
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hpbPt.lift_fst]
      change (qcatCommaSnd cB ≫ res_t).hom = (qcatCommaConstantRes t Q ≫ ΦA ≫ qcatCocommaSnd limA).hom
      rw [hΦA_snd, qcatCommaConstantRes_snd]
  have hΨl_comm : Ψl_hom ≫ plToA = (qcatCommaConstantRes l Q).hom ≫ ΦA.hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, hpbPl.lift_snd]
      exact congrArg (fun k ↦ k.hom) hψl_cod
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hpbPl.lift_fst]
      change (qcatCommaSnd cC ≫ res_l).hom = (qcatCommaConstantRes l Q ≫ ΦA ≫ qcatCocommaSnd limA).hom
      rw [hΦA_snd, qcatCommaConstantRes_snd]
  have hΨD_eq := isBicategoricalEquivalence_pullback_of_isofibrations
    hpbD_comma hpbPD
    (qcatIsofibration_qcatCommaConstantRes l Q) hplToA_iso
    Ψt_hom Ψl_hom ΦA.hom hΨt_comm hΨl_comm
    (hΨt_eq Pt (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) hpbPt)
    (hΨl_eq Pl (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) hpbPl)
    hΦA_eq
  -- Compose with `id × ΦP : PD ⟶ qcatCocomma (Γ ≫ limP)`!
  let cocommaPMap : qcatCocomma (Γ ≫ limP) ⟶ qcatCocomma limP :=
    ObjectProperty.homMk (Limits.pullback.lift (qcatCocommaArrow (Γ ≫ limP)).hom
      ((qcatCocommaSnd (Γ ≫ limP)).hom ≫ Γ.hom) (by
        rw [Category.assoc]; exact Limits.pullback.condition))
  have hpbCocommaD : IsPullback (qcatCocommaSnd (Γ ≫ limP)).hom cocommaPMap.hom
      Γ.hom (qcatCocommaSnd limP).hom := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (Limits.pullback.lift_snd _ _ _).symm
      (fun s ↦ Limits.pullback.lift (s.snd ≫ (qcatCocommaArrow limP).hom) s.fst (by
        rw [Category.assoc]
        have hcond : (qcatCocommaArrow limP).hom ≫ (qcatArrowCod Q).hom =
            (qcatCocommaSnd limP).hom ≫ limP.hom := Limits.pullback.condition
        have hsnd : s.snd ≫ (qcatCocommaSnd limP).hom = s.fst ≫ Γ.hom := s.condition.symm
        rw [hcond, ← Category.assoc, hsnd, Category.assoc]
        rfl))
      (fun s ↦ Limits.pullback.lift_snd _ _ _)
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst]
          dsimp only [qcatCocommaArrow]
          exact Limits.pullback.lift_fst _ _ _
        · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc]
          rw [Limits.pullback.lift_snd]
          exact s.condition)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have h := congrArg (· ≫ (qcatCocommaArrow limP).hom) hm2
          rw [Category.assoc] at h
          change m ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _ at h
          rw [Limits.pullback.lift_fst] at h
          exact h
        · rw [Limits.pullback.lift_snd]
          exact hm1))
  have : SSet.Quasicategory (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj :=
    (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).property
  have hEvalP_eq := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpbPD_def hpbCocommaD
    (qcatIsofibration_qcatCommaSnd cP) (qcatIsofibration_qcatCocommaSnd limP)
    ΦP.hom (congrArg (fun k ↦ k.hom) hΦP_snd) hΦP_eq
  have hΨD_compat : ((qcatCommaConstantRes r Q).hom ≫ Ψt_hom) ≫ ptToA =
      ((qcatCommaConstantRes b Q).hom ≫ Ψl_hom) ≫ plToA := by
    rw [Category.assoc, hΨt_comm, Category.assoc, hΨl_comm, ← Category.assoc,
      ← Category.assoc, hpbD_comma.w]
  let ΨD : qcatComma cD ⟶ ⟨PD, inferInstance⟩ :=
    ObjectProperty.homMk (hpbPD.lift
      ((qcatCommaConstantRes r Q).hom ≫ Ψt_hom)
      ((qcatCommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
  let evalPD : (⟨PD, inferInstance⟩ : SSet.QCat.{u}) ⟶ qcatCocomma (Γ ≫ limP) :=
    ObjectProperty.homMk (hpbCocommaD.lift
      (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ ΦP.hom) (by
        rw [Category.assoc]
        have hΦP_snd_hom : ΦP.hom ≫ (qcatCocommaSnd limP).hom = (qcatCommaSnd cP).hom :=
          congrArg (fun k ↦ k.hom) hΦP_snd
        rw [hΦP_snd_hom]
        exact hpbPD_def.w))
  let ΦD : qcatComma cD ⟶ qcatCocomma (Γ ≫ limP) := ΨD ≫ evalPD
  have hΦD_eq : IsBicategoricalEquivalence ΦD :=
    IsBicategoricalEquivalence.comp hΨD_eq hEvalP_eq
  have hΦD_snd : ΦD ≫ qcatCocommaSnd (Γ ≫ limP) = qcatCommaSnd cD := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ΨD.hom ≫ evalPD.hom) ≫ (qcatCocommaSnd (Γ ≫ limP)).hom = (qcatCommaSnd cD).hom
    rw [Category.assoc]
    change ΨD.hom ≫ (hpbCocommaD.lift _ _ _ ≫ (qcatCocommaSnd (Γ ≫ limP)).hom) = _
    rw [hpbCocommaD.lift_fst]
    apply hpbD_fun.hom_ext
    · rw [Category.assoc]
      have h1 : ΨD.hom ≫ Limits.pullback.fst _ _ ≫ res_r.hom =
          (qcatCommaConstantRes r Q).hom ≫ (qcatCommaSnd cB).hom := by
        have h := congrArg (· ≫ Limits.pullback.fst _ _) (hpbPD.lift_fst
          ((qcatCommaConstantRes r Q).hom ≫ Ψt_hom) ((qcatCommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
        rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, hpbPt.lift_fst] at h
        exact h
      rw [h1]
      exact congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd r Q)
    · rw [Category.assoc]
      have h1 : ΨD.hom ≫ Limits.pullback.fst _ _ ≫ res_b.hom =
          (qcatCommaConstantRes b Q).hom ≫ (qcatCommaSnd cC).hom := by
        have h := congrArg (· ≫ Limits.pullback.fst _ _) (hpbPD.lift_snd
          ((qcatCommaConstantRes r Q).hom ≫ Ψt_hom) ((qcatCommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
        rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, hpbPl.lift_fst] at h
        exact h
      rw [h1]
      exact congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_snd b Q)
  have hΦD_fst : ΦD ≫ qcatCocommaFst (Γ ≫ limP) = qcatCommaFst cD := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ΨD.hom ≫ evalPD.hom) ≫ (qcatCocommaFst (Γ ≫ limP)).hom = (qcatCommaFst cD).hom
    have hfst_map : cocommaPMap.hom ≫ (qcatCocommaFst limP).hom = (qcatCocommaFst (Γ ≫ limP)).hom := by
      change cocommaPMap.hom ≫ (qcatCocommaArrow limP).hom ≫ (qcatArrowDom Q).hom =
        (qcatCocommaArrow (Γ ≫ limP)).hom ≫ (qcatArrowDom Q).hom
      rw [← Category.assoc]
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom Q).hom = _
      rw [Limits.pullback.lift_fst]
    rw [← hfst_map, ← Category.assoc, Category.assoc ΨD.hom]
    change (ΨD.hom ≫ (hpbCocommaD.lift _ _ _ ≫ cocommaPMap.hom)) ≫ (qcatCocommaFst limP).hom = _
    rw [hpbCocommaD.lift_snd, ← Category.assoc, Category.assoc (ΨD.hom ≫ _)]
    have hΦP_fst_hom : ΦP.hom ≫ (qcatCocommaFst limP).hom = (qcatCommaFst cP).hom :=
      congrArg (fun k ↦ k.hom) hΦP_fst
    rw [hΦP_fst_hom]
    have h1 := congrArg (· ≫ Limits.pullback.snd _ _ ≫ (qcatCommaFst c1).hom)
      (hpbPD.lift_fst ((qcatCommaConstantRes r Q).hom ≫ Ψt_hom)
        ((qcatCommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
    have hres_left_fst : (qcatCommaConstantRes pullbackCornerLeftInclusion.{u} Q).hom ≫
        (qcatCommaFst c1).hom = (qcatCommaFst cP).hom :=
      congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst pullbackCornerLeftInclusion.{u} Q)
    have hres_r_fst : (qcatCommaConstantRes r Q).hom ≫ (qcatCommaFst cB).hom =
        (qcatCommaFst cD).hom :=
      congrArg (fun k ↦ k.hom) (qcatCommaConstantRes_fst r Q)
    have hψt_fst_hom : ψt.hom ≫ (qcatCommaFst c1).hom = (qcatCommaFst cB).hom :=
      congrArg (fun k ↦ k.hom) hψt_fst
    rw [Category.assoc, ← Category.assoc pdToPt, hpdToPt_snd, Category.assoc, hres_left_fst,
      Category.assoc, ← Category.assoc Ψt_hom, hpbPt.lift_snd, hψt_fst_hom,
      ← Category.assoc, hres_r_fst] at h1
    rw [Category.assoc] at h1
    exact h1
  exact isLeftAdjoint_of_commaCocommaEquiv cD (Γ ≫ limP) ΦD hΦD_eq
    (eqToIso hΦD_fst) (eqToIso hΦD_snd)

/-- **Mono-pushout limit gluing from corner extensions**: any quasicategory `Q` equipped with
`StableCornerExtensionData` satisfies `HasMonoPushoutLimitGluing Q`. -/
theorem hasMonoPushoutLimitGluing_of_cornerExtensions (Q : SSet.QCat.{u})
    (hExt : StableCornerExtensionData Q) :
    HasMonoPushoutLimitGluing Q :=
  hasMonoPushoutLimitGluing_of_pullbackCornerLimits Q
    (Bicategory.IsLeftAdjoint.mk hExt.pullbackLimitAdjunction)

end MonoPushoutLimitGluing

/-!
### Section 1C.4: Mono-Pushout Colimit Gluing and Finite Bicompleteness
-/

section MonoPushoutColimitGluing

universe u

/-- For any monomorphism `l : A ⟶ C`, the codomain-endpoint arrow restriction map
`Fun(Δ[1], Fun(C, Q)) ⟶ Fun(C, Q) ×_{Fun(A, Q)} Fun(Δ[1], Fun(A, Q))` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_arrowRestriction_cod
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration (Limits.pullback.lift
      (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
        (functorQCatRestriction l Q)).hom
      (congrArg (fun k ↦ k.hom)
        (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm)) := by
  let o : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := EnrichedMappingCylinder.standardIntervalOne
  have : Mono o := mono_of_domain_unit_local o
  let P := Limits.pullback
    ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
    ((MonoidalClosed.pre (A ◁ o)).app Q.obj)
  have hpbP : IsPullback
      (Limits.pullback.fst
        ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ o)).app Q.obj))
      (Limits.pullback.snd
        ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
        ((MonoidalClosed.pre (A ◁ o)).app Q.obj))
      ((MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj)
      ((MonoidalClosed.pre (A ◁ o)).app Q.obj) :=
    IsPullback.of_hasPullback _ _
  have hIsoM := qcatIsofibration_pushoutProduct_restriction l o Q hpbP
  let eC0 : (ihom (C ⊗ (𝟙_ SSet.{u}))).obj Q.obj ≅
      (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj :=
    ihomTensorIso C (𝟙_ SSet.{u}) Q.obj ≪≫
      (ObjectProperty.ι SSet.Quasicategory).mapIso
        (functorQCatUnitIso (functorQCat C Q (canonicalFunctorQuasicategory C Q)))
  let eA0 : (ihom (A ⊗ (𝟙_ SSet.{u}))).obj Q.obj ≅
      (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj :=
    ihomTensorIso A (𝟙_ SSet.{u}) Q.obj ≪≫
      (ObjectProperty.ι SSet.Quasicategory).mapIso
        (functorQCatUnitIso (functorQCat A Q (canonicalFunctorQuasicategory A Q)))
  let eC1 : (ihom (C ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat C Q (canonicalFunctorQuasicategory C Q))).obj :=
    ihomTensorIso C (Δ[1] : SSet.{u}) Q.obj
  let eA1 : (ihom (A ⊗ (Δ[1] : SSet.{u}))).obj Q.obj ≅
      (qcatArrow (functorQCat A Q (canonicalFunctorQuasicategory A Q))).obj :=
    ihomTensorIso A (Δ[1] : SSet.{u}) Q.obj
  have hpre_o : ∀ (K : SSet.{u}),
      (MonoidalClosed.pre (K ◁ o)).app Q.obj ≫ (ihomTensorIso K (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom.hom =
      (ihomTensorIso K (Δ[1] : SSet.{u}) Q.obj).hom ≫
        (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom := by
    intro K
    have hnr := ihomTensorIso_natural_right K o Q.obj
    rw [MonoidalCategory.id_tensorHom] at hnr
    rw [← Category.assoc, hnr, Category.assoc]
    rfl
  have hpre_l0 : (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj ≫ eA0.hom =
      eC0.hom ≫ (functorQCatRestriction l Q).hom := by
    change (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj ≫
        (ihomTensorIso A (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom.hom =
      ((ihomTensorIso C (𝟙_ SSet.{u}) Q.obj).hom ≫
        (functorQCatUnitIso (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom.hom) ≫
        (functorQCatRestriction l Q).hom
    rw [← Category.assoc, ihomTensorIso_natural_left l (𝟙_ SSet.{u}) Q.obj, Category.assoc,
      Category.assoc]
    rfl
  have hpre_l1 : (MonoidalClosed.pre (MonoidalCategory.whiskerRight l (Δ[1] : SSet.{u}))).app Q.obj ≫
        eA1.hom =
      eC1.hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom :=
    ihomTensorIso_natural_left l (Δ[1] : SSet.{u}) Q.obj
  have hpre_l0_inv : (functorQCatRestriction l Q).hom ≫ eA0.inv =
      eC0.inv ≫ (MonoidalClosed.pre (l ▷ (𝟙_ SSet.{u}))).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre_l0, Iso.inv_hom_id_assoc]
  have hpre_oA_inv : (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom ≫ eA0.inv =
      eA1.inv ≫ (MonoidalClosed.pre (A ◁ o)).app Q.obj := by
    rw [Iso.comp_inv_eq, Category.assoc]
    rw [show (MonoidalClosed.pre (A ◁ o)).app Q.obj ≫ eA0.hom =
        eA1.hom ≫ (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom from
      hpre_o A, Iso.inv_hom_id_assoc]
  let eP : P ≅ Limits.pullback
      (functorQCatRestriction l Q).hom
      (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom :=
    { hom := Limits.pullback.map _ _ _ _ eC0.hom eA1.hom eA0.hom hpre_l0 (hpre_o A)
      inv := Limits.pullback.map _ _ _ _ eC0.inv eA1.inv eA0.inv hpre_l0_inv hpre_oA_inv
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;>
          simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  have hfac : eC1.inv ≫
      hpbP.lift
        ((MonoidalClosed.pre (C ◁ o)).app Q.obj)
        ((MonoidalClosed.pre (l ▷ (Δ[1] : SSet.{u}))).app Q.obj)
        (by rw [monoidalClosed_pre_comp_app, monoidalClosed_pre_comp_app,
          MonoidalCategory.whisker_exchange l o]) ≫
      eP.hom =
      Limits.pullback.lift
        (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction l Q)).hom
        (congrArg (fun k ↦ k.hom)
          (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm) := by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, eP, Limits.pullback.lift_fst]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_fst]
      rw [show (MonoidalClosed.pre (C ◁ o)).app Q.obj ≫ eC0.hom =
          eC1.hom ≫ (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom from
        hpre_o C]
      exact Iso.inv_hom_id_assoc eC1 _
    · simp only [Category.assoc, eP, Limits.pullback.lift_snd]
      rw [← Category.assoc (hpbP.lift _ _ _), hpbP.lift_snd, hpre_l1]
      exact Iso.inv_hom_id_assoc eC1 _
  rw [← hfac]
  exact qcatIsofibration_comp (qcatIsofibration_of_iso eC1.symm)
    (qcatIsofibration_comp hIsoM (qcatIsofibration_of_iso eP))

/-- Restriction map on constant-diagram cocomma quasicategories `qcatCocomma c_{K'} ⟶ qcatCocomma c_K`
induced by a map of indexing simplicial sets `f : K ⟶ K'`. -/
private def qcatCocommaConstantRes {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatCocomma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) :=
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction f Q
  ObjectProperty.homMk (Limits.pullback.lift
    ((qcatCocommaArrow cK' ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res).hom)
    (qcatCocommaSnd cK').hom
    (by
      change ((qcatCocommaArrow cK' ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
        qcatArrowCod _).hom = (qcatCocommaSnd cK' ≫ cK).hom
      rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
      have hcod : qcatCocommaArrow cK' ≫ qcatArrowCod _ = qcatCocommaSnd cK' ≫ cK' := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact Limits.pullback.condition
      rw [hcod, Category.assoc, constantDiagram_comp_restriction]))

private lemma qcatCocommaConstantRes_arrow {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCocommaConstantRes f Q ≫
        qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction f Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

private lemma qcatCocommaConstantRes_snd {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCocommaConstantRes f Q ≫
        qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

private lemma qcatCocommaConstantRes_fst {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u}) :
    qcatCocommaConstantRes f Q ≫
        qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        functorQCatRestriction f Q := by
  dsimp only [qcatCocommaFst]
  rw [← Category.assoc, qcatCocommaConstantRes_arrow, Category.assoc,
    qcatArrowDom_naturality_local, ← Category.assoc]

/-- Pushout of simplicial sets induces a pullback of constant-diagram cocomma quasicategories. -/
private theorem qcatCocommaConstantRes_isPullback {A B C D : SSet.{u}}
    {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (hpo : IsPushout t l r b) (Q : SSet.QCat.{u}) :
    IsPullback (qcatCocommaConstantRes r Q).hom (qcatCocommaConstantRes b Q).hom
      (qcatCocommaConstantRes t Q).hom (qcatCocommaConstantRes l Q).hom := by
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let cB := constantDiagram B Q (canonicalFunctorQuasicategory B Q)
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cD := constantDiagram D Q (canonicalFunctorQuasicategory D Q)
  have hpbFun : IsPullback
      (functorQCatRestriction r Q).hom (functorQCatRestriction b Q).hom
      (functorQCatRestriction t Q).hom (functorQCatRestriction l Q).hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback hpo.op).flip
  have hpbArr : IsPullback
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatRestriction r Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatRestriction b Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatRestriction t Q)).hom
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatRestriction l Q)).hom :=
    hpbFun.map (ihom (Δ[1] : SSet.{u}))
  have hcomm : (qcatCocommaConstantRes r Q).hom ≫ (qcatCocommaConstantRes t Q).hom =
      (qcatCocommaConstantRes b Q).hom ≫ (qcatCocommaConstantRes l Q).hom := by
    apply Limits.pullback.hom_ext
    · change (qcatCocommaConstantRes r Q ≫ qcatCocommaConstantRes t Q ≫ qcatCocommaArrow cA).hom =
        (qcatCocommaConstantRes b Q ≫ qcatCocommaConstantRes l Q ≫ qcatCocommaArrow cA).hom
      rw [qcatCocommaConstantRes_arrow, ← Category.assoc, qcatCocommaConstantRes_arrow,
        qcatCocommaConstantRes_arrow, ← Category.assoc, qcatCocommaConstantRes_arrow,
        Category.assoc, Category.assoc]
      congr 2
      exact ObjectProperty.hom_ext SSet.Quasicategory hpbArr.w
    · change (qcatCocommaConstantRes r Q ≫ qcatCocommaConstantRes t Q ≫ qcatCocommaSnd cA).hom =
        (qcatCocommaConstantRes b Q ≫ qcatCocommaConstantRes l Q ≫ qcatCocommaSnd cA).hom
      rw [qcatCocommaConstantRes_snd, qcatCocommaConstantRes_snd,
        qcatCocommaConstantRes_snd, qcatCocommaConstantRes_snd]
  have harrow : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (qcatCocommaConstantRes g Q).hom ≫ (qcatCocommaArrow _).hom =
        (qcatCocommaArrow _).hom ≫
          (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatRestriction g Q)).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_arrow g Q)
  have hsnd_hom : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (qcatCocommaConstantRes g Q).hom ≫ (qcatCocommaSnd _).hom = (qcatCocommaSnd _).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_snd g Q)
  have hcod_nat : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (qcatArrowCod _).hom ≫ (functorQCatRestriction g Q).hom =
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
          (functorQCatRestriction g Q)).hom ≫ (qcatArrowCod _).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (qcatArrowCod_naturality_local (functorQCatRestriction g Q)).symm
  have hc_res : ∀ {X Y : SSet.{u}} (g : X ⟶ Y),
      (constantDiagram Y Q (canonicalFunctorQuasicategory Y Q)).hom ≫
        (functorQCatRestriction g Q).hom =
      (constantDiagram X Q (canonicalFunctorQuasicategory X Q)).hom :=
    fun g ↦ congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction g Q)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
    (fun s ↦ Limits.pullback.lift
      (hpbArr.lift (s.fst ≫ (qcatCocommaArrow cB).hom) (s.snd ≫ (qcatCocommaArrow cC).hom) (by
        have h := congrArg (· ≫ (qcatCocommaArrow cA).hom) s.condition
        rw [Category.assoc, Category.assoc, harrow t, harrow l] at h
        simpa only [Category.assoc] using h))
      (s.fst ≫ (qcatCocommaSnd cB).hom)
      (by
        apply hpbFun.hom_ext
        · rw [Category.assoc, hcod_nat r,
            ← Category.assoc, hpbArr.lift_fst, Category.assoc]
          have hcodB : (qcatCocommaArrow cB).hom ≫ (qcatArrowCod _).hom =
              (qcatCocommaSnd cB).hom ≫ cB.hom := Limits.pullback.condition
          rw [hcodB, Category.assoc, Category.assoc, hc_res r]
        · rw [Category.assoc, hcod_nat b,
            ← Category.assoc, hpbArr.lift_snd, Category.assoc]
          have hcodC : (qcatCocommaArrow cC).hom ≫ (qcatArrowCod _).hom =
              (qcatCocommaSnd cC).hom ≫ cC.hom := Limits.pullback.condition
          have hsnd : s.fst ≫ (qcatCocommaSnd cB).hom = s.snd ≫ (qcatCocommaSnd cC).hom := by
            have h := congrArg (· ≫ (qcatCocommaSnd cA).hom) s.condition
            rw [Category.assoc, Category.assoc, hsnd_hom t, hsnd_hom l] at h
            exact h
          rw [hcodC, hsnd, Category.assoc, Category.assoc, hc_res b]))
    (fun s ↦ by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ (qcatCocommaConstantRes r Q).hom ≫ (qcatCocommaArrow cB).hom =
          s.fst ≫ (qcatCocommaArrow cB).hom
        rw [harrow r, ← Category.assoc]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
        rw [Limits.pullback.lift_fst, hpbArr.lift_fst]
      · rw [Category.assoc]
        change _ ≫ (qcatCocommaConstantRes r Q).hom ≫ (qcatCocommaSnd cB).hom =
          s.fst ≫ (qcatCocommaSnd cB).hom
        rw [hsnd_hom r]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
        rw [Limits.pullback.lift_snd])
    (fun s ↦ by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ (qcatCocommaConstantRes b Q).hom ≫ (qcatCocommaArrow cC).hom =
          s.snd ≫ (qcatCocommaArrow cC).hom
        rw [harrow b, ← Category.assoc]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
        rw [Limits.pullback.lift_fst, hpbArr.lift_snd]
      · rw [Category.assoc]
        change _ ≫ (qcatCocommaConstantRes b Q).hom ≫ (qcatCocommaSnd cC).hom =
          s.snd ≫ (qcatCocommaSnd cC).hom
        rw [hsnd_hom b]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
        rw [Limits.pullback.lift_snd]
        have h := congrArg (· ≫ (qcatCocommaSnd cA).hom) s.condition
        rw [Category.assoc, Category.assoc, hsnd_hom t, hsnd_hom l] at h
        exact h)
    (fun s m hm1 hm2 ↦ by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
        apply hpbArr.hom_ext
        · rw [hpbArr.lift_fst, ← hm1, Category.assoc]
          exact congrArg (m ≫ ·) (harrow r).symm
        · rw [hpbArr.lift_snd, ← hm2, Category.assoc]
          exact congrArg (m ≫ ·) (harrow b).symm
      · rw [Limits.pullback.lift_snd, ← hm1, Category.assoc]
        exact congrArg (m ≫ ·) (hsnd_hom r).symm))

/-- For any monomorphism `l : A ⟶ C`, `qcatCocommaConstantRes l Q` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCocommaConstantRes
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration (qcatCocommaConstantRes l Q).hom := by
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let resL := functorQCatRestriction l Q
  let m := Limits.pullback.lift
    (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
    (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom
    (congrArg (fun k ↦ k.hom) (qcatArrowCod_naturality_local resL).symm)
  have hm : QCatIsofibration m := qcatIsofibration_arrowRestriction_cod l Q
  have hc_res : cC.hom ≫ resL.hom = cA.hom :=
    congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction l Q)
  have hsnd_l : (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaSnd cA).hom =
      (qcatCocommaSnd cC).hom :=
    congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_snd l Q)
  have harrow_l : (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaArrow cA).hom =
      (qcatCocommaArrow cC).hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom :=
    congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_arrow l Q)
  let bot : (qcatCocomma cA).obj ⟶ Limits.pullback resL.hom
      (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom :=
    Limits.pullback.lift ((qcatCocommaSnd cA).hom ≫ cC.hom) (qcatCocommaArrow cA).hom (by
      rw [Category.assoc, hc_res]
      exact (Limits.pullback.condition).symm)
  have hcomm : (qcatCocommaConstantRes l Q).hom ≫ bot = (qcatCocommaArrow cC).hom ≫ m := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
        ← Category.assoc, hsnd_l]
      exact (Limits.pullback.condition).symm
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
      exact harrow_l
  have hpb : IsPullback (qcatCocommaConstantRes l Q).hom (qcatCocommaArrow cC).hom bot m :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ Limits.pullback.lift s.snd (s.fst ≫ (qcatCocommaSnd cA).hom) (by
        have h := congrArg (· ≫ Limits.pullback.fst _ _) s.condition
        rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
          ← Category.assoc] at h
        exact h.symm))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc]
          change _ ≫ (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaArrow cA).hom =
            s.fst ≫ (qcatCocommaArrow cA).hom
          rw [harrow_l, ← Category.assoc]
          change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
          rw [Limits.pullback.lift_fst]
          have h := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
          rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd] at h
          exact h.symm
        · rw [Category.assoc]
          change _ ≫ (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaSnd cA).hom =
            s.fst ≫ (qcatCocommaSnd cA).hom
          rw [hsnd_l]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd])
      (fun s ↦ Limits.pullback.lift_fst _ _ _)
      (fun s k hk1 hk2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]; exact hk2
        · rw [Limits.pullback.lift_snd, ← hk1, Category.assoc, hsnd_l]; rfl))
  exact qcatIsofibration_of_isPullback hpb hm

/-- For any monomorphism `l : A ⟶ C`, the pushout-corner map
`qcatCocomma c_C ⟶ F_C ×_{F_A} qcatCocomma c_A` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCocommaConstantRes_fst
    {A C : SSet.{u}} (l : A ⟶ C) [Mono l] (Q : SSet.QCat.{u}) :
    QCatIsofibration
      (Limits.pullback.lift
        (qcatCocommaFst (constantDiagram C Q (canonicalFunctorQuasicategory C Q))).hom
        (qcatCocommaConstantRes l Q).hom
        (congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst l Q).symm)) := by
  let m := Limits.pullback.lift
    (f := (functorQCatRestriction l Q).hom ⊗ₘ (functorQCatRestriction l Q).hom)
    (g := CartesianMonoidalCategory.lift
      (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
      (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom)
    (CartesianMonoidalCategory.lift
      (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom
      (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom)
    (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
      (functorQCatRestriction l Q)).hom
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact congrArg (fun k ↦ k.hom)
          (qcatArrowDom_naturality_local (functorQCatRestriction l Q)).symm
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact congrArg (fun k ↦ k.hom)
          (qcatArrowCod_naturality_local (functorQCatRestriction l Q)).symm)
  have hm : QCatIsofibration m := qcatIsofibration_arrowRestriction_domCod l Q
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let resL := functorQCatRestriction l Q
  let P := Limits.pullback resL.hom (qcatCocommaFst cA).hom
  let top := Limits.pullback.lift (qcatCocommaFst cC).hom (qcatCocommaConstantRes l Q).hom
    (congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst l Q).symm)
  let bot : P ⟶ Limits.pullback (resL.hom ⊗ₘ resL.hom)
      (CartesianMonoidalCategory.lift
        (qcatArrowDom (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom
        (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom) :=
    Limits.pullback.lift
      (CartesianMonoidalCategory.lift
        (Limits.pullback.fst resL.hom (qcatCocommaFst cA).hom)
        (Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ (qcatCocommaSnd cA).hom ≫ cC.hom))
      (Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ (qcatCocommaArrow cA).hom)
      (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            ← Category.assoc, CartesianMonoidalCategory.lift_fst,
            Category.assoc, CartesianMonoidalCategory.lift_fst]
          exact Limits.pullback.condition
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            ← Category.assoc, CartesianMonoidalCategory.lift_snd,
            Category.assoc, Category.assoc,
            show cC.hom ≫ resL.hom = cA.hom from
              congrArg (fun k ↦ k.hom) (constantDiagram_comp_restriction l Q),
            Category.assoc, CartesianMonoidalCategory.lift_snd]
          exact congrArg (Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ ·)
            (Limits.pullback.condition
              (f := (qcatArrowCod (functorQCat A Q (canonicalFunctorQuasicategory A Q))).hom)
              (g := cA.hom)).symm)
  have hbot_ff : bot ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
      Limits.pullback.fst resL.hom (qcatCocommaFst cA).hom := by
    rw [← Category.assoc, Limits.pullback.lift_fst, CartesianMonoidalCategory.lift_fst]
  have hbot_fs : bot ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
      Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ (qcatCocommaSnd cA).hom ≫ cC.hom := by
    rw [← Category.assoc, Limits.pullback.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hbot_s : bot ≫ Limits.pullback.snd _ _ =
      Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ (qcatCocommaArrow cA).hom :=
    Limits.pullback.lift_snd _ _ _
  have hm_ff : m ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
      (qcatArrowDom (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom := by
    rw [← Category.assoc, Limits.pullback.lift_fst, CartesianMonoidalCategory.lift_fst]
  have hm_fs : m ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
      (qcatArrowCod (functorQCat C Q (canonicalFunctorQuasicategory C Q))).hom := by
    rw [← Category.assoc, Limits.pullback.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hm_s : m ≫ Limits.pullback.snd _ _ =
      (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom :=
    Limits.pullback.lift_snd _ _ _
  have hsnd_l : (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaSnd cA).hom = (qcatCocommaSnd cC).hom :=
    congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_snd l Q)
  have harrow_l : (qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaArrow cA).hom =
      (qcatCocommaArrow cC).hom ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) resL).hom :=
    congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_arrow l Q)
  have hcomm : top ≫ bot = (qcatCocommaArrow cC).hom ≫ m := by
    apply Limits.pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, hbot_ff, Limits.pullback.lift_fst,
          Category.assoc, Category.assoc, hm_ff]
        rfl
      · rw [Category.assoc, Category.assoc, hbot_fs, ← Category.assoc, Limits.pullback.lift_snd,
          ← Category.assoc, hsnd_l, Category.assoc, Category.assoc, hm_fs]
        exact (Limits.pullback.condition).symm
    · rw [Category.assoc, hbot_s, ← Category.assoc, Limits.pullback.lift_snd, harrow_l,
        Category.assoc, hm_s]
  have hpb : IsPullback top (qcatCocommaArrow cC).hom bot m :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ Limits.pullback.lift
        s.snd
        (s.fst ≫ Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom ≫ (qcatCocommaSnd cA).hom)
        (by
          have h1 := congrArg (· ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
            s.condition
          rw [Category.assoc, hbot_fs, Category.assoc, hm_fs] at h1
          simpa only [Category.assoc] using h1.symm))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change _ ≫ (top ≫ Limits.pullback.fst _ _) = _
          simp only [top, Limits.pullback.lift_fst]
          change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom _).hom = _
          rw [Limits.pullback.lift_fst]
          have h2 := congrArg (· ≫ Limits.pullback.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
            s.condition
          rw [Category.assoc, hbot_ff, Category.assoc, hm_ff] at h2
          exact h2.symm
        · change _ ≫ (top ≫ Limits.pullback.snd _ _) = _
          simp only [top, Limits.pullback.lift_snd]
          apply Limits.pullback.hom_ext
          · change _ ≫ ((qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaArrow cA).hom) = _
            rw [harrow_l, ← Category.assoc]
            change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
            rw [Limits.pullback.lift_fst]
            have h3 := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
            rw [Category.assoc, hbot_s, Category.assoc, hm_s] at h3
            rw [← Category.assoc] at h3
            exact h3.symm
          · change _ ≫ ((qcatCocommaConstantRes l Q).hom ≫ (qcatCocommaSnd cA).hom) = _
            rw [hsnd_l]
            exact Limits.pullback.lift_snd _ _ _)
      (fun s ↦ Limits.pullback.lift_fst _ _ _)
      (fun s k hk1 hk2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, ← hk2]; rfl
        · change k ≫ (qcatCocommaSnd cC).hom = _
          rw [Limits.pullback.lift_snd, ← hk1, Category.assoc]
          have h1 : top ≫ Limits.pullback.snd resL.hom (qcatCocommaFst cA).hom =
              (qcatCocommaConstantRes l Q).hom := Limits.pullback.lift_snd _ _ _
          congr 1
          rw [← Category.assoc, h1, hsnd_l]))
  exact qcatIsofibration_of_isPullback hpb hm

/-- Direct evaluation map `qcatCocomma c_{Δ[1]} ⟶ qcatComma (qcatArrowCod Q)` given by
restricting arrows in `Fun(Δ[1], Q)` to vertex `1` (via `qcatArrowCod Q`). -/
private def qcatCocommaDelta1Eval1 (Q : SSet.QCat.{u}) :
    qcatCocomma (constantDiagram (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ⟶
      qcatComma (qcatArrowCod Q) :=
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let arr1 : qcatCocomma c1 ⟶ qcatArrow Q :=
    qcatCocommaArrow c1 ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)
  have hcond : qcatCocommaFst c1 ≫ qcatArrowCod Q = arr1 ≫ qcatArrowDom Q := by
    dsimp only [arr1, qcatCocommaFst]
    rw [Category.assoc, Category.assoc, qcatArrowDom_naturality_local (qcatArrowCod Q)]
  ObjectProperty.homMk (Limits.pullback.lift (qcatCocommaFst c1).hom arr1.hom
    (congrArg (fun f ↦ f.hom) hcond))

private lemma qcatCocommaDelta1Eval1_fst (Q : SSet.QCat.{u}) :
    qcatCocommaDelta1Eval1 Q ≫ qcatCommaFst (qcatArrowCod Q) =
      qcatCocommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

private lemma qcatCocommaDelta1Eval1_arrow (Q : SSet.QCat.{u}) :
    qcatCocommaDelta1Eval1 Q ≫ qcatCommaArrow (qcatArrowCod Q) =
      qcatCocommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

private lemma constantDiagram_delta1_comp_qcatArrowCod (Q : SSet.QCat.{u}) :
    constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q) ≫
        qcatArrowCod Q = 𝟙 Q := by
  rw [← functorQCatRestriction_delta0_comp_delta0Iso Q, ← Category.assoc,
    constantDiagram_comp_restriction, constantDiagram_delta0_comp_delta0Iso]

private lemma qcatCocommaDelta1Eval1_snd (Q : SSet.QCat.{u}) :
    qcatCocommaDelta1Eval1 Q ≫ qcatCommaSnd (qcatArrowCod Q) =
      qcatCocommaSnd (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) := by
  dsimp only [qcatCommaSnd]
  rw [← Category.assoc, qcatCocommaDelta1Eval1_arrow, Category.assoc,
    qcatArrowCod_naturality_local, ← Category.assoc]
  have hcod : qcatCocommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
      qcatArrowCod (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
      qcatCocommaSnd (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
      constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.condition
  rw [hcod, Category.assoc, constantDiagram_delta1_comp_qcatArrowCod, Category.comp_id]

private lemma eq_eqToHom_of_comp_eqToHom {C : Type*} [Category C]
    {a b c : C} {h1 : b = c} {h2 : a = c} {f : a ⟶ b}
    (h : f ≫ eqToHom h1 = eqToHom h2) :
    f = eqToHom (h2.trans h1.symm) := by
  subst h1; subst h2; simpa using h

set_option maxHeartbeats 400000 in
private noncomputable def qcatArrowCodAdjConstantDelta1 (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (qcatArrowCod Q)
      (constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) := by
  have hL_eq : functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫
        (functorQCatUnitIso Q).hom = qcatArrowCod Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (stdSimplexTerminalVertex.{u} 1)).app Q.obj ≫
        (MonoidalClosed.unitIsoSelf Q.obj).hom = (qcatArrowCod Q).hom
    have hv : stdSimplexTerminalVertex.{u} 1 = EnrichedMappingCylinder.standardIntervalOne.{u} := by
      ext m x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rfl
    rw [hv]
    symm
    rw [← Iso.comp_inv_eq]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left]
    change (𝟙_ SSet.{u} ◁ (qcatArrowCod Q).hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q.obj).hom) = _
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩; rfl
  let hBase := functorQCatRestriction_adj_of_terminalHomotopy
    (stdSimplexTerminalVertex.{u} 1)
    (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))
    (CartesianMonoidalCategory.toUnit_unique _ _)
    (stdSimplexTerminalHomotopy.{u} 1)
    (by
      ext m x; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      change (if (SSet.stdSimplex.objEquiv
          ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0
        then (SSet.stdSimplex.objEquiv x).toOrderHom a else Fin.last 1) =
        (SSet.stdSimplex.objEquiv x).toOrderHom a
      have hz : (SSet.stdSimplex.objEquiv
          ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0 :=
        rfl
      rw [hz]; rfl)
    (by
      ext m x; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      change (if (SSet.stdSimplex.objEquiv
          ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 0
        then (SSet.stdSimplex.objEquiv x).toOrderHom a else Fin.last 1) = Fin.last 1
      have ho : (SSet.stdSimplex.objEquiv
          ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 1 :=
        rfl
      rw [ho]; rfl)
    (by
      ext m p; apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0
        then Fin.last 1 else Fin.last 1) = Fin.last 1
      simp)
    (CartesianMonoidalCategory.toUnit_unique _ _) Q
  let e := functorQCatUnitIso Q
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  have hc1_eq : c1 = e.inv ≫ functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q :=
    constantDiagram_eq_unitIso_comp_restriction (Δ[1] : SSet.{u}) Q
  have hLR : functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫
        functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q =
      qcatArrowCod Q ≫ c1 := by
    rw [← hL_eq, hc1_eq, Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  have hcomp_id : functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
        functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))).app Q.obj ≫
        (MonoidalClosed.pre (stdSimplexTerminalVertex.{u} 1)).app Q.obj = 𝟙 _
    rw [monoidalClosed_pre_comp_app,
      CartesianMonoidalCategory.toUnit_unique
        (stdSimplexTerminalVertex.{u} 1 ≫ CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) (𝟙 _)]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalClosed.uncurry_id_eq_ev]
  exact
    { unit := hBase.unit ≫ eqToHom hLR
      counit := eqToHom (constantDiagram_delta1_comp_qcatArrowCod Q)
      left_triangle := by
        have hlt := hBase.left_triangle
        have hL1 : (hBase.unit ≫ eqToHom hLR) ▷ qcatArrowCod Q =
            eqToHom (by rw [Category.id_comp, ← hL_eq, Category.id_comp]) ≫
              ((hBase.unit ▷ functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q) ▷ e.hom) ≫
              eqToHom (by rw [← hLR, ← hL_eq, Category.assoc, Category.assoc]) := by
          rw [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local]
          have hwr : hBase.unit ▷ qcatArrowCod Q =
              eqToHom (by rw [← hL_eq]) ≫
                (hBase.unit ▷ (functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫ e.hom)) ≫
                eqToHom (by rw [← hL_eq]) := by
            generalize_proofs p1 p2
            revert p1 p2
            dsimp only [e]
            rw [← hL_eq]; intro _ _; simp
          rw [hwr]
          have h1 : hBase.unit ▷
                (functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫ e.hom) =
              (Bicategory.associator _ _ e.hom).inv ≫
                ((hBase.unit ▷ functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q) ▷ e.hom) ≫
                (Bicategory.associator _ _ e.hom).hom := by
            rw [eq_comm, Iso.inv_comp_eq, ← Bicategory.associator_naturality_left]
          rw [h1]
          simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
            Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hbase_unit : hBase.unit ▷ functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q =
            eqToHom (by
              rw [Category.id_comp, Category.assoc, hcomp_id, Category.comp_id]) := by
          dsimp only [Bicategory.leftZigzag] at hlt
          have hc : hBase.counit = eqToHom hcomp_id := rfl
          rw [hc, bicategoricalComp] at hlt
          have hbic : (BicategoricalCoherence.iso
              (f := (functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q) ≫
                functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q)
              (g := functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q)).hom =
              eqToHom (Category.assoc _ _ _) := by
            change (Bicategory.associator _ _ _).hom = eqToHom _
            exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _)
          rw [hbic] at hlt
          simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom_local, eqToHom_trans] at hlt
          exact eq_eqToHom_of_comp_eqToHom hlt
        dsimp only [Bicategory.leftZigzag]
        rw [bicategoricalComp, hL1, hbase_unit, eqToHom_whiskerRight_local, whiskerLeft_eqToHom_local]
        have hbic : (BicategoricalCoherence.iso
            (f := (qcatArrowCod Q ≫ c1) ≫ qcatArrowCod Q)
            (g := qcatArrowCod Q ≫ c1 ≫ qcatArrowCod Q)).hom =
            eqToHom (Category.assoc _ _ _) := by
          change (Bicategory.associator _ _ _).hom = eqToHom _
          exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _)
        rw [hbic]
        simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          eqToIso.hom, eqToIso.inv, eqToHom_trans]
      right_triangle := by
        have hrt := hBase.right_triangle
        have hR1 : c1 ◁ (hBase.unit ≫ eqToHom hLR) =
            eqToHom (by rw [hc1_eq, Category.comp_id, Category.comp_id]) ≫
              (e.inv ◁ (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
                hBase.unit)) ≫
              eqToHom (by rw [← hLR, hc1_eq, Category.assoc]) := by
          rw [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local,
            whiskerLeft_eq_local hc1_eq hBase.unit]
          have h1 : (e.inv ≫ functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q) ◁
                hBase.unit =
              (Bicategory.associator e.inv _ _).hom ≫
                (e.inv ◁ (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
                  hBase.unit)) ≫
                (Bicategory.associator e.inv _ _).inv := by
            have hnat := Bicategory.associator_naturality_right e.inv
              (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              hBase.unit
            simpa only [Category.assoc] using (Iso.eq_comp_inv _).mpr hnat
          rw [h1]
          simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
            Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hbase_unit : functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ◁
              hBase.unit =
            eqToHom (by
              rw [Category.comp_id, ← Category.assoc, hcomp_id, Category.id_comp]) := by
          dsimp only [Bicategory.rightZigzag] at hrt
          have hc : hBase.counit = eqToHom hcomp_id := rfl
          rw [hc, bicategoricalComp] at hrt
          have hbic : (BicategoricalCoherence.iso
              (f := functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              (g := (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q ≫
                functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q) ≫
                functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)).hom =
              eqToHom (Category.assoc _ _ _).symm := by
            change (α_ (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)
              (functorQCatRestriction (stdSimplexTerminalVertex.{u} 1) Q)
              (functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) Q)).inv = eqToHom _
            exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso _ _ _)
          rw [hbic] at hrt
          simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight_local, eqToHom_trans] at hrt
          exact eq_eqToHom_of_comp_eqToHom hrt
        dsimp only [Bicategory.rightZigzag]
        rw [bicategoricalComp, hR1, hbase_unit, whiskerLeft_eqToHom_local, eqToHom_whiskerRight_local]
        have hbic : (BicategoricalCoherence.iso
            (f := c1 ≫ qcatArrowCod Q ≫ c1)
            (g := (c1 ≫ qcatArrowCod Q) ≫ c1)).hom =
            eqToHom (Category.assoc _ _ _).symm := by
          change (α_ c1 (qcatArrowCod Q) c1).inv = eqToHom _
          exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso _ _ _)
        rw [hbic]
        simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          eqToIso.hom, eqToIso.inv, eqToHom_trans] }

private lemma qcatArrowCodAdjConstantDelta1_counit (Q : SSet.QCat.{u}) :
    (qcatArrowCodAdjConstantDelta1 Q).counit =
      eqToHom (constantDiagram_delta1_comp_qcatArrowCod Q) := rfl

/-- `qcatCocommaDelta1Eval1 Q` is a bicategorical equivalence. -/
private theorem isBicategoricalEquivalence_qcatCocommaDelta1Eval1 (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (qcatCocommaDelta1Eval1 Q) := by
  let adj1 := qcatArrowCodAdjConstantDelta1 Q
  have hcounit_eq : adj1.counit = eqToHom (constantDiagram_delta1_comp_qcatArrowCod Q) :=
    qcatArrowCodAdjConstantDelta1_counit Q
  obtain ⟨Ψ₁, hΨ₁_eq, hΨ₁_fst, hΨ₁_snd, hdom, hcod, hRcod, hcell⟩ :=
    qcatAdjunction_to_cocommaCommaEquiv_with_cell adj1
  have h2iso : Nonempty (Ψ₁ ≅ qcatCocommaDelta1Eval1 Q) := by
    refine qcatComma_twoIso_of_arrow_twoCell_eq Ψ₁ (qcatCocommaDelta1Eval1 Q)
      (hΨ₁_fst.trans (qcatCocommaDelta1Eval1_fst Q).symm)
      (hΨ₁_snd.trans (qcatCocommaDelta1Eval1_snd Q).symm)
      (by
        rw [hdom, ← qcatCocommaDelta1Eval1_fst Q, Category.assoc]
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((qcatCocommaDelta1Eval1 Q).hom ≫ (qcatCommaFst (qcatArrowCod Q)).hom) ≫
            (qcatArrowCod Q).hom =
          ((qcatCocommaDelta1Eval1 Q).hom ≫ (qcatCommaArrow (qcatArrowCod Q)).hom) ≫
            (qcatArrowDom Q).hom
        rw [Category.assoc, Category.assoc]
        congr 1
        exact Limits.pullback.condition)
      (by rw [hcod, ← qcatCocommaDelta1Eval1_snd Q]; rfl)
      ?_
    rw [hcounit_eq] at hcell
    have hcell_simp : eqToHom hdom.symm ≫ twoCellOfQCatArrow (Ψ₁ ≫ qcatCommaArrow (qcatArrowCod Q)) ≫
        eqToHom hcod =
        (eqToHom (rfl :
          qcatCocommaFst _ ≫ qcatArrowCod Q = (qcatCocommaArrow _ ≫ qcatArrowDom _) ≫ qcatArrowCod Q) ≫
          (twoCellOfQCatArrow (qcatCocommaArrow _) ▷ qcatArrowCod Q) ≫
          eqToHom (by rw [hRcod, Category.assoc, constantDiagram_delta1_comp_qcatArrowCod,
            Category.comp_id])) := by
      rw [hcell]
      simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
        whiskerLeft_eqToHom_local, Bicategory.Strict.associator_eqToIso,
        Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
        Category.assoc, eqToHom_trans]
    have hcomp := twoCellOfQCatArrow_comp_right
      (qcatCocommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)))
      (qcatArrowCod Q)
    have hR : twoCellOfQCatArrow (qcatCocommaDelta1Eval1 Q ≫ qcatCommaArrow (qcatArrowCod Q)) =
        eqToHom (by rw [qcatCocommaDelta1Eval1_arrow]) ≫
          twoCellOfQCatArrow (qcatCocommaArrow _ ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)) ≫
          eqToHom (by rw [qcatCocommaDelta1Eval1_arrow]) := by
      have haux : ∀ {a b : qcatCocomma (constantDiagram (Δ[1] : SSet.{u}) Q
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ⟶ qcatArrow Q}
          (hab : a = b),
          twoCellOfQCatArrow a = eqToHom (by rw [hab]) ≫ twoCellOfQCatArrow b ≫
            eqToHom (by rw [hab]) := by
        intro a b hab; subst hab; simp
      exact haux (qcatCocommaDelta1Eval1_arrow Q)
    have hL : twoCellOfQCatArrow (Ψ₁ ≫ qcatCommaArrow (qcatArrowCod Q)) =
        eqToHom hdom ≫
          eqToHom (rfl :
            qcatCocommaFst _ ≫ qcatArrowCod Q = (qcatCocommaArrow _ ≫ qcatArrowDom _) ≫ qcatArrowCod Q) ≫
          (twoCellOfQCatArrow (qcatCocommaArrow _) ▷ qcatArrowCod Q) ≫
          eqToHom (by rw [hRcod, Category.assoc, constantDiagram_delta1_comp_qcatArrowCod,
            Category.comp_id]) ≫
          eqToHom hcod.symm := by
      have h' := congrArg (fun x ↦ eqToHom hdom ≫ x ≫ eqToHom hcod.symm) hcell_simp
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    rw [hL, hR]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [← hcomp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨iso⟩ := h2iso
  exact hΨ₁_eq.of_iso iso

/-- The canonical colimit mate 2-cell `res f ≫ colimK ⟶ colimK'` for a map `f : K ⟶ K'`
and colimit adjunctions `colimK ⊣ c_K` and `colimK' ⊣ c_{K'}`. -/
private noncomputable def colimitMateTwoCell {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {colimK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {colimK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction colimK
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (adjK' : Bicategory.Adjunction colimK'
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) :
    functorQCatRestriction f Q ≫ colimK ⟶ colimK' :=
  let res := functorQCatRestriction f Q
  (Bicategory.leftUnitor (res ≫ colimK)).inv ≫
    (adjK'.unit ▷ (res ≫ colimK)) ≫
    eqToHom (by
      rw [Category.assoc, ← Category.assoc (constantDiagram K' Q _),
        constantDiagram_comp_restriction]) ≫
    (colimK' ◁ adjK.counit) ≫
    (Bicategory.rightUnitor colimK').hom

/-- Key triangle identity for the colimit mate: whiskering `colimitMateTwoCell` on the left
by `c_{K'}` and composing with `adjK'.counit` recovers `adjK.counit`. -/
private lemma cK_whisker_colimitMateTwoCell_comp_counit
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {colimK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {colimK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction colimK
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (adjK' : Bicategory.Adjunction colimK'
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) :
    (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q) ◁
        colimitMateTwoCell f Q adjK adjK') ≫ adjK'.counit =
      eqToHom (by
        rw [← Category.assoc, constantDiagram_comp_restriction]) ≫
        adjK.counit := by
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction f Q
  have hres : cK' ≫ res = cK := constantDiagram_comp_restriction f Q
  dsimp only [colimitMateTwoCell]
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc]
  have h1 : cK' ◁ (adjK'.unit ▷ (res ≫ colimK)) =
      eqToHom (Category.assoc cK' (𝟙 _) (res ≫ colimK)).symm ≫
        ((cK' ◁ adjK'.unit) ▷ (res ≫ colimK)) ≫
        eqToHom (Category.assoc cK' (colimK' ≫ cK') (res ≫ colimK)) := by
    have hnat := Bicategory.associator_naturality_middle cK' adjK'.unit (res ≫ colimK)
    have h' := (Iso.eq_inv_comp (Bicategory.associator cK' (𝟙 _) (res ≫ colimK))).mpr hnat.symm
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc] using h'
  have h2 : (cK' ◁ (colimK' ◁ adjK.counit)) ≫
      eqToHom (by rw [Category.comp_id]) ≫ adjK'.counit =
      eqToHom (by rw [← Category.assoc]) ≫
        (adjK'.counit ▷ (cK ≫ colimK)) ≫
        eqToHom (by rw [Category.id_comp]) ≫
        adjK.counit := by
    have hnat := (Bicategory.associator_naturality_right cK' colimK' adjK.counit).symm
    have hnat' : cK' ◁ (colimK' ◁ adjK.counit) =
        eqToHom (Category.assoc cK' colimK' (cK ≫ colimK)).symm ≫
          ((cK' ≫ colimK') ◁ adjK.counit) ≫
          eqToHom (Category.assoc cK' colimK' (𝟙 Q)) := by
      have h' := congrArg (fun x ↦ (Bicategory.associator cK' colimK' (cK ≫ colimK)).inv ≫ x) hnat
      simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    rw [hnat']
    have hexch := Bicategory.whisker_exchange adjK'.counit adjK.counit
    have hstep : ((cK' ≫ colimK') ◁ adjK.counit) ≫
        eqToHom (by rw [Category.assoc, Category.comp_id]) ≫ adjK'.counit =
        (adjK'.counit ▷ (cK ≫ colimK)) ≫ eqToHom (Category.id_comp _) ≫ adjK.counit := by
      have hlu := Bicategory.leftUnitor_naturality adjK.counit
      have hru := Bicategory.rightUnitor_naturality adjK'.counit
      simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        eqToIso.hom] at hlu hru
      calc ((cK' ≫ colimK') ◁ adjK.counit) ≫
              eqToHom (by rw [Category.assoc, Category.comp_id]) ≫ adjK'.counit
          = ((cK' ≫ colimK') ◁ adjK.counit) ≫
              (adjK'.counit ▷ 𝟙 Q) ≫ eqToHom (Category.comp_id (𝟙 Q)) := by
            rw [hru]
        _ = (adjK'.counit ▷ (cK ≫ colimK)) ≫
              (𝟙 Q ◁ adjK.counit) ≫ eqToHom (Category.id_comp (𝟙 Q)) := by
            rw [← Category.assoc ((cK' ≫ colimK') ◁ adjK.counit),
              ← Category.assoc (adjK'.counit ▷ (cK ≫ colimK))]
            exact congrArg (· ≫ eqToHom (Category.comp_id (𝟙 Q))) hexch
        _ = (adjK'.counit ▷ (cK ≫ colimK)) ≫ eqToHom (Category.id_comp _) ≫ adjK.counit := by
            rw [hlu]
    simp only [Category.assoc, eqToHom_trans_assoc]
    exact congrArg (eqToHom _ ≫ ·) hstep
  rw [h1]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [h2]
  have hrt := adjK'.right_triangle
  dsimp only [Bicategory.rightZigzag] at hrt
  rw [bicategoricalComp] at hrt
  have hbic : (BicategoricalCoherence.iso
      (f := cK' ≫ colimK' ≫ cK') (g := (cK' ≫ colimK') ≫ cK')).hom =
      eqToHom (Category.assoc cK' colimK' cK').symm := by
    change (Bicategory.associator cK' colimK' cK').inv = eqToHom _
    exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso cK' colimK' cK')
  rw [hbic] at hrt
  simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv] at hrt
  have htri_core : (cK' ◁ adjK'.unit) ≫ eqToHom (Category.assoc cK' colimK' cK').symm ≫
      (adjK'.counit ▷ cK') = eqToHom (by rw [Category.comp_id, Category.id_comp]) := by
    simpa only [eqToHom_trans] using hrt
  have htri_wr := congrArg (· ▷ (res ≫ colimK)) htri_core
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local] at htri_wr
  have hwr_counit : (adjK'.counit ▷ cK') ▷ (res ≫ colimK) =
      eqToHom (Category.assoc (cK' ≫ colimK') cK' (res ≫ colimK)) ≫
        eqToHom (by rw [← Category.assoc cK' res, hres]) ≫
        (adjK'.counit ▷ (cK ≫ colimK)) ≫
        eqToHom (by rw [← Category.assoc cK' res, hres]) ≫
        eqToHom (Category.assoc (𝟙 Q) cK' (res ≫ colimK)).symm := by
    have hnat := Bicategory.associator_naturality_left adjK'.counit cK' (res ≫ colimK)
    have hstep : (adjK'.counit ▷ cK') ▷ (res ≫ colimK) =
        eqToHom (Category.assoc (cK' ≫ colimK') cK' (res ≫ colimK)) ≫
          (adjK'.counit ▷ (cK' ≫ res ≫ colimK)) ≫
          eqToHom (Category.assoc (𝟙 Q) cK' (res ≫ colimK)).symm := by
      have h' := congrArg (fun x ↦ x ≫ (Bicategory.associator (𝟙 Q) cK' (res ≫ colimK)).inv) hnat
      simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    rw [hstep]
    have hshift : adjK'.counit ▷ (cK' ≫ res ≫ colimK) =
        eqToHom (by rw [← Category.assoc cK' res, hres]) ≫
          (adjK'.counit ▷ (cK ≫ colimK)) ≫
          eqToHom (by rw [← Category.assoc cK' res, hres]) := by
      have haux : ∀ {x y : Q ⟶ Q} (hxy : x = y),
          adjK'.counit ▷ x = eqToHom (by rw [hxy]) ≫ (adjK'.counit ▷ y) ≫
            eqToHom (by rw [hxy]) := by
        rintro x _ rfl; simp
      exact haux (show cK' ≫ res ≫ colimK = cK ≫ colimK by rw [← Category.assoc, hres])
    rw [hshift]
    simp only [Category.assoc]
  rw [hwr_counit] at htri_wr
  have hcancel : ((cK' ◁ adjK'.unit) ▷ (res ≫ colimK)) ≫
      eqToHom (by
        rw [Category.assoc cK' (colimK' ≫ cK') (res ≫ colimK),
          Category.assoc colimK' cK' (res ≫ colimK), ← Category.assoc cK' res, hres,
          ← Category.assoc cK' colimK' (cK ≫ colimK)]) ≫
      (adjK'.counit ▷ (cK ≫ colimK)) =
      eqToHom (by rw [Category.comp_id, ← Category.assoc cK' res, hres, Category.id_comp]) := by
    have h' := congrArg (fun x ↦ x ≫
      eqToHom (Category.assoc (𝟙 Q) cK' (res ≫ colimK)) ≫
      eqToHom (by rw [← Category.assoc cK' res, hres])) htri_wr
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h'
  have hfinal := congrArg (fun x ↦
    eqToHom (show cK' ≫ res ≫ colimK = (cK' ≫ 𝟙 _) ≫ res ≫ colimK by
      rw [Category.comp_id]) ≫ x ≫
    eqToHom (Category.id_comp (cK ≫ colimK)) ≫ adjK.counit) hcancel
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hfinal

set_option maxHeartbeats 400000 in
/-- The colimit mate triangle in `qcatCocomma c_{K'}`: composing the mate arrow
`a₁ = qcatCocommaFst c_{K'} ≫ g` with the adjoint arrow `a₂ = Ψ_{K'} ≫ qcatCommaArrow colimK'`
equals the restricted adjoint arrow `a₃ = qcatCocommaConstantRes f Q ≫ Ψ_K ≫ qcatCommaArrow colimK`. -/
private lemma colimitMate_cocomma_triangle
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {colimK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {colimK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction colimK
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (adjK' : Bicategory.Adjunction colimK'
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (g : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ qcatArrow Q)
    (hg_dom : g ≫ qcatArrowDom Q = functorQCatRestriction f Q ≫ colimK)
    (hg_cod : g ≫ qcatArrowCod Q = colimK')
    (hg_cell : eqToHom hg_dom.symm ≫ twoCellOfQCatArrow g ≫ eqToHom hg_cod =
      colimitMateTwoCell f Q adjK adjK')
    (ΨK : qcatCocomma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ⟶
      qcatComma colimK)
    (ΨK' : qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatComma colimK')
    (hdomK : (ΨK ≫ qcatCommaArrow colimK) ≫ qcatArrowDom Q =
      qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫ colimK)
    (hcodK : (ΨK ≫ qcatCommaArrow colimK) ≫ qcatArrowCod Q =
      qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (hRcodK : qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        constantDiagram K Q (canonicalFunctorQuasicategory K Q))
    (hcellK : eqToHom hdomK.symm ≫ twoCellOfQCatArrow (ΨK ≫ qcatCommaArrow colimK) ≫
        eqToHom hcodK =
      ((eqToHom (rfl : qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
            qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
            qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).symm ≫
          twoCellOfQCatArrow (qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q))) ≫
          eqToHom hRcodK) ▷ colimK) ≫
        (Bicategory.associator _ _ _).hom ≫
        (qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ◁ adjK.counit) ≫
        (Bicategory.rightUnitor (qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))).hom)
    (hdomK' : (ΨK' ≫ qcatCommaArrow colimK') ≫ qcatArrowDom Q =
      qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ colimK')
    (hcodK' : (ΨK' ≫ qcatCommaArrow colimK') ≫ qcatArrowCod Q =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hRcodK' : qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))
    (hcellK' : eqToHom hdomK'.symm ≫ twoCellOfQCatArrow (ΨK' ≫ qcatCommaArrow colimK') ≫
        eqToHom hcodK' =
      ((eqToHom (rfl : qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            qcatArrowDom (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).symm ≫
          twoCellOfQCatArrow (qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) ≫
          eqToHom hRcodK') ▷ colimK') ≫
        (Bicategory.associator _ _ _).hom ≫
        (qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ◁ adjK'.counit) ≫
        (Bicategory.rightUnitor (qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))).hom) :
    let a₁ := qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ g
    let a₂ := ΨK' ≫ qcatCommaArrow colimK'
    let a₃ := qcatCocommaConstantRes f Q ≫ ΨK ≫ qcatCommaArrow colimK
    ∃ (hmid : a₁ ≫ qcatArrowCod Q = a₂ ≫ qcatArrowDom Q)
      (hdom : a₁ ≫ qcatArrowDom Q = a₃ ≫ qcatArrowDom Q)
      (hcod : a₂ ≫ qcatArrowCod Q = a₃ ≫ qcatArrowCod Q),
      twoCellOfQCatArrow a₁ ≫ eqToHom hmid ≫ twoCellOfQCatArrow a₂ =
        eqToHom hdom ≫ twoCellOfQCatArrow a₃ ≫ eqToHom hcod.symm := by
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction f Q
  let a₁ := qcatCocommaFst cK' ≫ g
  let a₂ := ΨK' ≫ qcatCommaArrow colimK'
  let a₃ := qcatCocommaConstantRes f Q ≫ ΨK ≫ qcatCommaArrow colimK
  have hres_arrow : qcatCocommaConstantRes f Q ≫ qcatCocommaArrow cK =
      qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res :=
    qcatCocommaConstantRes_arrow f Q
  have hres_snd : qcatCocommaConstantRes f Q ≫ qcatCocommaSnd cK = qcatCocommaSnd cK' :=
    qcatCocommaConstantRes_snd f Q
  have hres_fst : qcatCocommaConstantRes f Q ≫ qcatCocommaFst cK = qcatCocommaFst cK' ≫ res :=
    qcatCocommaConstantRes_fst f Q
  have hmid : a₁ ≫ qcatArrowCod Q = a₂ ≫ qcatArrowDom Q := by
    dsimp only [a₁, a₂]
    rw [Category.assoc, hg_cod, hdomK']
  have hdom : a₁ ≫ qcatArrowDom Q = a₃ ≫ qcatArrowDom Q := by
    dsimp only [a₁, a₃]
    rw [Category.assoc, hg_dom, Category.assoc, hdomK, ← Category.assoc (qcatCocommaConstantRes f Q),
      hres_fst, Category.assoc]
  have hcod : a₂ ≫ qcatArrowCod Q = a₃ ≫ qcatArrowCod Q := by
    dsimp only [a₂, a₃]
    rw [hcodK', Category.assoc, hcodK, hres_snd]
  refine ⟨hmid, hdom, hcod, ?_⟩
  have ha₁ : twoCellOfQCatArrow a₁ =
      eqToHom (by rw [Category.assoc, hg_dom]) ≫
        (qcatCocommaFst cK' ◁ colimitMateTwoCell f Q adjK adjK') ≫
        eqToHom (by rw [Category.assoc, hg_cod]) := by
    dsimp only [a₁]
    rw [twoCellOfQCatArrow_comp_left (qcatCocommaFst cK') g]
    have h' := congrArg (fun x ↦ qcatCocommaFst cK' ◁ x) hg_cell
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local] at h'
    have h'' := congrArg (fun x ↦
      eqToHom (show (qcatCocommaFst cK' ≫ g) ≫ qcatArrowDom Q = qcatCocommaFst cK' ≫ res ≫ colimK by
        rw [Category.assoc, hg_dom]) ≫ x ≫
      eqToHom (show qcatCocommaFst cK' ≫ colimK' = (qcatCocommaFst cK' ≫ g) ≫ qcatArrowCod Q by
        rw [Category.assoc, hg_cod])) h'
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h''
  have ha₂ : twoCellOfQCatArrow a₂ =
      eqToHom hdomK' ≫
        ((eqToHom rfl ≫ twoCellOfQCatArrow (qcatCocommaArrow cK') ≫ eqToHom hRcodK') ▷ colimK') ≫
        (Bicategory.associator _ _ _).hom ≫
        (qcatCocommaSnd cK' ◁ adjK'.counit) ≫
        (Bicategory.rightUnitor (qcatCocommaSnd cK')).hom ≫
        eqToHom hcodK'.symm := by
    have h' := congrArg (fun x ↦ eqToHom hdomK' ≫ x ≫ eqToHom hcodK'.symm) hcellK'
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h'
  have ha₃_step : twoCellOfQCatArrow (qcatCocommaConstantRes f Q ≫ qcatCocommaArrow cK) =
      eqToHom (by rw [hres_arrow, Category.assoc, qcatArrowDom_naturality_local,
          ← Category.assoc]) ≫
        (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ≫
        eqToHom (by rw [hres_arrow, Category.assoc, Category.assoc,
          qcatArrowCod_naturality_local]) := by
    have h1 := twoCellOfQCatArrow_comp_right (qcatCocommaArrow cK') res
    have h2 : twoCellOfQCatArrow (qcatCocommaConstantRes f Q ≫ qcatCocommaArrow cK) =
        eqToHom (by rw [hres_arrow]) ≫
          twoCellOfQCatArrow
            (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
          eqToHom (by rw [hres_arrow]) := by
      have haux : ∀ {a b : qcatCocomma cK' ⟶ qcatArrow (functorQCat K Q (canonicalFunctorQuasicategory K Q))}
          (hab : a = b),
          twoCellOfQCatArrow a = eqToHom (by rw [hab]) ≫ twoCellOfQCatArrow b ≫ eqToHom (by rw [hab]) := by
        intro a b hab; subst hab; simp
      exact haux hres_arrow
    rw [h2]
    have h3 := congrArg (fun x ↦
      eqToHom (show (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
          qcatArrowDom _ = (qcatCocommaArrow cK' ≫ qcatArrowDom _) ≫ res by
        rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]) ≫ x ≫
      eqToHom (show (qcatCocommaArrow cK' ≫ qcatArrowCod _) ≫ res =
          (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
            qcatArrowCod _ by
        rw [Category.assoc, Category.assoc, qcatArrowCod_naturality_local])) h1
    have h4 : twoCellOfQCatArrow
        (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) =
        eqToHom (show (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
            qcatArrowDom _ = (qcatCocommaArrow cK' ≫ qcatArrowDom _) ≫ res by
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]) ≫
          (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ≫
          eqToHom (show (qcatCocommaArrow cK' ≫ qcatArrowCod _) ≫ res =
            (qcatCocommaArrow cK' ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) res) ≫
              qcatArrowCod _ by
          rw [Category.assoc, Category.assoc, qcatArrowCod_naturality_local]) := by
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h3
    rw [h4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have ha₃ : twoCellOfQCatArrow a₃ =
      eqToHom (by rw [Category.assoc, hdomK, ← Category.assoc, hres_fst]; rfl) ≫
        ((twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ▷ colimK) ≫
        eqToHom (by rw [hRcodK', Category.assoc, Category.assoc,
          ← Category.assoc cK' res, constantDiagram_comp_restriction]) ≫
        (qcatCocommaSnd cK' ◁ adjK.counit) ≫
        eqToHom (by rw [Category.comp_id, Category.assoc, hcodK, hres_snd]) := by
    dsimp only [a₃]
    rw [twoCellOfQCatArrow_comp_left (qcatCocommaConstantRes f Q) (ΨK ≫ qcatCommaArrow colimK)]
    have hcellK'1 := congrArg (fun x ↦ eqToHom hdomK ≫ x ≫ eqToHom hcodK.symm) hcellK
    have hcellK_iso : twoCellOfQCatArrow (ΨK ≫ qcatCommaArrow colimK) =
        eqToHom hdomK ≫
          ((eqToHom rfl ≫ twoCellOfQCatArrow (qcatCocommaArrow cK) ≫ eqToHom hRcodK) ▷ colimK) ≫
          (Bicategory.associator _ _ _).hom ≫
          (qcatCocommaSnd cK ◁ adjK.counit) ≫
          (Bicategory.rightUnitor (qcatCocommaSnd cK)).hom ≫
          eqToHom hcodK.symm := by
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hcellK'1
    rw [hcellK_iso]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local,
      Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
      Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, Category.assoc]
    have hwl1 : qcatCocommaConstantRes f Q ◁ (twoCellOfQCatArrow (qcatCocommaArrow cK) ▷ colimK) =
        eqToHom (Category.assoc _ _ _).symm ≫
          ((qcatCocommaConstantRes f Q ◁ twoCellOfQCatArrow (qcatCocommaArrow cK)) ▷ colimK) ≫
          eqToHom (Category.assoc _ _ _) := by
      have hnat := Bicategory.associator_naturality_middle
        (qcatCocommaConstantRes f Q) (twoCellOfQCatArrow (qcatCocommaArrow cK)) colimK
      have h' := (Iso.eq_inv_comp (Bicategory.associator _ _ _)).mpr hnat.symm
      simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc] using h'
    have hwl2 : qcatCocommaConstantRes f Q ◁ twoCellOfQCatArrow (qcatCocommaArrow cK) =
        eqToHom (Category.assoc _ _ _).symm ≫
          twoCellOfQCatArrow (qcatCocommaConstantRes f Q ≫ qcatCocommaArrow cK) ≫
          eqToHom (Category.assoc _ _ _) := by
      have h := twoCellOfQCatArrow_comp_left (qcatCocommaConstantRes f Q) (qcatCocommaArrow cK)
      have h' := congrArg (fun x ↦ eqToHom (Category.assoc _ _ _).symm ≫ x ≫
        eqToHom (Category.assoc _ _ _)) h.symm
      simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    have hwl3 : qcatCocommaConstantRes f Q ◁ (qcatCocommaSnd cK ◁ adjK.counit) =
        eqToHom (by rw [← Category.assoc, hres_snd]) ≫
          (qcatCocommaSnd cK' ◁ adjK.counit) ≫
          eqToHom (by rw [← Category.assoc, hres_snd]) := by
      have hnat := (Bicategory.associator_naturality_right
        (qcatCocommaConstantRes f Q) (qcatCocommaSnd cK) adjK.counit).symm
      have h1 : qcatCocommaConstantRes f Q ◁ (qcatCocommaSnd cK ◁ adjK.counit) =
          eqToHom (Category.assoc _ _ _).symm ≫
            ((qcatCocommaConstantRes f Q ≫ qcatCocommaSnd cK) ◁ adjK.counit) ≫
            eqToHom (Category.assoc _ _ _) := by
        have h' := congrArg (fun x ↦ (Bicategory.associator _ _ _).inv ≫ x) hnat
        simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
          Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] using h'
      rw [h1, whiskerLeft_eq_local hres_snd adjK.counit]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hwl1, hwl2, ha₃_step, hwl3]
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [ha₁, ha₂, ha₃]
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_local,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
  have hexch := Bicategory.whisker_exchange
    (twoCellOfQCatArrow (qcatCocommaArrow cK'))
    (colimitMateTwoCell f Q adjK adjK')
  have hmate_shift :
      (qcatCocommaFst cK' ◁ colimitMateTwoCell f Q adjK adjK') ≫
        (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ colimK') =
      eqToHom (by rw [Category.assoc]; rfl) ≫
        ((twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ▷ colimK) ≫
        eqToHom (by rw [hRcodK', Category.assoc, Category.assoc]) ≫
        (qcatCocommaSnd cK' ◁ (cK' ◁ colimitMateTwoCell f Q adjK adjK')) ≫
        eqToHom (by rw [hRcodK', Category.assoc]) := by
    have h1 : (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ (res ≫ colimK)) =
        eqToHom (Category.assoc _ res colimK).symm ≫
          ((twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ▷ colimK) ≫
          eqToHom (Category.assoc _ res colimK) := by
      have hnat := Bicategory.associator_naturality_left
        (twoCellOfQCatArrow (qcatCocommaArrow cK')) res colimK
      have h' := congrArg (fun x ↦ (Bicategory.associator _ _ _).inv ≫ x) hnat.symm
      simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    have h2 : (qcatCocommaArrow cK' ≫ qcatArrowCod _) ◁ colimitMateTwoCell f Q adjK adjK' =
        eqToHom (by rw [hRcodK', Category.assoc]) ≫
          (qcatCocommaSnd cK' ◁ (cK' ◁ colimitMateTwoCell f Q adjK adjK')) ≫
          eqToHom (by rw [hRcodK', Category.assoc]) := by
      rw [whiskerLeft_eq_local hRcodK' (colimitMateTwoCell f Q adjK adjK')]
      have hnat := Bicategory.associator_naturality_right
        (qcatCocommaSnd cK') cK' (colimitMateTwoCell f Q adjK adjK')
      have h1 := (Iso.eq_comp_inv (Bicategory.associator _ _ _)).mpr hnat
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc] at h1
      rw [h1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    change ((qcatCocommaArrow cK' ≫ qcatArrowDom _) ◁ colimitMateTwoCell f Q adjK adjK') ≫
      (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ colimK') = _
    rw [hexch, h1, h2]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have hmate_counit := congrArg (qcatCocommaSnd cK' ◁ ·)
    (cK_whisker_colimitMateTwoCell_comp_counit f Q adjK adjK')
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_local] at hmate_counit
  have hstep :
      (qcatCocommaFst cK' ◁ colimitMateTwoCell f Q adjK adjK') ≫
        eqToHom (rfl : qcatCocommaFst cK' ≫ colimK' =
          (qcatCocommaArrow cK' ≫ qcatArrowDom _) ≫ colimK') ≫
        (twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ colimK') ≫
        eqToHom (by rw [hRcodK', Category.assoc]) ≫
        (qcatCocommaSnd cK' ◁ adjK'.counit) =
      eqToHom (by rw [Category.assoc]; rfl) ≫
        ((twoCellOfQCatArrow (qcatCocommaArrow cK') ▷ res) ▷ colimK) ≫
        eqToHom (by rw [hRcodK', Category.assoc, Category.assoc,
          ← Category.assoc cK' res, constantDiagram_comp_restriction]) ≫
        (qcatCocommaSnd cK' ◁ adjK.counit) := by
    have hmid_refl : eqToHom (rfl :
        qcatCocommaFst cK' ≫ colimK' = (qcatCocommaArrow cK' ≫ qcatArrowDom _) ≫ colimK') = 𝟙 _ := rfl
    rw [hmid_refl, Category.id_comp, ← Category.assoc (qcatCocommaFst cK' ◁ _),
      hmate_shift]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hmc : (qcatCocommaSnd cK' ◁ (cK' ◁ colimitMateTwoCell f Q adjK adjK')) ≫
        (qcatCocommaSnd cK' ◁ adjK'.counit) =
        eqToHom (by rw [← Category.assoc cK' res,
          constantDiagram_comp_restriction]) ≫ (qcatCocommaSnd cK' ◁ adjK.counit) := hmate_counit
    rw [hmc]
    simp only [eqToHom_trans_assoc]
  have hfinal := congrArg (fun x ↦
    eqToHom (show a₁ ≫ qcatArrowDom Q = qcatCocommaFst cK' ≫ res ≫ colimK by
      rw [Category.assoc, hg_dom]) ≫ x ≫
    eqToHom (show qcatCocommaSnd cK' ≫ 𝟙 Q = a₂ ≫ qcatArrowCod Q by
      rw [Category.comp_id, hcodK'])) hstep
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hfinal

/-- Simplicial square-to-triangle map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(t₁, t₂)` to
`if t₂ = 1 then 2 else if t₁ = 0 then 0 else 1`. -/
private def sqToTriColimit : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) where
  app m := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      { toFun := fun a ↦
          if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 then 2
          else if (SSet.stdSimplex.objEquiv p.1).toOrderHom a = 0 then 0
          else 1
        monotone' := by
          intro a b hab
          have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          by_cases h2a : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1
          · have h2b : (SSet.stdSimplex.objEquiv p.2).toOrderHom b = 1 :=
              le_antisymm (Fin.le_last _) (h2a ▸ h2)
            simp [h2a, h2b]
          · by_cases h2b : (SSet.stdSimplex.objEquiv p.2).toOrderHom b = 1
            · simp only [h2a, h2b, ↓reduceIte]
              split_ifs <;> decide
            · simp only [h2a, h2b, ↓reduceIte]
              by_cases h1a : (SSet.stdSimplex.objEquiv p.1).toOrderHom a = 0
              · simp only [h1a, ↓reduceIte]
                split_ifs <;> decide
              · have h1b : (SSet.stdSimplex.objEquiv p.1).toOrderHom b ≠ 0 := by
                  intro h0
                  exact h1a (le_antisymm (h0 ▸ h1) (Fin.zero_le _))
                simp [h1a, h1b] })
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
    rfl

private lemma sqToTriColimit_zero_right :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      sqToTriColimit.{u} = SSet.stdSimplex.δ (2 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (0 : Fin 2) = 1 then (2 : Fin 3)
    else if (SSet.stdSimplex.objEquiv x).toOrderHom a = 0 then 0 else 1) =
    Fin.succAbove (2 : Fin 3) ((SSet.stdSimplex.objEquiv x).toOrderHom a)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = v
  fin_cases v <;> rfl

private lemma sqToTriColimit_one_right :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      sqToTriColimit.{u} =
    CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ stdSimplexTerminalVertex.{u} 2 := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (1 : Fin 2) = 1 then (2 : Fin 3)
    else if (SSet.stdSimplex.objEquiv x).toOrderHom a = 0 then 0 else 1) = (2 : Fin 3)
  rfl

private lemma sqToTriColimit_zero_left :
    (λ_ (Δ[1] : SSet.{u})).inv ≫
      (EnrichedMappingCylinder.standardIntervalZero ▷ (Δ[1] : SSet.{u})) ≫
      sqToTriColimit.{u} = SSet.stdSimplex.δ (1 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv x).toOrderHom a = 1 then (2 : Fin 3)
    else if (0 : Fin 2) = 0 then 0 else 1) =
    Fin.succAbove (1 : Fin 3) ((SSet.stdSimplex.objEquiv x).toOrderHom a)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = v
  fin_cases v <;> rfl

private lemma sqToTriColimit_one_left :
    (λ_ (Δ[1] : SSet.{u})).inv ≫
      (EnrichedMappingCylinder.standardIntervalOne ▷ (Δ[1] : SSet.{u})) ≫
      sqToTriColimit.{u} = SSet.stdSimplex.δ (0 : Fin 3) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  change (if (SSet.stdSimplex.objEquiv x).toOrderHom a = 1 then (2 : Fin 3)
    else if (1 : Fin 2) = 0 then 0 else 1) =
    Fin.succAbove (0 : Fin 3) ((SSet.stdSimplex.objEquiv x).toOrderHom a)
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = v
  fin_cases v <;> rfl

/-- Core mate-pullback equivalence for colimits: for any `f : K ⟶ K'` and colimit adjunctions
`adjK : colimK ⊣ c_K`, `adjK' : colimK' ⊣ c_{K'}`, together with their cocomma-comma equivalences
`ΨK`, `ΨK'`, there exist a mate functor `g : Fun(K', Q) ⟶ Fun(Δ[1], Q)` and a map
`ψ : qcatCocomma c_{K'} ⟶ qcatCocomma c_{Δ[1]}` inducing a bicategorical equivalence from
`qcatCocomma c_{K'}` to `Fun(K', Q) ×_{Fun(Δ[1], Q)} qcatCocomma c_{Δ[1]}` whose `eval0`-component
matches `qcatCocommaConstantRes f Q ≫ ΨK ≫ qcatCommaArrow colimK`. -/
private theorem qcatCocomma_to_delta1Pullback_equiv
    {K K' : SSet.{u}} (f : K ⟶ K') (Q : SSet.QCat.{u})
    {colimK : functorQCat K Q (canonicalFunctorQuasicategory K Q) ⟶ Q}
    {colimK' : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ Q}
    (adjK : Bicategory.Adjunction colimK
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (adjK' : Bicategory.Adjunction colimK'
      (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (ΨK : qcatCocomma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ⟶
      qcatComma colimK)
    (ΨK' : qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
      qcatComma colimK')
    (hΨK'_eq : IsBicategoricalEquivalence ΨK')
    (hΨK'_fst : ΨK' ≫ qcatCommaFst colimK' =
      qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (_hΨK'_snd : ΨK' ≫ qcatCommaSnd colimK' =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hdomK : (ΨK ≫ qcatCommaArrow colimK) ≫ qcatArrowDom Q =
      qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫ colimK)
    (hcodK : (ΨK ≫ qcatCommaArrow colimK) ≫ qcatArrowCod Q =
      qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))
    (hRcodK : qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
      qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        constantDiagram K Q (canonicalFunctorQuasicategory K Q))
    (hcellK : eqToHom hdomK.symm ≫ twoCellOfQCatArrow (ΨK ≫ qcatCommaArrow colimK) ≫
        eqToHom hcodK =
      ((eqToHom (rfl : qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
            qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
            qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).symm ≫
          twoCellOfQCatArrow (qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q))) ≫
          eqToHom hRcodK) ▷ colimK) ≫
        (Bicategory.associator _ _ _).hom ≫
        (qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ◁ adjK.counit) ≫
        (Bicategory.rightUnitor (qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)))).hom)
    (hdomK' : (ΨK' ≫ qcatCommaArrow colimK') ≫ qcatArrowDom Q =
      qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ colimK')
    (hcodK' : (ΨK' ≫ qcatCommaArrow colimK') ≫ qcatArrowCod Q =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))
    (hRcodK' : qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
        constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))
    (hcellK' : eqToHom hdomK'.symm ≫ twoCellOfQCatArrow (ΨK' ≫ qcatCommaArrow colimK') ≫
        eqToHom hcodK' =
      ((eqToHom (rfl : qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫
            qcatArrowDom (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).symm ≫
          twoCellOfQCatArrow (qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))) ≫
          eqToHom hRcodK') ▷ colimK') ≫
        (Bicategory.associator _ _ _).hom ≫
        (qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ◁ adjK'.counit) ≫
        (Bicategory.rightUnitor (qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)))).hom) :
    ∃ (g : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶ qcatArrow Q)
      (ψ : qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
        qcatCocomma (constantDiagram (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))),
      g ≫ qcatArrowDom Q = functorQCatRestriction f Q ≫ colimK ∧
      g ≫ qcatArrowCod Q = colimK' ∧
      ψ ≫ qcatCocommaSnd (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
        qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ∧
      ∃ (hψ_fst : ψ ≫ qcatCocommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
        qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ g),
      ψ ≫ qcatCocommaArrow (constantDiagram (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q) =
        qcatCocommaConstantRes f Q ≫ ΨK ≫ qcatCommaArrow colimK ∧
      (∀ (P : SSet.{u}) [SSet.Quasicategory P]
        (fstP : P ⟶ (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj)
        (sndP : P ⟶ (qcatCocomma (constantDiagram (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).obj)
        (hpbP : IsPullback fstP sndP g.hom
          (qcatCocommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom),
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (hpbP.lift (qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).hom
              ψ.hom (by
                change (qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ≫ g).hom =
                  (ψ ≫ qcatCocommaFst (constantDiagram (Δ[1] : SSet.{u}) Q
                    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom
                exact congrArg (fun k ↦ k.hom) hψ_fst.symm)) :
            qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) ⟶
              ⟨P, inferInstance⟩)) := by
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let Z := qcatCocomma cK'
  obtain ⟨g, hg_dom, hg_cod, hg_cell⟩ :=
    exists_qcatArrow_of_twoCell (colimitMateTwoCell f Q adjK adjK')
  obtain ⟨hmid, hdom, hcod, htri⟩ :=
    colimitMate_cocomma_triangle f Q adjK adjK' g hg_dom hg_cod hg_cell
      ΨK ΨK' hdomK hcodK hRcodK hcellK hdomK' hcodK' hRcodK' hcellK'
  let a₁ : Z ⟶ qcatArrow Q := qcatCocommaFst cK' ≫ g
  let a₂ : Z ⟶ qcatArrow Q := ΨK' ≫ qcatCommaArrow colimK'
  let a₃ : Z ⟶ qcatArrow Q := qcatCocommaConstantRes f Q ≫ ΨK ≫ qcatCommaArrow colimK
  obtain ⟨σ, hσ2, hσ0, hσ1⟩ := exists_twoSimplex_of_twoCell_comp a₁ a₂ a₃ hmid hdom hcod htri
  let σ_map : Z.obj ⊗ (Δ[2] : SSet.{u}) ⟶ Q.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)
  have hσ_face : ∀ (k : Fin 3) (a : Z ⟶ qcatArrow Q),
      ((ihom Z.obj).obj Q.obj).δ k σ = qcatArrowToEdgeSimplex a →
      (Z.obj ◁ SSet.stdSimplex.δ k) ≫ σ_map =
        (β_ Z.obj (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry a.hom := by
    intro k a hk
    dsimp only [σ_map]
    rw [← MonoidalClosed.uncurry_natural_left]
    have hd : SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm (((ihom Z.obj).obj Q.obj).δ k σ) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    rw [hd, hk]
    dsimp only [qcatArrowToEdgeSimplex]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  let arr_hom : Z.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    MonoidalClosed.curry (MonoidalClosed.curry
      ((α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) Z.obj).inv ≫
        (β_ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) Z.obj).hom ≫
        (Z.obj ◁ sqToTriColimit) ≫ σ_map))
  let arr : Z ⟶ qcatArrow (functorQCat (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) :=
    ObjectProperty.homMk arr_hom
  have harr_eval : ∀ (U : SimplexCategoryᵒᵖ) (t₁ : (Δ[1] : SSet.{u}).obj U)
      (t₂ : (Δ[1] : SSet.{u}).obj U) (z : Z.obj.obj U),
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry arr.hom)).app U (t₁, (t₂, z)) =
        σ_map.app U (z, sqToTriColimit.app U (t₁, t₂)) := by
    intro U t₁ t₂ z
    change (MonoidalClosed.uncurry (MonoidalClosed.uncurry arr_hom)).app U (t₁, (t₂, z)) = _
    dsimp only [arr_hom]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  have harr_dom : arr ≫ qcatArrowDom (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) = a₁ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ qcatArrowDom (functorQCat (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom).app U (t, z) =
        σ_map.app U (z, sqToTriColimit.app U (t, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit)) :=
      harr_eval U t (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) z
    have hsq : sqToTriColimit.app U (t, EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) =
        (SSet.stdSimplex.δ (2 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriColimit_zero_right) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 2 a₁ hσ2)) (z, t)
  have harr_cod : arr ≫ qcatArrowCod (functorQCat (Δ[1] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)) =
      qcatCocommaSnd cK' ≫ c1 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ qcatArrowCod (functorQCat (Δ[1] : SSet.{u}) Q
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q))).hom).app U (t, z) =
        σ_map.app U (z, sqToTriColimit.app U (t, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit)) :=
      harr_eval U t (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) z
    have hsq : sqToTriColimit.app U (t, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) =
        (SSet.stdSimplex.δ (0 : Fin 3)).app U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) := by
      have h1 := congrFun (congrArg (fun k ↦ k.app U) sqToTriColimit_one_right) t
      change sqToTriColimit.app U (t, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) =
        (stdSimplexTerminalVertex.{u} 2).app U PUnit.unit at h1
      rw [h1]
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rfl
    rw [hL, hsq]
    have hf := congrFun (congrArg (fun k ↦ k.app U) (hσ_face 0 a₂ hσ0))
      (z, EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit)
    change σ_map.app U (z, (SSet.stdSimplex.δ (0 : Fin 3)).app U
        (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit)) =
      (MonoidalClosed.uncurry a₂.hom).app U
        (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, z) at hf
    rw [hf]
    have hL' : (MonoidalClosed.uncurry a₂.hom).app U
        (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, z) =
        (a₂ ≫ qcatArrowCod Q).hom.app U z := rfl
    have hR' : (MonoidalClosed.uncurry (qcatCocommaSnd cK' ≫ c1).hom).app U (t, z) =
        (qcatCocommaSnd cK').hom.app U z := by
      change (MonoidalClosed.uncurry ((qcatCocommaSnd cK').hom ≫ c1.hom)).app U (t, z) = _
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [c1, constantDiagram]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    rw [hL', hR']
    exact congrFun (congrArg (fun k ↦ k.hom.app U) hcodK') z
  have harr_post_dom : arr ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q) = a₃ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom).app U (t, z) =
        σ_map.app U (z, sqToTriColimit.app U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, t)) :=
      harr_eval U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit) t z
    have hsq : sqToTriColimit.app U (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, t) =
        (SSet.stdSimplex.δ (1 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriColimit_zero_left) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 1 a₃ hσ1)) (z, t)
  have harr_post_cod : arr ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q) = a₂ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
    have hL : (MonoidalClosed.uncurry
        (arr ≫ MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowCod Q)).hom).app U (t, z) =
        σ_map.app U (z, sqToTriColimit.app U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, t)) :=
      harr_eval U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit) t z
    have hsq : sqToTriColimit.app U (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, t) =
        (SSet.stdSimplex.δ (0 : Fin 3)).app U t :=
      congrFun (congrArg (fun k ↦ k.app U) sqToTriColimit_one_left) t
    rw [hL, hsq]
    exact congrFun (congrArg (fun k ↦ k.app U) (hσ_face 0 a₂ hσ0)) (z, t)
  let ψ : Z ⟶ qcatCocomma c1 :=
    ObjectProperty.homMk (Limits.pullback.lift arr.hom (qcatCocommaSnd cK').hom
      (congrArg (fun k ↦ k.hom) harr_cod))
  have hψ_arr : ψ ≫ qcatCocommaArrow c1 = arr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ qcatCocommaSnd c1 = qcatCocommaSnd cK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hψ_fst : ψ ≫ qcatCocommaFst c1 = qcatCocommaFst cK' ≫ g := by
    dsimp only [qcatCocommaFst]
    rw [← Category.assoc, hψ_arr, harr_dom]
    rfl
  have hψ_dom : ψ ≫ qcatCocommaArrow c1 ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q) = a₃ := by
    rw [← Category.assoc, hψ_arr, harr_post_dom]
  have hψ_eval1 : ψ ≫ qcatCocommaDelta1Eval1 Q =
      ΨK' ≫ ObjectProperty.homMk (Limits.pullback.lift
        ((qcatCommaFst colimK' ≫ g).hom) (qcatCommaArrow colimK').hom (by
          change (qcatCommaFst colimK' ≫ g ≫ qcatArrowCod Q).hom =
            (qcatCommaArrow colimK' ≫ qcatArrowDom Q).hom
          rw [hg_cod]
          exact Limits.pullback.condition)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply Limits.pullback.hom_ext
    · change (ψ ≫ qcatCocommaDelta1Eval1 Q ≫ qcatCommaFst (qcatArrowCod Q)).hom = _
      rw [qcatCocommaDelta1Eval1_fst, hψ_fst]
      change (qcatCocommaFst cK' ≫ g).hom = ΨK'.hom ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
      rw [Limits.pullback.lift_fst]
      change (qcatCocommaFst cK' ≫ g).hom = ((ΨK' ≫ qcatCommaFst colimK') ≫ g).hom
      rw [hΨK'_fst]
    · change (ψ ≫ qcatCocommaDelta1Eval1 Q ≫ qcatCommaArrow (qcatArrowCod Q)).hom = _
      rw [qcatCocommaDelta1Eval1_arrow, ← Category.assoc, hψ_arr, harr_post_cod]
      change (ΨK' ≫ qcatCommaArrow colimK').hom = ΨK'.hom ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
      rw [Limits.pullback.lift_snd]
      rfl
  refine ⟨g, ψ, hg_dom, hg_cod, hψ_snd, hψ_fst, hψ_dom, ?_⟩
  intro P _ fstP sndP hpbP
  let gCommaMap : qcatComma colimK' ⟶ qcatComma (qcatArrowCod Q) :=
    ObjectProperty.homMk (Limits.pullback.lift
      ((qcatCommaFst colimK' ≫ g).hom) (qcatCommaArrow colimK').hom (by
        change (qcatCommaFst colimK' ≫ g ≫ qcatArrowCod Q).hom =
          (qcatCommaArrow colimK' ≫ qcatArrowDom Q).hom
        rw [hg_cod]
        exact Limits.pullback.condition))
  have hpbComma : IsPullback (qcatCommaFst colimK').hom gCommaMap.hom
      g.hom (qcatCommaFst (qcatArrowCod Q)).hom := by
    have hcomm : (qcatCommaFst colimK').hom ≫ g.hom =
        gCommaMap.hom ≫ (qcatCommaFst (qcatArrowCod Q)).hom :=
      (Limits.pullback.lift_fst _ _ _).symm
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ Limits.pullback.lift s.fst (s.snd ≫ (qcatCommaArrow (qcatArrowCod Q)).hom) (by
        have hcond : (qcatCommaFst (qcatArrowCod Q)).hom ≫ (qcatArrowCod Q).hom =
            (qcatCommaArrow (qcatArrowCod Q)).hom ≫ (qcatArrowDom Q).hom :=
          Limits.pullback.condition
        rw [Category.assoc, ← hcond, ← Category.assoc, ← s.condition, Category.assoc]
        exact congrArg (s.fst ≫ ·) (congrArg (fun k ↦ k.hom) hg_cod.symm)))
      (fun s ↦ Limits.pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _ = _
          rw [Category.assoc, Limits.pullback.lift_fst]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ g.hom = _
          rw [← Category.assoc, Limits.pullback.lift_fst]
          exact s.condition
        · change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.snd _ _ = _
          rw [Category.assoc, Limits.pullback.lift_snd]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd]; rfl)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]; exact hm1
        · rw [Limits.pullback.lift_snd, ← hm2, Category.assoc]
          change _ = m ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
          rw [Limits.pullback.lift_snd]; rfl))
  have : SSet.Quasicategory (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj :=
    (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).property
  have : SSet.Quasicategory (qcatCocomma c1).obj := (qcatCocomma c1).property
  have : SSet.Quasicategory (qcatComma (qcatArrowCod Q)).obj := (qcatComma (qcatArrowCod Q)).property
  have : SSet.Quasicategory (qcatArrow Q).obj := (qcatArrow Q).property
  have hEvalEq := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpbP hpbComma
    (qcatIsofibration_qcatCocommaFst c1) (qcatIsofibration_qcatCommaFst (qcatArrowCod Q))
    (qcatCocommaDelta1Eval1 Q).hom
    (congrArg (fun k ↦ k.hom) (qcatCocommaDelta1Eval1_fst Q))
    (isBicategoricalEquivalence_qcatCocommaDelta1Eval1 Q)
  have hfg : (ObjectProperty.homMk
        (hpbP.lift (qcatCocommaFst cK').hom ψ.hom (congrArg (fun k ↦ k.hom) hψ_fst.symm)) :
        Z ⟶ ⟨P, inferInstance⟩) ≫
      ObjectProperty.homMk
        (hpbComma.lift fstP (sndP ≫ (qcatCocommaDelta1Eval1 Q).hom) (by
          have heval1_fst : (qcatCocommaDelta1Eval1 Q).hom ≫ (qcatCommaFst (qcatArrowCod Q)).hom =
              (qcatCocommaFst c1).hom :=
            congrArg (fun k ↦ k.hom) (qcatCocommaDelta1Eval1_fst Q)
          rw [Category.assoc, heval1_fst]
          exact hpbP.w)) = ΨK' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpbComma.hom_ext
    · change (hpbP.lift _ _ _ ≫ hpbComma.lift _ _ _) ≫ (qcatCommaFst colimK').hom = _
      rw [Category.assoc (hpbP.lift _ _ _), hpbComma.lift_fst, hpbP.lift_fst]
      exact congrArg (fun k ↦ k.hom) hΨK'_fst.symm
    · change (hpbP.lift _ _ _ ≫ hpbComma.lift _ _ _) ≫ gCommaMap.hom = _
      rw [Category.assoc (hpbP.lift _ _ _), hpbComma.lift_snd,
        ← Category.assoc (hpbP.lift _ _ _), hpbP.lift_snd]
      exact congrArg (fun k ↦ k.hom) hψ_eval1
  exact IsBicategoricalEquivalence.of_comp_right hEvalEq (hfg.symm ▸ hΨK'_eq)

/-- The natural map `qcatCocomma c_{Δ[1]} ⟶ qcatComma (qcatArrowDom Q)` evaluating the arrow
component at vertex `0` (`qcatArrowDom Q`) is a `QCatIsofibration`. -/
private theorem qcatIsofibration_qcatCocommaDelta1_eval0 (Q : SSet.QCat.{u}) :
    let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
    QCatIsofibration
      (Limits.pullback.lift
        (qcatCocommaFst c1).hom
        (qcatCocommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom (by
          change (qcatCocommaFst c1 ≫ qcatArrowDom Q).hom =
            ((qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
              qcatArrowDom Q).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          rfl) :
        (qcatCocomma c1).obj ⟶ (qcatComma (qcatArrowDom Q)).obj) := by
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
  let d1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
  have : Mono d1 := by
    let e : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      (CartesianMonoidalCategory.isTerminalTensorUnit).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    have hm : Mono (e.hom ≫ d1) := mono_of_domain_unit_local (e.hom ≫ d1)
    rw [← Category.id_comp d1, ← e.inv_hom_id, Category.assoc]
    exact mono_comp e.inv (e.hom ≫ d1)
  let e0 := functorQCatDelta0Iso Q
  have hres_e0 : functorQCatRestriction d1 Q ≫ e0.hom = qcatArrowDom Q :=
    functorQCatRestriction_delta1_comp_delta0Iso Q
  have hc0_e0 : c0 ≫ e0.hom = 𝟙 Q := constantDiagram_delta0_comp_delta0Iso Q
  have hres_eq : functorQCatRestriction d1 Q = qcatArrowDom Q ≫ e0.inv := by
    rw [← hres_e0, Category.assoc, e0.hom_inv_id, Category.comp_id]
  have hc0_eq : c0 = e0.inv := by
    rw [← Category.comp_id c0, ← e0.hom_inv_id, ← Category.assoc, hc0_e0, Category.id_comp]
  have hbase := qcatIsofibration_qcatCocommaConstantRes_fst d1 Q
  let pb0 := Limits.pullback (functorQCatRestriction d1 Q).hom (qcatCocommaFst c0).hom
  let p_fst : pb0 ⟶ (functorQCat (Δ[1] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)).obj :=
    Limits.pullback.fst _ _
  let p_snd : pb0 ⟶ (qcatCocomma c0).obj := Limits.pullback.snd _ _
  let iso_hom : pb0 ⟶ (qcatComma (qcatArrowDom Q)).obj :=
    Limits.pullback.lift
      p_fst
      (p_snd ≫ (qcatCocommaArrow c0 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom) (by
        rw [Category.assoc]
        have h1 : (qcatCocommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (qcatArrowDom Q).hom = (qcatCocommaFst c0).hom ≫ e0.hom.hom := by
          change ((qcatCocommaArrow c0 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom) ≫
            qcatArrowDom Q).hom = (qcatCocommaFst c0 ≫ e0.hom).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc]
        have hcond : p_fst ≫ (functorQCatRestriction d1 Q).hom = p_snd ≫ (qcatCocommaFst c0).hom :=
          Limits.pullback.condition
        rw [← hcond, Category.assoc]
        exact congrArg (p_fst ≫ ·) (congrArg (fun k ↦ k.hom) hres_e0.symm))
  let iso_inv : (qcatComma (qcatArrowDom Q)).obj ⟶ pb0 :=
    Limits.pullback.lift (qcatCommaFst (qcatArrowDom Q)).hom
      (Limits.pullback.lift
        (qcatCommaArrow (qcatArrowDom Q) ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom
        (qcatCommaSnd (qcatArrowDom Q)).hom (by
          change ((qcatCommaArrow (qcatArrowDom Q) ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv) ≫
              qcatArrowCod _).hom = (qcatCommaSnd (qcatArrowDom Q) ≫ c0).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc, hc0_eq]
          rfl)) (by
        change (qcatCommaFst (qcatArrowDom Q) ≫ functorQCatRestriction d1 Q).hom = _
        rw [hres_eq]
        change ((qcatCommaFst (qcatArrowDom Q)).hom ≫ (qcatArrowDom Q).hom) ≫ e0.inv.hom =
          (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom _).hom
        rw [Limits.pullback.lift_fst]
        have hcond : (qcatCommaFst (qcatArrowDom Q)).hom ≫ (qcatArrowDom Q).hom =
            (qcatCommaArrow (qcatArrowDom Q)).hom ≫ (qcatArrowDom Q).hom :=
          Limits.pullback.condition
        rw [hcond]
        change ((qcatCommaArrow (qcatArrowDom Q) ≫ qcatArrowDom Q) ≫ e0.inv).hom =
          ((qcatCommaArrow (qcatArrowDom Q) ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv) ≫
            qcatArrowDom _).hom
        rw [Category.assoc, Category.assoc, qcatArrowDom_naturality_local])
  have hiso_hom_inv : iso_hom ≫ iso_inv = 𝟙 pb0 := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst]
        change (iso_hom ≫ (qcatCommaArrow (qcatArrowDom Q)).hom) ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom = _
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ _ = _
        rw [Limits.pullback.lift_snd, Category.assoc]
        have h1 : (qcatCocommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.inv).hom =
            (qcatCocommaArrow c0).hom := by
          change (qcatCocommaArrow c0).hom ≫
              ((ihom (Δ[1] : SSet.{u})).map e0.hom.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.inv.hom) = _
          rw [← Functor.map_comp,
            show e0.hom.hom ≫ e0.inv.hom = 𝟙 _ from congrArg (fun k ↦ k.hom) e0.hom_inv_id,
            CategoryTheory.Functor.map_id]
          exact Category.comp_id (qcatCocommaArrow c0).hom
        rw [h1]; rfl
      · rw [Category.assoc, Limits.pullback.lift_snd]
        change (iso_hom ≫ (qcatCommaArrow (qcatArrowDom Q)).hom) ≫ (qcatArrowCod Q).hom = _
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod Q).hom = _
        rw [Limits.pullback.lift_snd, Category.assoc]
        have h1 : (qcatCocommaArrow c0 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom ≫
            (qcatArrowCod Q).hom = (qcatCocommaSnd c0).hom := by
          change ((qcatCocommaArrow c0 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom) ≫
            qcatArrowCod Q).hom = (qcatCocommaSnd c0).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          have hcod0 : qcatCocommaArrow c0 ≫ qcatArrowCod _ = qcatCocommaSnd c0 ≫ c0 := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            exact Limits.pullback.condition
          rw [hcod0, Category.assoc, hc0_e0, Category.comp_id]
        rw [h1]; rfl
  have hiso_inv_hom : iso_inv ≫ iso_hom = 𝟙 (qcatComma (qcatArrowDom Q)).obj := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      rw [← Category.assoc, Limits.pullback.lift_snd]
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom = _
      rw [Limits.pullback.lift_fst]
      change (qcatCommaArrow (qcatArrowDom Q)).hom ≫
          ((ihom (Δ[1] : SSet.{u})).map e0.inv.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.hom.hom) = _
      rw [← Functor.map_comp,
        show e0.inv.hom ≫ e0.hom.hom = 𝟙 _ from congrArg (fun k ↦ k.hom) e0.inv_hom_id,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id (qcatCommaArrow (qcatArrowDom Q)).hom
  let ePb : pb0 ≅ (qcatComma (qcatArrowDom Q)).obj :=
    { hom := iso_hom, inv := iso_inv, hom_inv_id := hiso_hom_inv, inv_hom_id := hiso_inv_hom }
  have hfac : Limits.pullback.lift (qcatCocommaFst c1).hom (qcatCocommaConstantRes d1 Q).hom
        (congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst d1 Q).symm) ≫ ePb.hom =
      Limits.pullback.lift
        (qcatCocommaFst c1).hom
        (qcatCocommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom
        (by
          change (qcatCocommaFst c1 ≫ qcatArrowDom Q).hom =
            ((qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
              qcatArrowDom Q).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          rfl) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd]
      change ((qcatCocommaConstantRes d1 Q ≫ qcatCocommaArrow c0) ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) e0.hom).hom = _
      rw [qcatCocommaConstantRes_arrow, Category.assoc]
      change (qcatCocommaArrow c1).hom ≫
          ((ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction d1 Q).hom ≫
            (ihom (Δ[1] : SSet.{u})).map e0.hom.hom) = _
      rw [← Functor.map_comp,
        show (functorQCatRestriction d1 Q).hom ≫ e0.hom.hom = (qcatArrowDom Q).hom from
          congrArg (fun k ↦ k.hom) hres_e0]
      rfl
  change QCatIsofibration (Limits.pullback.lift
    (qcatCocommaFst c1).hom
    (qcatCocommaArrow c1 ≫
      MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom _)
  rw [← hfac]
  exact qcatIsofibration_comp hbase (qcatIsofibration_of_iso ePb)

/-- **Mono-pushout colimit gluing from pushout-corner colimits**: any quasicategory `Q` that has
colimits indexed by `PushoutCornerShape` satisfies `HasMonoPushoutColimitGluing Q`. -/
theorem hasMonoPushoutColimitGluing_of_pushoutCornerColimits (Q : SSet.QCat.{u})
    (hPushout : HasColimitsOfShape PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) :
    HasMonoPushoutColimitGluing Q := by
  intro A B C D t l r b hpo hl hA hB hC
  let cA := constantDiagram A Q (canonicalFunctorQuasicategory A Q)
  let cB := constantDiagram B Q (canonicalFunctorQuasicategory B Q)
  let cC := constantDiagram C Q (canonicalFunctorQuasicategory C Q)
  let cD := constantDiagram D Q (canonicalFunctorQuasicategory D Q)
  let cP := constantDiagram PushoutCornerShape.{u} Q
    (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)
  let c1 := constantDiagram (Δ[1] : SSet.{u}) Q
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) Q)
  have : Bicategory.IsRightAdjoint cA := hA
  have : Bicategory.IsRightAdjoint cB := hB
  have : Bicategory.IsRightAdjoint cC := hC
  have : Bicategory.IsRightAdjoint cP := hPushout
  let adjA := Bicategory.Adjunction.ofIsRightAdjoint cA
  let adjB := Bicategory.Adjunction.ofIsRightAdjoint cB
  let adjC := Bicategory.Adjunction.ofIsRightAdjoint cC
  let adjP := Bicategory.Adjunction.ofIsRightAdjoint cP
  let colimA := Bicategory.leftAdjoint cA
  let colimB := Bicategory.leftAdjoint cB
  let colimC := Bicategory.leftAdjoint cC
  let colimP := Bicategory.leftAdjoint cP
  obtain ⟨ΨA, hΨA_eq, hΨA_fst, hΨA_snd, hdomA, hcodA, hRcodA, hcellA⟩ :=
    qcatAdjunction_to_cocommaCommaEquiv_with_cell adjA
  obtain ⟨ΨB, hΨB_eq, hΨB_fst, _hΨB_snd, hdomB, hcodB, hRcodB, hcellB⟩ :=
    qcatAdjunction_to_cocommaCommaEquiv_with_cell adjB
  obtain ⟨ΨC, hΨC_eq, hΨC_fst, _hΨC_snd, hdomC, hcodC, hRcodC, hcellC⟩ :=
    qcatAdjunction_to_cocommaCommaEquiv_with_cell adjC
  obtain ⟨ΨP, hΨP_eq, hΨP_fst, hΨP_snd, _hdomP, _hcodP, _hRcodP, _hcellP⟩ :=
    qcatAdjunction_to_cocommaCommaEquiv_with_cell adjP
  obtain ⟨gt, ψt, hgt_dom, _hgt_cod, hψt_snd, hψt_fst, hψt_dom, hΨt_eq⟩ :=
    qcatCocomma_to_delta1Pullback_equiv t Q adjA adjB ΨA ΨB hΨB_eq hΨB_fst _hΨB_snd
      hdomA hcodA hRcodA hcellA hdomB hcodB hRcodB hcellB
  obtain ⟨gl, ψl, hgl_dom, _hgl_cod, hψl_snd, hψl_fst, hψl_dom, hΨl_eq⟩ :=
    qcatCocomma_to_delta1Pullback_equiv l Q adjA adjC ΨA ΨC hΨC_eq hΨC_fst _hΨC_snd
      hdomA hcodA hRcodA hcellA hdomC hcodC hRcodC hcellC
  let res_t := functorQCatRestriction t Q
  let res_l := functorQCatRestriction l Q
  let res_r := functorQCatRestriction r Q
  let res_b := functorQCatRestriction b Q
  let res_left := functorQCatRestriction pushoutCornerLeftInclusion.{u} Q
  let res_right := functorQCatRestriction pushoutCornerRightInclusion.{u} Q
  let res_d1 := functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q
  have hpbD_fun : IsPullback res_r.hom res_b.hom res_t.hom res_l.hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback hpo.op).flip
  have hpbP_fun : IsPullback res_left.hom res_right.hom res_d1.hom res_d1.hom :=
    ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback pushoutCornerShape_isPushout.op).flip
  have hpbD_cocomma : IsPullback (qcatCocommaConstantRes r Q).hom (qcatCocommaConstantRes b Q).hom
      (qcatCocommaConstantRes t Q).hom (qcatCocommaConstantRes l Q).hom :=
    qcatCocommaConstantRes_isPullback hpo Q
  have hpbP_cocomma : IsPullback
      (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom
      (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q).hom
      (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom
      (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom :=
    qcatCocommaConstantRes_isPullback pushoutCornerShape_isPushout Q
  have hcompat_Γ : (res_r ≫ gt).hom ≫ res_d1.hom = (res_b ≫ gl).hom ≫ res_d1.hom := by
    change (res_r ≫ gt ≫ res_d1).hom = (res_b ≫ gl ≫ res_d1).hom
    have hres_d1 : res_d1 = qcatArrowDom Q ≫ (functorQCatDelta0Iso Q).inv := by
      rw [← functorQCatRestriction_delta1_comp_delta0Iso Q, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hres_d1, ← Category.assoc gt, hgt_dom, ← Category.assoc gl, hgl_dom,
      ← Category.assoc res_r, ← Category.assoc res_b, ← Category.assoc res_r, ← Category.assoc res_b]
    congr 1; congr 1; congr 1
    exact ObjectProperty.hom_ext SSet.Quasicategory hpbD_fun.w
  let Γ : functorQCat D Q (canonicalFunctorQuasicategory D Q) ⟶
      functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) :=
    ObjectProperty.homMk (hpbP_fun.lift (res_r ≫ gt).hom (res_b ≫ gl).hom hcompat_Γ)
  have hΓ_left : Γ ≫ res_left = res_r ≫ gt := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpbP_fun.lift_fst _ _ _
  have hΓ_right : Γ ≫ res_right = res_b ≫ gl := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpbP_fun.lift_snd _ _ _
  have : SSet.Quasicategory (functorQCat B Q (canonicalFunctorQuasicategory B Q)).obj :=
    (functorQCat B Q (canonicalFunctorQuasicategory B Q)).property
  have : SSet.Quasicategory (functorQCat C Q (canonicalFunctorQuasicategory C Q)).obj :=
    (functorQCat C Q (canonicalFunctorQuasicategory C Q)).property
  have : SSet.Quasicategory (functorQCat D Q (canonicalFunctorQuasicategory D Q)).obj :=
    (functorQCat D Q (canonicalFunctorQuasicategory D Q)).property
  have : SSet.Quasicategory (qcatCocomma c1).obj := (qcatCocomma c1).property
  have : SSet.Quasicategory (qcatCocomma cP).obj := (qcatCocomma cP).property
  have : SSet.Quasicategory (qcatCocomma cA).obj := (qcatCocomma cA).property
  have : SSet.Quasicategory (qcatCocomma cB).obj := (qcatCocomma cB).property
  have : SSet.Quasicategory (qcatCocomma cC).obj := (qcatCocomma cC).property
  have : SSet.Quasicategory (qcatCocomma cD).obj := (qcatCocomma cD).property
  have : SSet.Quasicategory (qcatComma colimA).obj := (qcatComma colimA).property
  have : SSet.Quasicategory (qcatComma colimP).obj := (qcatComma colimP).property
  let Pt := Limits.pullback gt.hom (qcatCocommaFst c1).hom
  let Pl := Limits.pullback gl.hom (qcatCocommaFst c1).hom
  let PD := Limits.pullback Γ.hom (qcatCocommaFst cP).hom
  have hpbPt : IsPullback (Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom)
      (Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) gt.hom (qcatCocommaFst c1).hom :=
    IsPullback.of_hasPullback _ _
  have hpbPl : IsPullback (Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom)
      (Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) gl.hom (qcatCocommaFst c1).hom :=
    IsPullback.of_hasPullback _ _
  have hpbPD_def : IsPullback (Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom)
      (Limits.pullback.snd Γ.hom (qcatCocommaFst cP).hom) Γ.hom (qcatCocommaFst cP).hom :=
    IsPullback.of_hasPullback _ _
  have : SSet.InnerFibration (Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom) :=
    (qcatIsofibration_of_isPullback hpbPt (qcatIsofibration_qcatCocommaFst c1)).innerFibration
  have : SSet.InnerFibration (Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom) :=
    (qcatIsofibration_of_isPullback hpbPl (qcatIsofibration_qcatCocommaFst c1)).innerFibration
  have : SSet.InnerFibration (Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom) :=
    (qcatIsofibration_of_isPullback hpbPD_def (qcatIsofibration_qcatCocommaFst cP)).innerFibration
  have : SSet.Quasicategory Pt :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom)
  have : SSet.Quasicategory Pl :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom)
  have : SSet.Quasicategory PD :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom)
  let ptToA : Pt ⟶ (qcatComma colimA).obj :=
    Limits.pullback.lift
      (Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom ≫ res_t.hom)
      (Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom ≫
        (qcatCocommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom)
      (by
        rw [Category.assoc, Category.assoc]
        have h1 : (qcatCocommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom ≫
            (qcatArrowDom Q).hom = (qcatCocommaFst c1).hom ≫ (qcatArrowDom Q).hom := by
          change ((qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
            qcatArrowDom Q).hom = (qcatCocommaFst c1 ≫ qcatArrowDom Q).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc (Limits.pullback.snd _ _), ← hpbPt.w, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgt_dom.symm))
  let plToA : Pl ⟶ (qcatComma colimA).obj :=
    Limits.pullback.lift
      (Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom ≫ res_l.hom)
      (Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom ≫
        (qcatCocommaArrow c1 ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom)
      (by
        rw [Category.assoc, Category.assoc]
        have h1 : (qcatCocommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom ≫
            (qcatArrowDom Q).hom = (qcatCocommaFst c1).hom ≫ (qcatArrowDom Q).hom := by
          change ((qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
            qcatArrowDom Q).hom = (qcatCocommaFst c1 ≫ qcatArrowDom Q).hom
          rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
          rfl
        rw [h1, ← Category.assoc (Limits.pullback.snd _ _), ← hpbPl.w, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgl_dom.symm))
  have hplToA_iso : QCatIsofibration plToA := by
    let mid := Limits.pullback res_l.hom (qcatCommaFst colimA).hom
    let p1 : Pl ⟶ mid := Limits.pullback.lift
      (Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom)
      plToA
      (by
        change Limits.pullback.fst _ _ ≫ res_l.hom =
          (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
        rw [Limits.pullback.lift_fst])
    let p2 : mid ⟶ (qcatComma colimA).obj := Limits.pullback.snd _ _
    have hfac : plToA = p1 ≫ p2 := (Limits.pullback.lift_snd _ _ _).symm
    have hp2 : QCatIsofibration p2 :=
      qcatIsofibration_of_isPullback
        (IsPullback.of_hasPullback res_l.hom (qcatCommaFst colimA).hom).flip
        (qcatIsofibration_functorQCatRestriction l Q)
    let eval0 : (qcatCocomma c1).obj ⟶ (qcatComma (qcatArrowDom Q)).obj := Limits.pullback.lift
      (qcatCocommaFst c1).hom
      (qcatCocommaArrow c1 ≫
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom (by
        change (qcatCocommaFst c1 ≫ qcatArrowDom Q).hom =
          ((qcatCocommaArrow c1 ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
            qcatArrowDom Q).hom
        rw [Category.assoc, qcatArrowDom_naturality_local, ← Category.assoc]
        rfl)
    have heval0 : QCatIsofibration eval0 := qcatIsofibration_qcatCocommaDelta1_eval0 Q
    let midToC : mid ⟶ (qcatComma (qcatArrowDom Q)).obj :=
      Limits.pullback.lift
        (Limits.pullback.fst res_l.hom (qcatCommaFst colimA).hom ≫ gl.hom)
        (Limits.pullback.snd res_l.hom (qcatCommaFst colimA).hom ≫ (qcatCommaArrow colimA).hom)
        (by
          rw [Category.assoc, Category.assoc]
          have hcond : (qcatCommaFst colimA).hom ≫ colimA.hom =
              (qcatCommaArrow colimA).hom ≫ (qcatArrowDom Q).hom := Limits.pullback.condition
          rw [← hcond, ← Category.assoc (Limits.pullback.snd _ _), ← Limits.pullback.condition,
            Category.assoc]
          exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hgl_dom))
    have hcomm_p1 : p1 ≫ midToC = Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom ≫ eval0 := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, Limits.pullback.lift_fst,
          Category.assoc, Limits.pullback.lift_fst]
        exact Limits.pullback.condition
      · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
        rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
    have hpb_p1 : IsPullback p1 (Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) midToC eval0 :=
      IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm_p1
        (fun s ↦ Limits.pullback.lift
          (s.fst ≫ Limits.pullback.fst res_l.hom (qcatCommaFst colimA).hom) s.snd (by
            have h := congrArg (· ≫ (qcatCommaFst (qcatArrowDom Q)).hom) s.condition
            have hmid_fst : midToC ≫ (qcatCommaFst (qcatArrowDom Q)).hom =
                Limits.pullback.fst res_l.hom (qcatCommaFst colimA).hom ≫ gl.hom :=
              Limits.pullback.lift_fst _ _ _
            have heval_fst : eval0 ≫ (qcatCommaFst (qcatArrowDom Q)).hom =
                (qcatCocommaFst c1).hom :=
              Limits.pullback.lift_fst _ _ _
            rw [Category.assoc, hmid_fst, Category.assoc, heval_fst, ← Category.assoc] at h
            exact h))
        (fun s ↦ by
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
          · rw [Category.assoc, Limits.pullback.lift_snd]
            apply Limits.pullback.hom_ext
            · rw [Category.assoc]
              have hpl_fst : plToA ≫ Limits.pullback.fst colimA.hom (qcatArrowDom Q).hom =
                  Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom ≫ res_l.hom :=
                Limits.pullback.lift_fst _ _ _
              rw [hpl_fst, ← Category.assoc, Limits.pullback.lift_fst, Category.assoc,
                Limits.pullback.condition, ← Category.assoc]
              rfl
            · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
                Limits.pullback.lift_snd]
              have h := congrArg (· ≫ (qcatCommaArrow (qcatArrowDom Q)).hom) s.condition
              have hmid_snd : midToC ≫ (qcatCommaArrow (qcatArrowDom Q)).hom =
                  Limits.pullback.snd res_l.hom (qcatCommaFst colimA).hom ≫
                    (qcatCommaArrow colimA).hom :=
                Limits.pullback.lift_snd _ _ _
              have heval_snd : eval0 ≫ (qcatCommaArrow (qcatArrowDom Q)).hom =
                  (qcatCocommaArrow c1 ≫
                    MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                      (qcatArrowDom Q)).hom :=
                Limits.pullback.lift_snd _ _ _
              rw [Category.assoc, hmid_snd, Category.assoc, heval_snd] at h
              exact h.symm)
        (fun s ↦ Limits.pullback.lift_snd _ _ _)
        (fun s k hk1 hk2 ↦ by
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst, ← hk1, Category.assoc, Limits.pullback.lift_fst]
          · rw [Limits.pullback.lift_snd]; exact hk2))
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_of_isPullback hpb_p1 heval0) hp2
  let pdToPt : PD ⟶ Pt := Limits.pullback.lift
    (Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom ≫ res_r.hom)
    (Limits.pullback.snd Γ.hom (qcatCocommaFst cP).hom ≫
      (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom)
    (by
      have hres_left_fst : (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom ≫
          (qcatCocommaFst c1).hom = (qcatCocommaFst cP).hom ≫ res_left.hom :=
        congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst pushoutCornerLeftInclusion.{u} Q)
      rw [Category.assoc, Category.assoc, hres_left_fst,
        ← Category.assoc (Limits.pullback.snd _ _), ← hpbPD_def.w, Category.assoc]
      exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hΓ_left.symm))
  let pdToPl : PD ⟶ Pl := Limits.pullback.lift
    (Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom ≫ res_b.hom)
    (Limits.pullback.snd Γ.hom (qcatCocommaFst cP).hom ≫
      (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q).hom)
    (by
      have hres_right_fst : (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q).hom ≫
          (qcatCocommaFst c1).hom = (qcatCocommaFst cP).hom ≫ res_right.hom :=
        congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst pushoutCornerRightInclusion.{u} Q)
      rw [Category.assoc, Category.assoc, hres_right_fst,
        ← Category.assoc (Limits.pullback.snd _ _), ← hpbPD_def.w, Category.assoc]
      exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun k ↦ k.hom) hΓ_right.symm))
  have hpdToPt_fst : pdToPt ≫ Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom =
      Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom ≫ res_r.hom :=
    Limits.pullback.lift_fst _ _ _
  have hpdToPt_snd : pdToPt ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom =
      Limits.pullback.snd Γ.hom (qcatCocommaFst cP).hom ≫
        (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom :=
    Limits.pullback.lift_snd _ _ _
  have hpdToPl_fst : pdToPl ≫ Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom =
      Limits.pullback.fst Γ.hom (qcatCocommaFst cP).hom ≫ res_b.hom :=
    Limits.pullback.lift_fst _ _ _
  have hpdToPl_snd : pdToPl ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom =
      Limits.pullback.snd Γ.hom (qcatCocommaFst cP).hom ≫
        (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q).hom :=
    Limits.pullback.lift_snd _ _ _
  have hpbPD : IsPullback pdToPt pdToPl ptToA plToA := by
    have hcomm : pdToPt ≫ ptToA = pdToPl ≫ plToA := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
          ← Category.assoc, hpdToPt_fst, ← Category.assoc, hpdToPl_fst,
          Category.assoc, Category.assoc]
        exact congrArg (Limits.pullback.fst _ _ ≫ ·) hpbD_fun.w
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
          ← Category.assoc, hpdToPt_snd, ← Category.assoc, hpdToPl_snd,
          Category.assoc, Category.assoc]
        congr 1
        have h1 : (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q ≫
              qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) =
            (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q ≫
              qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) := by
          rw [← Category.assoc, qcatCocommaConstantRes_arrow, ← Category.assoc,
            qcatCocommaConstantRes_arrow, Category.assoc, Category.assoc]
          exact congrArg (qcatCocommaArrow cP ≫ ·) (by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change (ihom (Δ[1] : SSet.{u})).map res_left.hom ≫
                (ihom (Δ[1] : SSet.{u})).map (qcatArrowDom Q).hom =
              (ihom (Δ[1] : SSet.{u})).map res_right.hom ≫
                (ihom (Δ[1] : SSet.{u})).map (qcatArrowDom Q).hom
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg ((ihom (Δ[1] : SSet.{u})).map ·) (by
              have hres : res_left ≫ qcatArrowDom Q = res_right ≫ qcatArrowDom Q := by
                rw [← functorQCatRestriction_delta1_comp_delta0Iso Q, ← Category.assoc,
                  ← Category.assoc]
                exact congrArg (· ≫ (functorQCatDelta0Iso Q).hom)
                  (ObjectProperty.hom_ext SSet.Quasicategory hpbP_fun.w)
              exact congrArg (fun k ↦ k.hom) hres))
        exact congrArg (fun k ↦ k.hom) h1
    have hliftD_cond : ∀ (s : PullbackCone ptToA plToA),
        (s.fst ≫ Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom) ≫ res_t.hom =
        (s.snd ≫ Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom) ≫ res_l.hom := fun s ↦ by
      have h := congrArg (· ≫ Limits.pullback.fst _ _) s.condition
      rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst] at h
      simpa only [Category.assoc] using h
    have hliftP_cond : ∀ (s : PullbackCone ptToA plToA),
        (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) ≫
          (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom =
        (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) ≫
          (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom := fun s ↦ by
      let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        change (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q ≫
              qcatCocommaArrow c0).hom =
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q ≫
              qcatCocommaArrow c0).hom
        rw [congrArg (fun k ↦ k.hom)
          (qcatCocommaConstantRes_arrow (SSet.stdSimplex.δ (1 : Fin 2)) Q)]
        change (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaArrow c1).hom ≫
              (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q)).hom =
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaArrow c1).hom ≫
              (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q)).hom
        have h := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
        rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd] at h
        have hres_eq : functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q =
            qcatArrowDom Q ≫ (functorQCatDelta0Iso Q).inv := by
          rw [← functorQCatRestriction_delta1_comp_delta0Iso Q, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        have hpost : (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
              (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q)).hom =
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom ≫
              (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (functorQCatDelta0Iso Q).inv).hom := by
          change (ihom (Δ[1] : SSet.{u})).map
              (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom =
            (ihom (Δ[1] : SSet.{u})).map (qcatArrowDom Q).hom ≫
              (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).inv.hom
          rw [← Functor.map_comp]
          exact congrArg ((ihom (Δ[1] : SSet.{u})).map ·) (congrArg (fun k ↦ k.hom) hres_eq)
        have h_exp : (qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (qcatArrowDom Q)).hom =
            (qcatCocommaArrow c1).hom ≫
              (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
                (qcatArrowDom Q)).hom := rfl
        have h' := congrArg (· ≫ (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u})
            (functorQCatDelta0Iso Q).inv).hom) h
        simpa only [h_exp, Category.assoc, hpost] using h'
      · rw [Category.assoc, Category.assoc]
        change (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q ≫
              qcatCocommaSnd c0).hom =
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaConstantRes (SSet.stdSimplex.δ (1 : Fin 2)) Q ≫
              qcatCocommaSnd c0).hom
        rw [congrArg (fun k ↦ k.hom)
          (qcatCocommaConstantRes_snd (SSet.stdSimplex.δ (1 : Fin 2)) Q)]
        change (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaSnd c1).hom =
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) ≫
            (qcatCocommaSnd c1).hom
        have h := congrArg (· ≫ Limits.pullback.snd _ _ ≫ (qcatArrowCod Q).hom) s.condition
        rw [Category.assoc s.fst, ← Category.assoc ptToA, Limits.pullback.lift_snd,
          Category.assoc s.snd, ← Category.assoc plToA, Limits.pullback.lift_snd] at h
        have hcod1 : (qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)).hom ≫
              (qcatArrowCod Q).hom = (qcatCocommaSnd c1).hom := by
          change ((qcatCocommaArrow c1 ≫
              MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) (qcatArrowDom Q)) ≫
            qcatArrowCod Q).hom = (qcatCocommaSnd c1).hom
          rw [Category.assoc, qcatArrowCod_naturality_local, ← Category.assoc]
          have hcod : qcatCocommaArrow c1 ≫ qcatArrowCod _ = qcatCocommaSnd c1 ≫ c1 := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            exact Limits.pullback.condition
          rw [hcod, Category.assoc, constantDiagram_delta1_comp_qcatArrowDom, Category.comp_id]
        simpa only [Category.assoc, hcod1] using h
    have hliftPD_cond : ∀ (s : PullbackCone ptToA plToA),
        hpbD_fun.lift (s.fst ≫ Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom)
          (s.snd ≫ Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom) (hliftD_cond s) ≫ Γ.hom =
        hpbP_cocomma.lift (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom)
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) (hliftP_cond s) ≫
          (qcatCocommaFst cP).hom := fun s ↦ by
      have hΓ_left_hom : Γ.hom ≫ res_left.hom = res_r.hom ≫ gt.hom :=
        congrArg (fun k ↦ k.hom) hΓ_left
      have hΓ_right_hom : Γ.hom ≫ res_right.hom = res_b.hom ≫ gl.hom :=
        congrArg (fun k ↦ k.hom) hΓ_right
      have hres_left_fst : (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom ≫
          (qcatCocommaFst c1).hom = (qcatCocommaFst cP).hom ≫ res_left.hom :=
        congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst pushoutCornerLeftInclusion.{u} Q)
      have hres_right_fst : (qcatCocommaConstantRes pushoutCornerRightInclusion.{u} Q).hom ≫
          (qcatCocommaFst c1).hom = (qcatCocommaFst cP).hom ≫ res_right.hom :=
        congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst pushoutCornerRightInclusion.{u} Q)
      apply hpbP_fun.hom_ext
      · rw [Category.assoc, hΓ_left_hom, ← Category.assoc, hpbD_fun.lift_fst,
          Category.assoc, Limits.pullback.condition, Category.assoc, ← hres_left_fst,
          ← Category.assoc (hpbP_cocomma.lift _ _ _), hpbP_cocomma.lift_fst, Category.assoc]
      · rw [Category.assoc, hΓ_right_hom, ← Category.assoc, hpbD_fun.lift_snd,
          Category.assoc, Limits.pullback.condition, Category.assoc, ← hres_right_fst,
          ← Category.assoc (hpbP_cocomma.lift _ _ _), hpbP_cocomma.lift_snd, Category.assoc]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ Limits.pullback.lift
        (hpbD_fun.lift (s.fst ≫ Limits.pullback.fst gt.hom (qcatCocommaFst c1).hom)
          (s.snd ≫ Limits.pullback.fst gl.hom (qcatCocommaFst c1).hom) (hliftD_cond s))
        (hpbP_cocomma.lift (s.fst ≫ Limits.pullback.snd gt.hom (qcatCocommaFst c1).hom)
          (s.snd ≫ Limits.pullback.snd gl.hom (qcatCocommaFst c1).hom) (hliftP_cond s))
        (hliftPD_cond s))
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, hpdToPt_fst, ← Category.assoc, Limits.pullback.lift_fst,
            hpbD_fun.lift_fst]
        · rw [Category.assoc, hpdToPt_snd, ← Category.assoc, Limits.pullback.lift_snd,
            hpbP_cocomma.lift_fst])
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, hpdToPl_fst, ← Category.assoc, Limits.pullback.lift_fst,
            hpbD_fun.lift_snd]
        · rw [Category.assoc, hpdToPl_snd, ← Category.assoc, Limits.pullback.lift_snd,
            hpbP_cocomma.lift_snd])
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          apply hpbD_fun.hom_ext
          · rw [hpbD_fun.lift_fst, ← hm1]; simp only [Category.assoc, hpdToPt_fst]
          · rw [hpbD_fun.lift_snd, ← hm2]; simp only [Category.assoc, hpdToPl_fst]
        · rw [Limits.pullback.lift_snd]
          apply hpbP_cocomma.hom_ext
          · rw [hpbP_cocomma.lift_fst, ← hm1]; simp only [Category.assoc, hpdToPt_snd]
          · rw [hpbP_cocomma.lift_snd, ← hm2]; simp only [Category.assoc, hpdToPl_snd]))
  let Ψt_hom : (qcatCocomma cB).obj ⟶ Pt :=
    hpbPt.lift (qcatCocommaFst cB).hom ψt.hom (congrArg (fun k ↦ k.hom) hψt_fst.symm)
  let Ψl_hom : (qcatCocomma cC).obj ⟶ Pl :=
    hpbPl.lift (qcatCocommaFst cC).hom ψl.hom (congrArg (fun k ↦ k.hom) hψl_fst.symm)
  have hΨt_comm : Ψt_hom ≫ ptToA = (qcatCocommaConstantRes t Q).hom ≫ ΨA.hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, hpbPt.lift_fst]
      change (qcatCocommaFst cB ≫ res_t).hom =
        (qcatCocommaConstantRes t Q ≫ ΨA ≫ qcatCommaFst colimA).hom
      rw [hΨA_fst, qcatCocommaConstantRes_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hpbPt.lift_snd]
      exact congrArg (fun k ↦ k.hom) hψt_dom
  have hΨl_comm : Ψl_hom ≫ plToA = (qcatCocommaConstantRes l Q).hom ≫ ΨA.hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, hpbPl.lift_fst]
      change (qcatCocommaFst cC ≫ res_l).hom =
        (qcatCocommaConstantRes l Q ≫ ΨA ≫ qcatCommaFst colimA).hom
      rw [hΨA_fst, qcatCocommaConstantRes_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hpbPl.lift_snd]
      exact congrArg (fun k ↦ k.hom) hψl_dom
  have hΨD_eq := isBicategoricalEquivalence_pullback_of_isofibrations
    hpbD_cocomma hpbPD
    (qcatIsofibration_qcatCocommaConstantRes l Q) hplToA_iso
    Ψt_hom Ψl_hom ΨA.hom hΨt_comm hΨl_comm
    (hΨt_eq Pt _ _ hpbPt) (hΨl_eq Pl _ _ hpbPl) hΨA_eq
  let commaPMap : qcatComma (Γ ≫ colimP) ⟶ qcatComma colimP :=
    ObjectProperty.homMk (Limits.pullback.lift
      ((qcatCommaFst (Γ ≫ colimP)).hom ≫ Γ.hom)
      (qcatCommaArrow (Γ ≫ colimP)).hom
      (by
        rw [Category.assoc]
        exact Limits.pullback.condition))
  have hpbCommaD : IsPullback (qcatCommaFst (Γ ≫ colimP)).hom commaPMap.hom
      Γ.hom (qcatCommaFst colimP).hom := by
    have hcomm : (qcatCommaFst (Γ ≫ colimP)).hom ≫ Γ.hom =
        commaPMap.hom ≫ (qcatCommaFst colimP).hom :=
      (Limits.pullback.lift_fst _ _ _).symm
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ Limits.pullback.lift s.fst (s.snd ≫ (qcatCommaArrow colimP).hom) (by
        have hcond : (qcatCommaFst colimP).hom ≫ colimP.hom =
            (qcatCommaArrow colimP).hom ≫ (qcatArrowDom Q).hom := Limits.pullback.condition
        rw [Category.assoc, ← hcond, ← Category.assoc, ← s.condition, Category.assoc]
        rfl))
      (fun s ↦ Limits.pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply Limits.pullback.hom_ext
        · change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _ = _
          rw [Category.assoc, Limits.pullback.lift_fst]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ Γ.hom = _
          rw [← Category.assoc, Limits.pullback.lift_fst]
          exact s.condition
        · change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.snd _ _ = _
          rw [Category.assoc, Limits.pullback.lift_snd]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd]; rfl)
      (fun s m hm1 hm2 ↦ by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]; exact hm1
        · rw [Limits.pullback.lift_snd, ← hm2, Category.assoc]
          change _ = m ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
          rw [Limits.pullback.lift_snd]; rfl))
  have : SSet.Quasicategory (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj :=
    (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).property
  have hEvalP_eq := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpbPD_def hpbCommaD
    (qcatIsofibration_qcatCocommaFst cP) (qcatIsofibration_qcatCommaFst colimP)
    ΨP.hom (congrArg (fun k ↦ k.hom) hΨP_fst) hΨP_eq
  have hΨD_compat : ((qcatCocommaConstantRes r Q).hom ≫ Ψt_hom) ≫ ptToA =
      ((qcatCocommaConstantRes b Q).hom ≫ Ψl_hom) ≫ plToA := by
    rw [Category.assoc, hΨt_comm, Category.assoc, hΨl_comm, ← Category.assoc,
      ← Category.assoc, hpbD_cocomma.w]
  let ΨD : qcatCocomma cD ⟶ ⟨PD, inferInstance⟩ :=
    ObjectProperty.homMk (hpbPD.lift
      ((qcatCocommaConstantRes r Q).hom ≫ Ψt_hom)
      ((qcatCocommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
  let evalPD : (⟨PD, inferInstance⟩ : SSet.QCat.{u}) ⟶ qcatComma (Γ ≫ colimP) :=
    ObjectProperty.homMk (hpbCommaD.lift
      (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ ΨP.hom) (by
        rw [Category.assoc]
        have hΨP_fst_hom : ΨP.hom ≫ (qcatCommaFst colimP).hom = (qcatCocommaFst cP).hom :=
          congrArg (fun k ↦ k.hom) hΨP_fst
        rw [hΨP_fst_hom]
        exact hpbPD_def.w))
  let ΦD : qcatCocomma cD ⟶ qcatComma (Γ ≫ colimP) := ΨD ≫ evalPD
  have hΦD_eq : IsBicategoricalEquivalence ΦD :=
    IsBicategoricalEquivalence.comp hΨD_eq hEvalP_eq
  have hΦD_fst : ΦD ≫ qcatCommaFst (Γ ≫ colimP) = qcatCocommaFst cD := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ΨD.hom ≫ evalPD.hom) ≫ (qcatCommaFst (Γ ≫ colimP)).hom = (qcatCocommaFst cD).hom
    rw [Category.assoc]
    change ΨD.hom ≫ (hpbCommaD.lift _ _ _ ≫ (qcatCommaFst (Γ ≫ colimP)).hom) = _
    rw [hpbCommaD.lift_fst]
    apply hpbD_fun.hom_ext
    · rw [Category.assoc]
      have h1 : ΨD.hom ≫ Limits.pullback.fst _ _ ≫ res_r.hom =
          (qcatCocommaConstantRes r Q).hom ≫ (qcatCocommaFst cB).hom := by
        have h := congrArg (· ≫ Limits.pullback.fst _ _) (hpbPD.lift_fst
          ((qcatCocommaConstantRes r Q).hom ≫ Ψt_hom)
          ((qcatCocommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
        rw [Category.assoc, hpdToPt_fst, Category.assoc, hpbPt.lift_fst] at h
        exact h
      rw [h1]
      exact congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst r Q)
    · rw [Category.assoc]
      have h1 : ΨD.hom ≫ Limits.pullback.fst _ _ ≫ res_b.hom =
          (qcatCocommaConstantRes b Q).hom ≫ (qcatCocommaFst cC).hom := by
        have h := congrArg (· ≫ Limits.pullback.fst _ _) (hpbPD.lift_snd
          ((qcatCocommaConstantRes r Q).hom ≫ Ψt_hom)
          ((qcatCocommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
        rw [Category.assoc, hpdToPl_fst, Category.assoc, hpbPl.lift_fst] at h
        exact h
      rw [h1]
      exact congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_fst b Q)
  have hΦD_snd : ΦD ≫ qcatCommaSnd (Γ ≫ colimP) = qcatCocommaSnd cD := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ΨD.hom ≫ evalPD.hom) ≫ (qcatCommaSnd (Γ ≫ colimP)).hom = (qcatCocommaSnd cD).hom
    have hsnd_map : commaPMap.hom ≫ (qcatCommaSnd colimP).hom = (qcatCommaSnd (Γ ≫ colimP)).hom := by
      change commaPMap.hom ≫ (qcatCommaArrow colimP).hom ≫ (qcatArrowCod Q).hom =
        (qcatCommaArrow (Γ ≫ colimP)).hom ≫ (qcatArrowCod Q).hom
      rw [← Category.assoc]
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod Q).hom = _
      rw [Limits.pullback.lift_snd]
    rw [← hsnd_map, ← Category.assoc, Category.assoc ΨD.hom]
    change (ΨD.hom ≫ (hpbCommaD.lift _ _ _ ≫ commaPMap.hom)) ≫ (qcatCommaSnd colimP).hom = _
    rw [hpbCommaD.lift_snd, ← Category.assoc, Category.assoc (ΨD.hom ≫ _)]
    have hΨP_snd_hom : ΨP.hom ≫ (qcatCommaSnd colimP).hom = (qcatCocommaSnd cP).hom :=
      congrArg (fun k ↦ k.hom) hΨP_snd
    rw [hΨP_snd_hom]
    have h1 := congrArg (· ≫ Limits.pullback.snd _ _ ≫ (qcatCocommaSnd c1).hom)
      (hpbPD.lift_fst ((qcatCocommaConstantRes r Q).hom ≫ Ψt_hom)
        ((qcatCocommaConstantRes b Q).hom ≫ Ψl_hom) hΨD_compat)
    have hres_left_snd : (qcatCocommaConstantRes pushoutCornerLeftInclusion.{u} Q).hom ≫
        (qcatCocommaSnd c1).hom = (qcatCocommaSnd cP).hom :=
      congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_snd pushoutCornerLeftInclusion.{u} Q)
    have hres_r_snd : (qcatCocommaConstantRes r Q).hom ≫ (qcatCocommaSnd cB).hom =
        (qcatCocommaSnd cD).hom :=
      congrArg (fun k ↦ k.hom) (qcatCocommaConstantRes_snd r Q)
    have hψt_snd_hom : ψt.hom ≫ (qcatCocommaSnd c1).hom = (qcatCocommaSnd cB).hom :=
      congrArg (fun k ↦ k.hom) hψt_snd
    rw [Category.assoc, ← Category.assoc pdToPt, hpdToPt_snd, Category.assoc, hres_left_snd,
      Category.assoc, ← Category.assoc Ψt_hom, hpbPt.lift_snd, hψt_snd_hom,
      ← Category.assoc, hres_r_snd] at h1
    rw [Category.assoc] at h1
    exact h1
  exact isRightAdjoint_of_cocommaToCommaEquiv (Γ ≫ colimP) cD ΦD hΦD_eq
    (eqToIso hΦD_fst) (eqToIso hΦD_snd)

/-- **Mono-pushout colimit gluing from corner extensions**: any quasicategory `Q` equipped with
`StableCornerExtensionData` satisfies `HasMonoPushoutColimitGluing Q`. -/
theorem hasMonoPushoutColimitGluing_of_cornerExtensions (Q : SSet.QCat.{u})
    (hExt : StableCornerExtensionData Q) :
    HasMonoPushoutColimitGluing Q :=
  hasMonoPushoutColimitGluing_of_pushoutCornerColimits Q
    (Bicategory.IsRightAdjoint.mk hExt.pushoutColimitAdjunction)

/-- **Finite infinity-bicompleteness from empty/binary limits & colimits and corner extensions**:
discharges both `HasMonoPushoutLimitGluing` and `HasMonoPushoutColimitGluing` unconditionally
from `StableCornerExtensionData Q`. -/
theorem hasFiniteInfinityBicompleteness_of_cornerExtensions (Q : SSet.QCat.{u})
    (hEmptyLim : HasLimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hEmptyColim : HasColimitsOfShape (⊥_ SSet.{u}) Q
      (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
    (hBinLim : HasLimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hBinColim : HasColimitsOfShape BinaryDiscreteShape Q
      (canonicalFunctorQuasicategory BinaryDiscreteShape Q))
    (hExt : StableCornerExtensionData Q) :
    HasFiniteInfinityBicompleteness Q :=
  hasFiniteInfinityBicompleteness_of_pushoutGluing Q
    hEmptyLim hEmptyColim hBinLim hBinColim
    (hasMonoPushoutLimitGluing_of_cornerExtensions Q hExt)
    (hasMonoPushoutColimitGluing_of_cornerExtensions Q hExt)

end MonoPushoutColimitGluing

/-!
## Section 2: Pointwise Edge Markings and Diagram Localization Inversion
-/

section PointwiseEdgeMarking

universe u

/-- The pointwise edge marking on `(ihom K).obj A` induced by an `EdgeMarking W` on `A`: a
`1`-simplex `e` is marked iff its evaluation at every vertex `x : K _⦋0⦌` lies in `W.marked`. -/
def transferPointwiseEdgeMarking (K : SSet.{u}) {A : SSet.{u}} (W : EdgeMarking A) :
    EdgeMarking ((ihom K).obj A) where
  marked e := ∀ x : K _⦋0⦌, W.marked ((internalHomEvaluationAtVertex K A x).app (op ⦋1⦌) e)
  id_marked v x := by
    change W.marked ((internalHomEvaluationAtVertex K A x).app (op ⦋1⦌)
      (((ihom K).obj A).map (SimplexCategory.σ (0 : Fin 1)).op v))
    rw [NatTrans.naturality_apply (internalHomEvaluationAtVertex K A x)
      (SimplexCategory.σ (0 : Fin 1)).op v]
    exact W.id_marked ((internalHomEvaluationAtVertex K A x).app (op ⦋0⦌) v)

/-- Any `1`-simplex in `(ihom K).obj Q` (for an arbitrary simplicial set `K` and quasicategory
`Q`) whose evaluation at every vertex of `K` is an equivalence in `Q` is an equivalence in
`(ihom K).obj Q`. -/
theorem pointwiseEquivalence_isEquivalence (K : SSet.{u}) {Q : SSet.{u}} [SSet.Quasicategory Q]
    (e : ((ihom K).obj Q) _⦋1⦌)
    (he : ∀ x : K _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk' ((internalHomEvaluationAtVertex K Q x).app (op ⦋1⦌) e))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q := SSet.yonedaEquiv.symm e
  let g : K ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ MonoidalClosed.uncurry eMap)
  have hg_mem : ∀ (U : SimplexCategoryᵒᵖ) (k : K.obj U) (i : Fin (U.unop.len + 1)),
      EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q
          (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            (g.app U k))))) := by
    intro U k i
    let x : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ U.unop i).op k
    have hnat : ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (g.app U k) = g.app (op ⦋0⦌) x := by
      exact (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) k).symm
    rw [hnat]
    have hedge : SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q (g.app (op ⦋0⦌) x)) =
        (internalHomEvaluationAtVertex K Q x).app (op ⦋1⦌) e := by
      have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Q (g.app (op ⦋0⦌) x) =
          eMap ≫ internalHomEvaluationAtVertex K Q x := by
        have hsymm : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)).symm (g.app (op ⦋0⦌) x) =
            (SSet.unitHomEquiv K).symm x ≫ g := by
          apply (SSet.unitHomEquiv _).injective
          rw [Equiv.apply_symm_apply]
          change g.app (op ⦋0⦌) x =
            g.app (op ⦋0⦌) ((SSet.unitHomEquiv K) ((SSet.unitHomEquiv K).symm x))
          rw [Equiv.apply_symm_apply]
        have hL : internalHomVertexMap (Δ[1] : SSet.{u}) Q (g.app (op ⦋0⦌) x) =
            (ρ_ (Δ[1] : SSet.{u})).inv ≫
              ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv K).symm x) ≫
              (β_ (Δ[1] : SSet.{u}) K).hom ≫ MonoidalClosed.uncurry eMap := by
          unfold internalHomVertexMap
          rw [hsymm]
          change (ρ_ (Δ[1] : SSet.{u})).inv ≫
              MonoidalClosed.uncurry ((SSet.unitHomEquiv K).symm x ≫ g) = _
          rw [MonoidalClosed.uncurry_natural_left]
          dsimp only [g]
          rw [MonoidalClosed.uncurry_curry]
        rw [hL]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro j
        rfl
      rw [hmap, SSet.yonedaEquiv_comp]
      change (internalHomEvaluationAtVertex K Q x).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _
      simp only [eMap, Equiv.apply_symm_apply]
    rw [hedge]
    exact he x
  let gSub : K ⟶ (equivalenceEdgeInternalHom Q : SSet.{u}) :=
    SSet.Subcomplex.lift g (by
      rintro U _ ⟨k, rfl⟩ i
      exact hg_mem U k i)
  have hrlp := intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers Q
    (hasAllSpecialLeftHornFillers_direct Q)
  have hliftProp : HasLiftingProperty (Limits.initial.to K)
      (equivalenceIntervalRestrictionToEquivalenceEdges Q) :=
    hrlp (Limits.initial.to K) (inferInstance : Mono (Limits.initial.to K))
  have hsq : CommSq (Limits.initial.to _) (Limits.initial.to K)
      (equivalenceIntervalRestrictionToEquivalenceEdges Q) gSub :=
    ⟨Limits.initial.hom_ext _ _⟩
  have : hsq.HasLift := hliftProp.sq_hasLift hsq
  let h : K ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q := hsq.lift
  have hh : h ≫ internalHomPrecomp equivalenceIntervalInclusion Q = g := by
    rw [← equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q, ← Category.assoc,
      hsq.fac_right]
    exact SSet.Subcomplex.lift_ι _ _
  let F : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K).obj Q :=
    MonoidalClosed.curry ((β_ K (CategoryTheory.nerve EquivalenceInterval.{u})).hom ≫
      MonoidalClosed.uncurry h)
  have hF : equivalenceIntervalInclusion ≫ F = eMap := by
    apply MonoidalClosed.uncurry_injective
    have h1 : (β_ (Δ[1] : SSet.{u}) K).hom ≫ MonoidalClosed.uncurry (equivalenceIntervalInclusion ≫ F) =
        (β_ (Δ[1] : SSet.{u}) K).hom ≫ MonoidalClosed.uncurry eMap := by
      apply MonoidalClosed.curry_injective
      change _ = g
      rw [← hh]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left]
      change (β_ (Δ[1] : SSet.{u}) K).hom ≫
          (K ◁ equivalenceIntervalInclusion) ≫
          (β_ K (CategoryTheory.nerve EquivalenceInterval.{u})).hom ≫
          MonoidalClosed.uncurry h =
        (Δ[1] ◁ h) ≫ MonoidalClosed.uncurry ((MonoidalClosed.pre equivalenceIntervalInclusion).app Q)
      rw [MonoidalClosed.uncurry_pre, ← Category.assoc (Δ[1] ◁ h),
        MonoidalCategory.whisker_exchange, Category.assoc, ← MonoidalClosed.uncurry_eq]
      rw [← Category.assoc (K ◁ equivalenceIntervalInclusion),
        BraidedCategory.braiding_naturality_right,
        ← Category.assoc ((β_ (Δ[1] : SSet.{u}) K).hom),
        ← Category.assoc ((β_ (Δ[1] : SSet.{u}) K).hom),
        SymmetricCategory.symmetry, Category.id_comp]
    exact (Iso.cancel_iso_hom_left (β_ (Δ[1] : SSet.{u}) K) _ _).1 h1
  have hedge : equivalenceIntervalRestriction F = e := by
    have h1 : equivalenceIntervalRestriction F = SSet.yonedaEquiv (equivalenceIntervalInclusion ≫ F) := by
      change ((CategoryTheory.nerve.edgeMk equivalenceIntervalForward).map F).edge =
        F.app _ (SSet.yonedaEquiv equivalenceIntervalInclusion)
      rw [equivalenceIntervalInclusion, Equiv.apply_symm_apply]
      rfl
    rw [h1, hF]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e
  rw [← hedge]
  exact equivalenceIntervalRestriction_isEquivalence F

/-- Postcomposition by any localization map `ell : A ⟶ L` inverting `W` inverts the pointwise
edge marking `transferPointwiseEdgeMarking K W` on `(ihom K).obj A`. -/
theorem functorQCatPostcomp_inverts_transferPointwiseEdgeMarking
    (K : SSet.{u}) {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hInv : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (transferPointwiseEdgeMarking K W)
      (MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom := by
  intro e he
  have hI : SSet.Quasicategory L.obj := L.property
  have hpt : ∀ x : K _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex K L.obj x).app (op ⦋1⦌)
          (((MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).app (op ⦋1⦌) e))) := by
    intro x
    have hnat : (internalHomEvaluationAtVertex K L.obj x).app (op ⦋1⦌)
          (((MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).app (op ⦋1⦌) e) =
        ell.hom.app (op ⦋1⦌) ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e) := by
      have hcomm : (MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom ≫
            internalHomEvaluationAtVertex K L.obj x =
          internalHomEvaluationAtVertex K A.obj x ≫ ell.hom := by
        change (ihom K).map ell.hom ≫
            ((MonoidalClosed.pre ((SSet.unitHomEquiv K).symm x)).app L.obj ≫
              (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := L.obj)).hom) =
          ((MonoidalClosed.pre ((SSet.unitHomEquiv K).symm x)).app A.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := A.obj)).hom) ≫ ell.hom
        rw [← Category.assoc,
          (MonoidalClosed.pre ((SSet.unitHomEquiv K).symm x)).naturality ell.hom,
          Category.assoc, Category.assoc]
        rfl
      exact ConcreteCategory.congr_hom (congrArg (fun f : (ihom K).obj A.obj ⟶ L.obj ↦ f.app (op ⦋1⦌)) hcomm) e
    rw [hnat]
    have hE := hInv ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e) (he x)
    have hcast' : SSet.Edge.mk' (ell.hom.app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e)) =
        SSet.Edge.castEndpoints
          ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e)).map ell.hom).src_eq
          ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e)).map ell.hom).tgt_eq
          ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K A.obj x).app (op ⦋1⦌) e)).map ell.hom) := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.mk'_edge, SSet.Edge.map_edge]
    rw [hcast']
    exact hE.castEndpoints _ _
  have hEq := pointwiseEquivalence_isEquivalence K
    (((MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).app (op ⦋1⦌) e) hpt
  have hcast : ((SSet.Edge.mk' e).map (MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom) =
      SSet.Edge.castEndpoints
        ((SSet.Edge.mk' e).map (MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).src_eq.symm
        ((SSet.Edge.mk' e).map (MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).tgt_eq.symm
        (SSet.Edge.mk' (((MetrizableBoundedComplexes.functorQCatPostcomp K ell).hom).app (op ⦋1⦌) e)) := by
    apply SSet.Edge.ext
    rfl
  rw [hcast]
  exact hEq.castEndpoints _ _

end PointwiseEdgeMarking

/-!
## Section 3: Narrowed Diagram-Localization Stability Transfer
-/

section DiagramLocalizationTransfer

open MetrizableBoundedComplexes

/-- Narrowed diagram-level localization & bicartesian transfer input for descending a
`StableSquareCalculus` from `directDGHomotopyCoherentNerveQCat` to
`directDGEquivalenceForcingQCat`, with the `HasMonoPushoutLimitGluing` and
`HasMonoPushoutColimitGluing` obligations unconditionally discharged by
`hasMonoPushoutLimitGluing_of_cornerExtensions` and
`hasMonoPushoutColimitGluing_of_cornerExtensions`. -/
structure DirectDGDiagramLocalizationNarrowInput
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat) where
  squarePostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pullbackCornerPostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pushoutCornerPostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pullbackExtensionL :
    functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
  pullbackExtensionDesc :
    letI := hDirect.pullbackKanExtension
    letI : Category (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
        pullbackExtensionL ≅
      Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  pushoutExtensionL :
    functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
  pushoutExtensionDesc :
    letI := hDirect.pushoutKanExtension
    letI : Category (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
        pushoutExtensionL ≅
      Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  pullbackExtension_isPushout :
    ∀ c : (functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage pushoutExtensionL (mapVertex pullbackExtensionL c)
  pushoutExtension_isPullback :
    ∀ s : (functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage pullbackExtensionL (mapVertex pushoutExtensionL s)

/-- **Narrowed exact/Verdier localization stability transfer**: transfers `StableSquareCalculus`
from `directDGHomotopyCoherentNerveQCat` to `directDGEquivalenceForcingQCat` using only
`DirectDGDiagramLocalizationNarrowInput` (discharging both mono-pushout limit gluing and
mono-pushout colimit gluing automatically from the descended corner extensions). -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_narrowInput
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hInput : DirectDGDiagramLocalizationNarrowInput hDirect) :
    StableSquareCalculus directDGEquivalenceForcingQCat := by
  letI := hDirect.pullbackKanExtension
  letI := hDirect.pushoutKanExtension
  let pbAdjL : Bicategory.Adjunction
      (pullbackRestriction directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat))
      hInput.pullbackExtensionL :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      hInput.squarePostcompFF
      hInput.pullbackCornerPostcompFF
      (Bicategory.Adjunction.ofIsLeftAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)))
      (eqToIso (pullbackRestriction_comp_functorQCatPostcomp
        directDGCoherentNerveToLocalizedQCatMap))
      hInput.pullbackExtensionDesc
  let poAdjL : Bicategory.Adjunction
      hInput.pushoutExtensionL
      (pushoutRestriction directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat)) :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      hInput.pushoutCornerPostcompFF
      hInput.squarePostcompFF
      (Bicategory.Adjunction.ofIsRightAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)))
      hInput.pushoutExtensionDesc
      (eqToIso (pushoutRestriction_comp_functorQCatPostcomp
        directDGCoherentNerveToLocalizedQCatMap))
  let extensions : StableCornerExtensionData directDGEquivalenceForcingQCat :=
    { pullbackExtension := hInput.pullbackExtensionL
      pullbackAdjunction := pbAdjL
      pushoutExtension := hInput.pushoutExtensionL
      pushoutAdjunction := poAdjL }
  exact directDGEquivalenceForcing_stableSquareCalculus_of_directDG hDirect
    { monoPushoutLimitGluing :=
        hasMonoPushoutLimitGluing_of_cornerExtensions directDGEquivalenceForcingQCat extensions
      monoPushoutColimitGluing :=
        hasMonoPushoutColimitGluing_of_cornerExtensions directDGEquivalenceForcingQCat extensions
      squarePostcompFF := hInput.squarePostcompFF
      pullbackCornerPostcompFF := hInput.pullbackCornerPostcompFF
      pushoutCornerPostcompFF := hInput.pushoutCornerPostcompFF
      pullbackExtensionL := hInput.pullbackExtensionL
      pullbackExtensionDesc := hInput.pullbackExtensionDesc
      pushoutExtensionL := hInput.pushoutExtensionL
      pushoutExtensionDesc := hInput.pushoutExtensionDesc
      pullbackExtension_isPushout := hInput.pullbackExtension_isPushout
      pushoutExtension_isPullback := hInput.pushoutExtension_isPullback }

end DiagramLocalizationTransfer

end Infinity
end LeanLCAExactChallenge
