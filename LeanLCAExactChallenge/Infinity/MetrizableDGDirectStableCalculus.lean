/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGStableConstructions
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareRecognition

/-!
# Direct-DG stable ∞-category structure on `directDGHomotopyCoherentNerveQCat`

This file constructs the stable ∞-category structure directly on
`directDGHomotopyCoherentNerveQCat` (`K^b(MetrizableLCA)` as a quasicategory, where every
`1`-simplex is a strict chain map `f : K ⟶ L` with zero Drinfeld words and zero
non-flatness obstruction).
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial SimplicialObject.Truncated SimplexCategory.Truncated
open scoped MonoidalCategory Bicategory ZeroObject Simplicial

/-! ### Part 1: Universe-lifted direct-DG simplicial category and strict coherent-nerve isomorphism -/

section DirectDGULift

/-- `SSet.uliftFunctor.{1, 0}` is lax monoidal (in fact, strictly preserves finite products). -/
@[implicit_reducible]
noncomputable instance ssetUliftFunctorLaxMonoidal :
    (SSet.uliftFunctor.{1, 0}).LaxMonoidal where
  ε :=
    { app := fun _ ↦ ↾fun _ ↦ ULift.up PUnit.unit
      naturality := fun _ _ _ ↦ rfl }
  μ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ ULift.up (p.1.down, p.2.down)
      naturality := fun _ _ _ ↦ rfl }
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

/-- The direct-DG enrichment transported along `SSet.uliftFunctor.{1, 0}` so that objects and
enriched Hom simplicial sets live in the same universe `1`. -/
abbrev DirectDGULiftSSetEnrichedCategory :=
  TransportEnrichment SSet.uliftFunctor.{1, 0} DirectDGSSetEnrichedCategory

@[implicit_reducible]
noncomputable instance directDGULiftSSetEnrichment :
    EnrichedCategory SSet.{1} DirectDGULiftSSetEnrichedCategory :=
  inferInstance

/-- The underlying `Category.{1, 1}` simplicial category of the universe-lifted direct-DG
enrichment. -/
abbrev DirectDGULiftSimplicialCategory :=
  ForgetEnrichment SSet.{1} DirectDGULiftSSetEnrichedCategory

noncomputable instance directDGULiftSimplicialCategoryStructure :
    SimplicialCategory DirectDGULiftSimplicialCategory :=
  inferInstance

/-- Regard a bounded complex as an object of `DirectDGULiftSimplicialCategory`. -/
def directDGULiftObject (K : ComplexCategory) : DirectDGULiftSimplicialCategory :=
  ForgetEnrichment.of SSet.{1}
    (show DirectDGULiftSSetEnrichedCategory from
      show DirectDGSSetEnrichedCategory from
        Opposite.op (show DirectDGSimplicialModuleCategory from Opposite.op K))

/-- Every `SSet.uliftFunctor` image of a Kan complex is a Kan complex. -/
noncomputable instance ssetUlift_kanComplex (X : SSet.{0}) [SSet.KanComplex X] :
    SSet.KanComplex (SSet.uliftFunctor.{1, 0}.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let f' : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{0}) ⟶ X) :=
    fun j hj ↦ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (f j hj)).down
  have hf' : SSet.horn.IsCompatible f' := by
    cases n with
    | zero => trivial
    | succ m =>
      intro j k hj hk hjk
      have hjk' := congrArg (fun (φ : (Δ[m] : SSet.{1}) ⟶ SSet.uliftFunctor.{1, 0}.obj X) ↦
        (SSet.yonedaEquiv φ).down) (hf j k hj hk hjk)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hjk'
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (f j hj),
        ← Equiv.symm_apply_apply SSet.yonedaEquiv (f k hk),
        SSet.yonedaEquiv_symm_app, SSet.yonedaEquiv_symm_app] at hjk'
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      dsimp only [f']
      rw [SSet.yonedaEquiv_symm_app, SSet.yonedaEquiv_symm_app]
      exact hjk'
  obtain ⟨σ', hσ'⟩ := (SSet.KanComplex.iff.mp (inferInstance : SSet.KanComplex X)) f' hf'
  refine ⟨SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv σ')), fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  apply ULift.down_injective
  have h := congrArg SSet.yonedaEquiv (hσ' j hj)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
  change X.map (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.stdSimplex.δ j))).op
      (SSet.yonedaEquiv σ') = (SSet.yonedaEquiv (f j hj)).down
  rw [← SSet.yonedaEquiv_symm_app, Equiv.symm_apply_apply]
  exact h

/-- Every enriched Hom simplicial set of `DirectDGULiftSimplicialCategory` is a Kan complex. -/
noncomputable instance directDGULift_enrichedHom_kanComplex
    (K L : DirectDGULiftSimplicialCategory) :
    SSet.KanComplex (K ⟶[SSet.{1}] L) := by
  change SSet.KanComplex (SSet.uliftFunctor.{1, 0}.obj
    (dgMappingDirectZModuleSSet
      (show DirectDGSimplicialModuleCategory from K.unop).unop
      (show DirectDGSimplicialModuleCategory from L.unop).unop))
  infer_instance

/-- The homotopy coherent nerve of `DirectDGULiftSimplicialCategory`. -/
def directDGULiftHomotopyCoherentNerve : SSet.{1} :=
  CategoryTheory.SimplicialNerve DirectDGULiftSimplicialCategory

noncomputable instance directDGULiftHomotopyCoherentNerve_quasicategory :
    SSet.Quasicategory directDGULiftHomotopyCoherentNerve :=
  CoherentNervePathFiltration.simplicialNerve_quasicategory DirectDGULiftSimplicialCategory

/-- `directDGULiftHomotopyCoherentNerve` bundled as an object of `SSet.QCat.{1}`. -/
def directDGULiftQCat : SSet.QCat.{1} :=
  ⟨directDGULiftHomotopyCoherentNerve, inferInstance⟩

/-- Lift a path in `SimplicialThickening (ULift.{0, 0} (Fin n))` to
`SimplicialThickening (ULift.{1, 0} (Fin n))`. -/
private def thickeningPathUp {n : ℕ}
    {i j : SimplicialThickening (ULift.{0, 0} (Fin n))}
    (f : i ⟶ j) :
    SimplicialThickening.mk (ULift.up i.as.down : ULift.{1, 0} (Fin n)) ⟶
      SimplicialThickening.mk (ULift.up j.as.down : ULift.{1, 0} (Fin n)) where
  I := (fun x : ULift.{0, 0} (Fin n) ↦ (ULift.up x.down : ULift.{1, 0} (Fin n))) '' f.I
  left := Set.mem_image_of_mem _ f.left
  right := Set.mem_image_of_mem _ f.right
  left_le x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact f.left_le y hy
  le_right x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact f.le_right y hy

/-- Lower a path in `SimplicialThickening (ULift.{1, 0} (Fin n))` to
`SimplicialThickening (ULift.{0, 0} (Fin n))`. -/
private def thickeningPathDown {n : ℕ}
    {i j : SimplicialThickening (ULift.{1, 0} (Fin n))}
    (f : i ⟶ j) :
    SimplicialThickening.mk (ULift.up i.as.down : ULift.{0, 0} (Fin n)) ⟶
      SimplicialThickening.mk (ULift.up j.as.down : ULift.{0, 0} (Fin n)) where
  I := (fun x : ULift.{1, 0} (Fin n) ↦ (ULift.up x.down : ULift.{0, 0} (Fin n))) '' f.I
  left := Set.mem_image_of_mem _ f.left
  right := Set.mem_image_of_mem _ f.right
  left_le x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact f.left_le y hy
  le_right x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact f.le_right y hy

private lemma thickeningPath_hom_subsingleton {J : Type*} [LinearOrder J]
    {i j : SimplicialThickening J} {a b : i ⟶ j} (p q : a ⟶ b) : p = q := by
  exact InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- Functor on path posets lifting `ULift.{0, 0} (Fin n)` to `ULift.{1, 0} (Fin n)`. -/
private def thickeningPathUpFunctor {n : ℕ}
    (i j : SimplicialThickening (ULift.{0, 0} (Fin n))) :
    (i ⟶ j) ⥤
      (SimplicialThickening.mk (ULift.up i.as.down : ULift.{1, 0} (Fin n)) ⟶
        SimplicialThickening.mk (ULift.up j.as.down : ULift.{1, 0} (Fin n))) where
  obj := thickeningPathUp
  map {a b} h := InducedCategory.homMk (homOfLE (Set.image_mono (leOfHom h.hom)))

/-- Functor on path posets lowering `ULift.{1, 0} (Fin n)` to `ULift.{0, 0} (Fin n)`. -/
private def thickeningPathDownFunctor {n : ℕ}
    (i j : SimplicialThickening (ULift.{1, 0} (Fin n))) :
    (i ⟶ j) ⥤
      (SimplicialThickening.mk (ULift.up i.as.down : ULift.{0, 0} (Fin n)) ⟶
        SimplicialThickening.mk (ULift.up j.as.down : ULift.{0, 0} (Fin n))) where
  obj := thickeningPathDown
  map {a b} h := InducedCategory.homMk (homOfLE (Set.image_mono (leOfHom h.hom)))

private lemma thickeningPathDown_up {n : ℕ}
    {i j : SimplicialThickening (ULift.{0, 0} (Fin n))} (f : i ⟶ j) :
    thickeningPathDown (thickeningPathUp f) = f := by
  ext x
  simp only [thickeningPathDown, thickeningPathUp, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
  · intro hx; exact ⟨ULift.up x.down, ⟨x, hx, rfl⟩, rfl⟩

private lemma thickeningPathUp_down {n : ℕ}
    {i j : SimplicialThickening (ULift.{1, 0} (Fin n))} (f : i ⟶ j) :
    thickeningPathUp (thickeningPathDown f) = f := by
  ext x
  simp only [thickeningPathDown, thickeningPathUp, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
  · intro hx; exact ⟨ULift.up x.down, ⟨x, hx, rfl⟩, rfl⟩

private lemma thickeningPathDown_id {n : ℕ}
    (i : SimplicialThickening (ULift.{1, 0} (Fin n))) :
    thickeningPathDown (𝟙 i) =
      𝟙 (SimplicialThickening.mk (ULift.up i.as.down : ULift.{0, 0} (Fin n))) := by
  ext x
  change x ∈ (fun y : ULift.{1, 0} (Fin n) ↦ (ULift.up y.down : ULift.{0, 0} (Fin n))) '' {i.as} ↔
    x ∈ ({ULift.up i.as.down} : Set (ULift.{0, 0} (Fin n)))
  simp

private lemma thickeningPathUp_id {n : ℕ}
    (i : SimplicialThickening (ULift.{0, 0} (Fin n))) :
    thickeningPathUp (𝟙 i) =
      𝟙 (SimplicialThickening.mk (ULift.up i.as.down : ULift.{1, 0} (Fin n))) := by
  ext x
  change x ∈ (fun y : ULift.{0, 0} (Fin n) ↦ (ULift.up y.down : ULift.{1, 0} (Fin n))) '' {i.as} ↔
    x ∈ ({ULift.up i.as.down} : Set (ULift.{1, 0} (Fin n)))
  simp

private lemma thickeningPathDown_comp {n : ℕ}
    {i j k : SimplicialThickening (ULift.{1, 0} (Fin n))} (f : i ⟶ j) (g : j ⟶ k) :
    thickeningPathDown (f ≫ g) = thickeningPathDown f ≫ thickeningPathDown g := by
  ext x
  change x ∈ (fun y : ULift.{1, 0} (Fin n) ↦ (ULift.up y.down : ULift.{0, 0} (Fin n))) '' (f.I ∪ g.I) ↔
    x ∈ (thickeningPathDown f).I ∪ (thickeningPathDown g).I
  rw [Set.image_union]
  rfl

private lemma thickeningPathUp_comp {n : ℕ}
    {i j k : SimplicialThickening (ULift.{0, 0} (Fin n))} (f : i ⟶ j) (g : j ⟶ k) :
    thickeningPathUp (f ≫ g) = thickeningPathUp f ≫ thickeningPathUp g := by
  ext x
  change x ∈ (fun y : ULift.{0, 0} (Fin n) ↦ (ULift.up y.down : ULift.{1, 0} (Fin n))) '' (f.I ∪ g.I) ↔
    x ∈ (thickeningPathUp f).I ∪ (thickeningPathUp g).I
  rw [Set.image_union]
  rfl

/-- Forward map on `n`-simplices from `directDGHomotopyCoherentNerve` to
`directDGULiftHomotopyCoherentNerve`. -/
private def directDGToULiftSimplex {n : SimplexCategoryᵒᵖ}
    (σ : directDGHomotopyCoherentNerve.obj n) :
    directDGULiftHomotopyCoherentNerve.obj n where
  obj i := σ.obj (SimplicialThickening.mk (ULift.up i.as.down))
  map i j :=
    { app := fun U ↦ ↾fun f ↦
        ULift.up ((σ.map (SimplicialThickening.mk (ULift.up i.as.down))
          (SimplicialThickening.mk (ULift.up j.as.down))).app U (f ⋙ thickeningPathDownFunctor i j))
      naturality := fun U V α ↦ by
        ext f
        apply congrArg ULift.up
        exact ConcreteCategory.congr_hom
          ((σ.map (SimplicialThickening.mk (ULift.up i.as.down))
            (SimplicialThickening.mk (ULift.up j.as.down))).naturality α)
          (f ⋙ thickeningPathDownFunctor i j) }
  map_id i := by
    ext U x
    apply congrArg ULift.up
    have hid := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app U)
      (σ.map_id (SimplicialThickening.mk (ULift.up i.as.down)))) PUnit.unit
    have hfun : ((Functor.const (Fin (U.unop.len + 1))).obj (𝟙 i) ⋙
        thickeningPathDownFunctor i i) =
        (Functor.const (Fin (U.unop.len + 1))).obj
          (𝟙 (SimplicialThickening.mk (ULift.up i.as.down))) :=
      CategoryTheory.Functor.ext (fun _ ↦ thickeningPathDown_id i)
        (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
    change (σ.map _ _).app U ((Functor.const _).obj (𝟙 i) ⋙ thickeningPathDownFunctor i i) =
      (eId SSet.{0} (σ.obj _)).app U PUnit.unit
    rw [hfun]
    exact hid
  map_comp i j k := by
    ext U p
    apply congrArg ULift.up
    let i' : SimplicialThickening (ULift.{0, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up i.as.down)
    let j' : SimplicialThickening (ULift.{0, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up j.as.down)
    let k' : SimplicialThickening (ULift.{0, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up k.as.down)
    let q : ((i' ⟶[SSet.{0}] j') ⊗ (j' ⟶[SSet.{0}] k')).obj U :=
      (p.1 ⋙ thickeningPathDownFunctor i j, p.2 ⋙ thickeningPathDownFunctor j k)
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (σ.map_comp i' j' k') U) q
    have hfun : (Functor.prod' p.1 p.2 ⋙ i.compFunctor j k) ⋙
        thickeningPathDownFunctor i k =
        Functor.prod' (p.1 ⋙ thickeningPathDownFunctor i j)
          (p.2 ⋙ thickeningPathDownFunctor j k) ⋙ i'.compFunctor j' k' :=
      CategoryTheory.Functor.ext (fun a ↦ thickeningPathDown_comp (p.1.obj a) (p.2.obj a))
        (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
    change (σ.map i' k').app U ((Functor.prod' p.1 p.2 ⋙ i.compFunctor j k) ⋙
        thickeningPathDownFunctor i k) =
      (eComp SSet.{0} (σ.obj i') (σ.obj j') (σ.obj k')).app U
        ((σ.map i' j').app U q.1, (σ.map j' k').app U q.2)
    rw [hfun]
    exact hcomp

/-- Inverse map on `n`-simplices from `directDGULiftHomotopyCoherentNerve` to
`directDGHomotopyCoherentNerve`. -/
private def directDGFromULiftSimplex {n : SimplexCategoryᵒᵖ}
    (τ : directDGULiftHomotopyCoherentNerve.obj n) :
    directDGHomotopyCoherentNerve.obj n where
  obj i := τ.obj (SimplicialThickening.mk (ULift.up i.as.down))
  map i j :=
    { app := fun U ↦ ↾fun f ↦
        ((τ.map (SimplicialThickening.mk (ULift.up i.as.down))
          (SimplicialThickening.mk (ULift.up j.as.down))).app U (f ⋙ thickeningPathUpFunctor i j)).down
      naturality := fun U V α ↦ by
        ext f
        apply congrArg ULift.down
        exact ConcreteCategory.congr_hom
          ((τ.map (SimplicialThickening.mk (ULift.up i.as.down))
            (SimplicialThickening.mk (ULift.up j.as.down))).naturality α)
          (f ⋙ thickeningPathUpFunctor i j) }
  map_id i := by
    ext U x
    apply congrArg ULift.down
    have hid := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app U)
      (τ.map_id (SimplicialThickening.mk (ULift.up i.as.down)))) PUnit.unit
    have hfun : ((Functor.const (Fin (U.unop.len + 1))).obj (𝟙 i) ⋙
        thickeningPathUpFunctor i i) =
        (Functor.const (Fin (U.unop.len + 1))).obj
          (𝟙 (SimplicialThickening.mk (ULift.up i.as.down))) :=
      CategoryTheory.Functor.ext (fun _ ↦ thickeningPathUp_id i)
        (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
    change (τ.map _ _).app U ((Functor.const _).obj (𝟙 i) ⋙ thickeningPathUpFunctor i i) =
      (eId SSet.{1} (τ.obj _)).app U PUnit.unit
    rw [hfun]
    exact hid
  map_comp i j k := by
    ext U p
    apply congrArg ULift.down
    let i' : SimplicialThickening (ULift.{1, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up i.as.down)
    let j' : SimplicialThickening (ULift.{1, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up j.as.down)
    let k' : SimplicialThickening (ULift.{1, 0} (Fin (n.unop.len + 1))) :=
      SimplicialThickening.mk (ULift.up k.as.down)
    let q : ((i' ⟶[SSet.{1}] j') ⊗ (j' ⟶[SSet.{1}] k')).obj U :=
      (p.1 ⋙ thickeningPathUpFunctor i j, p.2 ⋙ thickeningPathUpFunctor j k)
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (τ.map_comp i' j' k') U) q
    have hfun : (Functor.prod' p.1 p.2 ⋙ i.compFunctor j k) ⋙
        thickeningPathUpFunctor i k =
        Functor.prod' (p.1 ⋙ thickeningPathUpFunctor i j)
          (p.2 ⋙ thickeningPathUpFunctor j k) ⋙ i'.compFunctor j' k' :=
      CategoryTheory.Functor.ext (fun a ↦ thickeningPathUp_comp (p.1.obj a) (p.2.obj a))
        (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
    change (τ.map i' k').app U ((Functor.prod' p.1 p.2 ⋙ i.compFunctor j k) ⋙
        thickeningPathUpFunctor i k) =
      (eComp SSet.{1} (τ.obj i') (τ.obj j') (τ.obj k')).app U
        ((τ.map i' j').app U q.1, (τ.map j' k').app U q.2)
    rw [hfun]
    exact hcomp

/-- Strict isomorphism of simplicial sets identifying `directDGHomotopyCoherentNerve` with
`directDGULiftHomotopyCoherentNerve`. -/
def directDGHomotopyCoherentNerveIsoULift :
    directDGHomotopyCoherentNerve ≅ directDGULiftHomotopyCoherentNerve where
  hom :=
    { app := fun _ ↦ ↾directDGToULiftSimplex
      naturality := fun _ _ α ↦ by
        ext σ
        refine EnrichedFunctor.ext SSet.{1} (fun _ ↦ rfl) ?_
        intro i j; ext U f
        simp only [eqToHom_refl, Category.comp_id]
        apply congrArg ULift.up
        change (σ.map _ _).app U _ = (σ.map _ _).app U _
        congr 1
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
        ext x
        simp only [thickeningPathDownFunctor, thickeningPathDown,
          SimplicialThickening.functor]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨ULift.up (α.unop.toOrderHom y.down), ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨ULift.up y.down, ⟨y, hy, rfl⟩, rfl⟩ }
  inv :=
    { app := fun _ ↦ ↾directDGFromULiftSimplex
      naturality := fun _ _ α ↦ by
        ext τ
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) ?_
        intro i j; ext U f
        simp only [eqToHom_refl, Category.comp_id]
        apply congrArg ULift.down
        change (τ.map _ _).app U _ = (τ.map _ _).app U _
        congr 1
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
        ext x
        simp only [thickeningPathUpFunctor, thickeningPathUp,
          SimplicialThickening.functor]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨ULift.up (α.unop.toOrderHom y.down), ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨ULift.up y.down, ⟨y, hy, rfl⟩, rfl⟩ }
  hom_inv_id := by
    ext n σ
    refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) ?_
    intro i j; ext U f
    change (σ.map i j).app U ((f ⋙ thickeningPathUpFunctor i j) ⋙
        thickeningPathDownFunctor _ _) = (σ.map i j).app U f
    congr 1
    exact CategoryTheory.Functor.ext (fun k ↦ thickeningPathDown_up (f.obj k))
      (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)
  inv_hom_id := by
    ext n τ
    refine EnrichedFunctor.ext SSet.{1} (fun _ ↦ rfl) ?_
    intro i j; ext U f
    change ULift.up (((τ.map i j).app U ((f ⋙ thickeningPathDownFunctor i j) ⋙
        thickeningPathUpFunctor _ _)).down) = (τ.map i j).app U f
    apply ULift.down_injective
    change ((τ.map i j).app U ((f ⋙ thickeningPathDownFunctor i j) ⋙
        thickeningPathUpFunctor _ _)).down = ((τ.map i j).app U f).down
    apply congrArg ULift.down
    congr 1
    exact CategoryTheory.Functor.ext (fun k ↦ thickeningPathUp_down (f.obj k))
      (fun _ _ _ ↦ thickeningPath_hom_subsingleton _ _)

/-- Strict isomorphism in `SSet.QCat.{1}` between `directDGHomotopyCoherentNerveQCat` and
`directDGULiftQCat`. -/
def directDGHomotopyCoherentNerveQCatIsoULift :
    directDGHomotopyCoherentNerveQCat ≅ directDGULiftQCat where
  hom := ObjectProperty.homMk directDGHomotopyCoherentNerveIsoULift.hom
  inv := ObjectProperty.homMk directDGHomotopyCoherentNerveIsoULift.inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact directDGHomotopyCoherentNerveIsoULift.hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact directDGHomotopyCoherentNerveIsoULift.inv_hom_id

/-- Bicategorical equivalence between `directDGHomotopyCoherentNerveQCat` and
`directDGULiftQCat`. -/
noncomputable def directDGHomotopyCoherentNerveQCatEquivULift :
    Bicategory.Equivalence directDGHomotopyCoherentNerveQCat directDGULiftQCat :=
  bicategoricalEquivalenceOfIso directDGHomotopyCoherentNerveQCatIsoULift

end DirectDGULift

/-! ### Part 2: Unconditional coherent-nerve mapping-space bridge for direct DG -/

section DirectDGMappingBridge

/-- Unconditional bicategorical equivalence between the universe-lifted direct-DG enriched Hom
Kan complex and the right mapping space of `directDGULiftQCat`. -/
theorem directDGULift_enrichedHom_rightMapping_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap
        DirectDGULiftSimplicialCategory
        (directDGULiftObject K) (directDGULiftObject L)) :=
  CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
    DirectDGULiftSimplicialCategory
    (directDGULiftObject K) (directDGULiftObject L)

/-- Unconditional bicategorical equivalence between the universe-lifted direct-DG enriched Hom
Kan complex and the endpoint fiber of `directDGULiftQCat`. -/
theorem directDGULift_enrichedHom_endpointFiber_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowEndpointFiberQCatMap
        DirectDGULiftSimplicialCategory
        (directDGULiftObject K) (directDGULiftObject L)) :=
  coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence
    DirectDGULiftSimplicialCategory
    (directDGULiftObject K) (directDGULiftObject L)

/-- Unconditional bicategorical equivalence between the universe-lifted direct-DG enriched Hom
Kan complex and the left mapping space of `directDGULiftQCat`. -/
theorem directDGULift_enrichedHom_leftMapping_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowLeftMappingSpaceQCatMap
        DirectDGULiftSimplicialCategory
        (directDGULiftObject K) (directDGULiftObject L)) :=
  coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence
    DirectDGULiftSimplicialCategory
    (directDGULiftObject K) (directDGULiftObject L)

/-- The coherent-nerve vertex of `directDGHomotopyCoherentNerve` corresponding to a bounded
complex `K`. -/
def directDGCoherentVertex (K : ComplexCategory) :
    directDGHomotopyCoherentNerve _⦋0⦌ :=
  directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋0⦌)
    (CoherentNerveMappingComparison.coherentNerveVertex
      DirectDGULiftSimplicialCategory (directDGULiftObject K))

/-- The endpoint fiber of `directDGHomotopyCoherentNerveQCat` between `K` and `L`. -/
def directDGEndpointFiberQCat (K L : ComplexCategory) : SSet.QCat.{1} :=
  endpointFiberQCat directDGHomotopyCoherentNerve
    (directDGCoherentVertex K) (directDGCoherentVertex L)
    (endpointFiber_quasicategory directDGHomotopyCoherentNerveQCat
      (directDGCoherentVertex K) (directDGCoherentVertex L))

/-- Any isomorphism of simplicial sets induces an isomorphism of endpoint fibers. -/
private def endpointFiberIsoOfIso {X Y : SSet.{1}} (e : X ≅ Y)
    (x y : X _⦋0⦌) (x' y' : Y _⦋0⦌)
    (hx : e.hom.app (op ⦋0⦌) x = x') (hy : e.hom.app (op ⦋0⦌) y = y') :
    endpointFiber X x y ≅ endpointFiber Y x' y' := by
  subst hx; subst hy
  have hx' : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  have hy' : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
  refine
    { hom := endpointFiberMap e.hom x y
      inv := Limits.pullback.lift
        (Limits.pullback.fst _ _)
        (Limits.pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{1})).map e.inv)
        (by
          rw [Category.assoc, ← endpointEvaluation_naturality,
            ← Limits.pullback.condition_assoc, endpointPoint_naturality, hx', hy'])
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{1})).hom_ext _ _
        · simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp,
            endpointFiberMap, Limits.pullback.map, Limits.pullback.lift_snd_assoc]
          rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{1})).hom_ext _ _
        · simp only [Category.assoc, endpointFiberMap, Limits.pullback.map,
            Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, Category.id_comp]
          rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id] }

/-- Strict isomorphism between the endpoint fibers of `directDGHomotopyCoherentNerveQCat` and
`directDGULiftQCat`. -/
def directDGEndpointFiberIsoULift (K L : ComplexCategory) :
    directDGEndpointFiberQCat K L ≅
      coherentEndpointFiberQCat DirectDGULiftSimplicialCategory
        (directDGULiftObject K) (directDGULiftObject L) := by
  have hK : directDGHomotopyCoherentNerveIsoULift.hom.app (op ⦋0⦌) (directDGCoherentVertex K) =
      CoherentNerveMappingComparison.coherentNerveVertex
        DirectDGULiftSimplicialCategory (directDGULiftObject K) := by
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.inv_hom_id (op ⦋0⦌)) _
  have hL : directDGHomotopyCoherentNerveIsoULift.hom.app (op ⦋0⦌) (directDGCoherentVertex L) =
      CoherentNerveMappingComparison.coherentNerveVertex
        DirectDGULiftSimplicialCategory (directDGULiftObject L) := by
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.inv_hom_id (op ⦋0⦌)) _
  let e := endpointFiberIsoOfIso directDGHomotopyCoherentNerveIsoULift
    (directDGCoherentVertex K) (directDGCoherentVertex L)
    (CoherentNerveMappingComparison.coherentNerveVertex
      DirectDGULiftSimplicialCategory (directDGULiftObject K))
    (CoherentNerveMappingComparison.coherentNerveVertex
      DirectDGULiftSimplicialCategory (directDGULiftObject L)) hK hL
  exact
    { hom := ObjectProperty.homMk e.hom
      inv := ObjectProperty.homMk e.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact e.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact e.inv_hom_id }

/-- **Unconditional coherent-nerve mapping-space bridge for `directDGHomotopyCoherentNerveQCat`**:
the universe-lifted enriched Hom Kan complex `SSet.uliftFunctor (dgMappingDirectZModuleSSet K L)`
is bicategorically equivalent to `endpointFiber directDGHomotopyCoherentNerve K L`. -/
theorem directDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowEndpointFiberQCatMap
          DirectDGULiftSimplicialCategory
          (directDGULiftObject K) (directDGULiftObject L) ≫
        (directDGEndpointFiberIsoULift K L).inv) :=
  IsBicategoricalEquivalence.comp
    (directDGULift_enrichedHom_endpointFiber_isBicategoricalEquivalence K L)
    ⟨bicategoricalEquivalenceOfIso (directDGEndpointFiberIsoULift K L).symm, rfl⟩

end DirectDGMappingBridge

/-! ### Part 3: Pointed structure on `directDGHomotopyCoherentNerveQCat` -/

section DirectDGPointed

local instance directDGPointedHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem zModule_subsingleton_of_isZero (M : ModuleCat.{0} ℤ) (hM : IsZero M) :
    Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have hid : (𝟙 M) = 0 := hM.eq_of_src _ _
  have hx := ConcreteCategory.congr_hom hid x
  have hy := ConcreteCategory.congr_hom hid y
  have hx0 : x = 0 := by simpa using hx
  have hy0 : y = 0 := by simpa using hy
  exact hx0.trans hy0.symm

private theorem dgHomZModuleCochainComplex_fromZero_isZero (K : ComplexCategory) :
    IsZero (dgHomZModuleCochainComplex (0 : ComplexCategory) K) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro γ
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hz : IsZero (((0 : ComplexCategory).obj).X p) :=
    (HomologicalComplex.eval MetrizableLCA.{0} _ p).map_isZero
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map_isZero (isZero_zero ComplexCategory))
  exact hz.eq_of_src _ _

private theorem dgHomZModuleCochainComplex_toZero_isZero (K : ComplexCategory) :
    IsZero (dgHomZModuleCochainComplex K (0 : ComplexCategory)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro γ
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hz : IsZero (((0 : ComplexCategory).obj).X q) :=
    (HomologicalComplex.eval MetrizableLCA.{0} _ q).map_isZero
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map_isZero (isZero_zero ComplexCategory))
  exact hz.eq_of_tgt _ _

local instance zModuleTruncLEPreservesZeroMorphisms :
    (ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{0} ℤ)).PreservesZeroMorphisms where
  map_zero K L := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (HomologicalComplex.truncLE'Map (0 : K ⟶ L)
      ComplexShape.embeddingDownNat).f n = 0
    by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE n
    · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (0 : K ⟶ L)
        ComplexShape.embeddingDownNat hb rfl, HomologicalComplex.cyclesMap_zero]
      simp
    · rw [HomologicalComplex.truncLE'Map_f_eq (0 : K ⟶ L)
        ComplexShape.embeddingDownNat hb rfl]
      simp

/-- The underlying simplicial set of a zero simplicial `ℤ`-module is terminal. -/
noncomputable def zModuleSimplicialForget_isTerminal_of_isZero
    (M : DirectZSimp) (hM : IsZero M) :
    IsTerminal (zModuleSimplicialForget.obj M) := by
  refine IsTerminal.ofUniqueHom (fun X ↦ ?_) (fun X f ↦ ?_)
  · exact
      { app := fun U ↦ ↾fun _ ↦ (0 : M.obj U)
        naturality := fun U V f ↦ by
          ext x
          let hV : IsZero (M.obj V) :=
            (((evaluation SimplexCategoryᵒᵖ (ModuleCat.{0} ℤ)).obj V).map_isZero hM)
          exact (zModule_subsingleton_of_isZero _ hV).elim _ _ }
  · ext U x
    let hU : IsZero (M.obj U) :=
      (((evaluation SimplexCategoryᵒᵖ (ModuleCat.{0} ℤ)).obj U).map_isZero hM)
    exact (zModule_subsingleton_of_isZero _ hU).elim _ _

/-- Enriched-Hom representability of the zero object in `DirectDGSimplicialCategory`:
both `Map(0, K)` and `Map(K, 0)` are terminal simplicial sets. -/
noncomputable def directDGZeroEnrichedHomRepresentability (K : ComplexCategory) :
    IsTerminal (dgMappingDirectZModuleSSet (0 : ComplexCategory) K) ×
      IsTerminal (dgMappingDirectZModuleSSet K (0 : ComplexCategory)) := by
  refine ⟨?_, ?_⟩
  · let hchain : IsZero (dgMappingDirectZModuleChainComplex (0 : ComplexCategory) K) :=
      (ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{0} ℤ)).map_isZero
        (dgHomZModuleCochainComplex_fromZero_isZero K)
    let hsimp : IsZero (dgMappingDirectZModuleSimplicialModule (0 : ComplexCategory) K) :=
      DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map_isZero hchain
    exact zModuleSimplicialForget_isTerminal_of_isZero _ hsimp
  · let hchain : IsZero (dgMappingDirectZModuleChainComplex K (0 : ComplexCategory)) :=
      (ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{0} ℤ)).map_isZero
        (dgHomZModuleCochainComplex_toZero_isZero K)
    let hsimp : IsZero (dgMappingDirectZModuleSimplicialModule K (0 : ComplexCategory)) :=
      DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map_isZero hchain
    exact zModuleSimplicialForget_isTerminal_of_isZero _ hsimp

/-- `SSet.uliftFunctor` preserves terminal simplicial sets. -/
noncomputable def ssetUlift_isTerminal {X : SSet.{0}} (hX : IsTerminal X) :
    IsTerminal (SSet.uliftFunctor.{1, 0}.obj X) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ ?_) (fun Y f ↦ ?_)
  · exact
      { app := fun U ↦ ↾fun _ ↦ ULift.up ((hX.from (𝟙_ SSet.{0})).app U PUnit.unit)
        naturality := fun U V g ↦ by
          ext y
          apply congrArg ULift.up
          exact ConcreteCategory.congr_hom ((hX.from (𝟙_ SSet.{0})).naturality g) PUnit.unit }
  · ext U y
    apply ULift.down_injective
    have hsub : Subsingleton (X.obj U) := by
      refine ⟨fun a b ↦ ?_⟩
      have hab : SSet.yonedaEquiv.symm a = SSet.yonedaEquiv.symm b := hX.hom_ext _ _
      simpa using congrArg SSet.yonedaEquiv hab
    exact hsub.elim _ _

/-- Every enriched Hom out of the zero object in `DirectDGULiftSimplicialCategory` is terminal. -/
noncomputable def directDGULift_enrichedHom_fromZero_isTerminal
    (K : DirectDGULiftSimplicialCategory) :
    IsTerminal (directDGULiftObject (0 : ComplexCategory) ⟶[SSet.{1}] K) :=
  ssetUlift_isTerminal
    (directDGZeroEnrichedHomRepresentability
      (show DirectDGSimplicialModuleCategory from K.unop).unop).1

/-- Every enriched Hom into the zero object in `DirectDGULiftSimplicialCategory` is terminal. -/
noncomputable def directDGULift_enrichedHom_toZero_isTerminal
    (K : DirectDGULiftSimplicialCategory) :
    IsTerminal (K ⟶[SSet.{1}] directDGULiftObject (0 : ComplexCategory)) :=
  ssetUlift_isTerminal
    (directDGZeroEnrichedHomRepresentability
      (show DirectDGSimplicialModuleCategory from K.unop).unop).2

/-- The constant enriched endofunctor at `0` on `DirectDGULiftSimplicialCategory`. -/
noncomputable def directDGULiftConstantZeroEnrichedFunctor :
    EnrichedFunctor SSet.{1} DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory where
  obj _ := directDGULiftObject (0 : ComplexCategory)
  map X Y := (directDGULift_enrichedHom_fromZero_isTerminal
    (directDGULiftObject (0 : ComplexCategory))).from (X ⟶[SSet.{1}] Y)
  map_id _ := (directDGULift_enrichedHom_fromZero_isTerminal
    (directDGULiftObject (0 : ComplexCategory))).hom_ext _ _
  map_comp _ _ _ := (directDGULift_enrichedHom_fromZero_isTerminal
    (directDGULiftObject (0 : ComplexCategory))).hom_ext _ _

/-- Unique strict enriched transformation `0 ⟶ id`. -/
noncomputable def directDGULiftZeroToIdentityTransformation :
    SSetUnitGradedNatTrans directDGULiftConstantZeroEnrichedFunctor
      (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory) where
  app X := (directDGULift_enrichedHom_fromZero_isTerminal X).from SSetCentralUnit.1
  naturality _ Y := (directDGULift_enrichedHom_fromZero_isTerminal Y).hom_ext _ _

/-- Unique strict enriched transformation `id ⟶ 0`. -/
noncomputable def directDGULiftIdentityToZeroTransformation :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory)
      directDGULiftConstantZeroEnrichedFunctor where
  app X := (directDGULift_enrichedHom_toZero_isTerminal X).from SSetCentralUnit.1
  naturality X _ := (directDGULift_enrichedHom_toZero_isTerminal X).hom_ext _ _

/-- The zero vertex of `directDGULiftQCat`. -/
def directDGULiftZeroVertex : directDGULiftQCat.obj _⦋0⦌ :=
  CoherentNerveHomotopyInverse.TriangleData.coherentVertex
    DirectDGULiftSimplicialCategory (directDGULiftObject (0 : ComplexCategory))

/-- The selected zero-object map `terminalQCat ⟶ directDGULiftQCat`. -/
def directDGULiftZeroObjectMap : terminalQCat ⟶ directDGULiftQCat :=
  ObjectProperty.homMk (SSet.const directDGULiftZeroVertex)

private theorem directDGULift_simplicialNerveMap_id :
    simplicialNerveMap (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory) =
      𝟙 directDGULiftQCat.obj := by
  ext U σ
  apply EnrichedFunctor.ext SSet.{1} (fun _ ↦ rfl)
  intro X Y
  simp [simplicialNerveMap]

private theorem directDGULift_simplicialNerveMap_constantZero :
    simplicialNerveMap directDGULiftConstantZeroEnrichedFunctor =
      SSet.const directDGULiftZeroVertex := by
  ext U σ
  let L := EnrichedFunctor.comp SSet.{1} σ directDGULiftConstantZeroEnrichedFunctor
  let R := (SSet.const directDGULiftZeroVertex).app U σ
  change L = R
  have hobj : ∀ i, L.obj i = R.obj i := fun _ ↦ rfl
  apply EnrichedFunctor.ext SSet.{1} hobj
  intro X Y
  exact (directDGULift_enrichedHom_fromZero_isTerminal
    (directDGULiftObject (0 : ComplexCategory))).hom_ext _ _

private theorem directDGULift_coherentNerveQCatMap_id :
    EnrichedMappingCylinder.coherentNerveQCatMap
        directDGULiftHomotopyCoherentNerve_quasicategory
        directDGULiftHomotopyCoherentNerve_quasicategory
        (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory) =
      𝟙 directDGULiftQCat := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact directDGULift_simplicialNerveMap_id

private theorem directDGULift_coherentNerveQCatMap_constantZero :
    EnrichedMappingCylinder.coherentNerveQCatMap
        directDGULiftHomotopyCoherentNerve_quasicategory
        directDGULiftHomotopyCoherentNerve_quasicategory
        directDGULiftConstantZeroEnrichedFunctor =
      toTerminalQCat directDGULiftQCat ≫ directDGULiftZeroObjectMap := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change simplicialNerveMap directDGULiftConstantZeroEnrichedFunctor =
    terminal.from directDGULiftQCat.obj ≫ SSet.const directDGULiftZeroVertex
  rw [SSet.comp_const]
  exact directDGULift_simplicialNerveMap_constantZero

private theorem directDGULiftZeroObjectMap_comp_toTerminal :
    directDGULiftZeroObjectMap ≫ toTerminalQCat directDGULiftQCat = 𝟙 terminalQCat := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact terminalIsTerminal.hom_ext _ _

private noncomputable def directDGULiftZeroToIdentityTwoCell :
    (toTerminalQCat directDGULiftQCat ≫ directDGULiftZeroObjectMap) ⟶
      (𝟙 directDGULiftQCat) := by
  let c := EnrichedMappingCylinder.coherentNerveTwoCell
    directDGULiftConstantZeroEnrichedFunctor
    (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory)
    directDGULiftZeroToIdentityTransformation
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftHomotopyCoherentNerve_quasicategory
  exact eqToHom directDGULift_coherentNerveQCatMap_constantZero.symm ≫
    c ≫ eqToHom directDGULift_coherentNerveQCatMap_id

private noncomputable def directDGULiftIdentityToZeroTwoCell :
    (𝟙 directDGULiftQCat) ⟶
      (toTerminalQCat directDGULiftQCat ≫ directDGULiftZeroObjectMap) := by
  let c := EnrichedMappingCylinder.coherentNerveTwoCell
    (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory)
    directDGULiftConstantZeroEnrichedFunctor
    directDGULiftIdentityToZeroTransformation
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftHomotopyCoherentNerve_quasicategory
  exact eqToHom directDGULift_coherentNerveQCatMap_id.symm ≫
    c ≫ eqToHom directDGULift_coherentNerveQCatMap_constantZero

private lemma directDGULiftZeroEdge_obj_eq
    (e : SSet.Edge directDGULiftZeroVertex directDGULiftZeroVertex)
    (i : CategoryTheory.SimplicialThickening (ULift.{1, 0} (Fin 2))) :
    e.edge.obj i = directDGULiftObject (0 : ComplexCategory) := by
  rcases i with ⟨⟨i⟩⟩
  fin_cases i
  · let z : CategoryTheory.SimplicialThickening (ULift.{1, 0} (Fin 1)) :=
      CategoryTheory.SimplicialThickening.mk (ULift.up 0)
    exact congrArg (fun F ↦ F.obj z) e.src_eq
  · let z : CategoryTheory.SimplicialThickening (ULift.{1, 0} (Fin 1)) :=
      CategoryTheory.SimplicialThickening.mk (ULift.up 0)
    exact congrArg (fun F ↦ F.obj z) e.tgt_eq

private theorem directDGULiftZeroEdge_subsingleton :
    Subsingleton (SSet.Edge directDGULiftZeroVertex directDGULiftZeroVertex) := by
  constructor
  intro a b
  apply SSet.Edge.ext
  let hobj : ∀ i, a.edge.obj i = b.edge.obj i := fun i ↦
    (directDGULiftZeroEdge_obj_eq a i).trans (directDGULiftZeroEdge_obj_eq b i).symm
  refine EnrichedFunctor.ext SSet.{1} hobj ?_
  intro i j
  let Z := directDGULiftObject (0 : ComplexCategory)
  have hi : b.edge.obj i = Z := directDGULiftZeroEdge_obj_eq b i
  have hj : b.edge.obj j = Z := directDGULiftZeroEdge_obj_eq b j
  let e : (Z ⟶[SSet.{1}] Z) ≅ (b.edge.obj i ⟶[SSet.{1}] b.edge.obj j) :=
    eqToIso (congrArg₂
      (fun (X Y : DirectDGULiftSimplicialCategory) ↦ X ⟶[SSet.{1}] Y) hi.symm hj.symm)
  exact ((directDGULift_enrichedHom_fromZero_isTerminal Z).ofIso e).hom_ext _ _

private theorem directDGULiftZeroObjectTwoCell_subsingleton :
    Subsingleton (directDGULiftZeroObjectMap ⟶ directDGULiftZeroObjectMap) := by
  constructor
  intro a b
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  let : SSet.Quasicategory ((ihom terminalQCat.obj).obj directDGULiftQCat.obj) :=
    @quasicategory_ihom terminalQCat.obj directDGULiftQCat.obj directDGULiftQCat.property
  let V := (SSet.truncation 2).obj ((ihom terminalQCat.obj).obj directDGULiftQCat.obj)
  let : V.Quasicategory₂ := inferInstance
  let v : V _⦋0⦌₂ := SSet.unitHomEquiv _
    (CategoryTheory.MonoidalClosed.curry' directDGULiftZeroObjectMap.hom)
  let h : CategoryTheory.CatEnrichedOrdinary.homEquiv directDGULiftZeroObjectMap =
      SSet.Truncated.HomotopyCategory.mk v := rfl
  let aa : SSet.Truncated.HomotopyCategory.mk v ⟶ SSet.Truncated.HomotopyCategory.mk v :=
    eqToHom h.symm ≫ CategoryTheory.CatEnrichedOrdinary.Hom.base a ≫ eqToHom h
  let bb : SSet.Truncated.HomotopyCategory.mk v ⟶ SSet.Truncated.HomotopyCategory.mk v :=
    eqToHom h.symm ≫ CategoryTheory.CatEnrichedOrdinary.Hom.base b ≫ eqToHom h
  obtain ⟨ea, hea⟩ := homotopyCategory_homMk_surjective_of_quasicategory (V := V) (x := v) (y := v) aa
  obtain ⟨eb, heb⟩ := homotopyCategory_homMk_surjective_of_quasicategory (V := V) (x := v) (y := v) bb
  have he_eq : ea = eb := by
    have := directDGULiftZeroEdge_subsingleton
    let t0 : terminalQCat.obj _⦋0⦌ := DrinfeldWord.correctedQuotientDGTerminalVertex
    let p := (SSet.unitHomEquiv terminalQCat.obj).symm t0
    have : IsIso p := isIso_of_isTerminal
      (SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{1}))
      terminalIsTerminal p
    have : IsIso (internalHomPrecomp p directDGULiftQCat.obj) := by
      refine ⟨⟨internalHomPrecomp (inv p) directDGULiftQCat.obj, ?_, ?_⟩⟩
      · rw [internalHomPrecomp_comp, IsIso.inv_hom_id]; simp [internalHomPrecomp]
      · rw [internalHomPrecomp_comp, IsIso.hom_inv_id]; simp [internalHomPrecomp]
    have : IsIso (internalHomEvaluationAtVertex terminalQCat.obj directDGULiftQCat.obj t0) := by
      rw [show internalHomEvaluationAtVertex terminalQCat.obj directDGULiftQCat.obj t0 =
          internalHomPrecomp p directDGULiftQCat.obj ≫
            (CategoryTheory.MonoidalClosed.unitIsoSelf
              (C := SSet.{1}) (X := directDGULiftQCat.obj)).hom by ext U x; rfl]
      infer_instance
    apply SSet.Truncated.Edge.ext
    apply (ConcreteCategory.bijective_of_isIso
      ((internalHomEvaluationAtVertex terminalQCat.obj directDGULiftQCat.obj t0).app (op ⦋1⦌))).1
    have hv : mapVertex directDGULiftZeroObjectMap t0 = directDGULiftZeroVertex := by
      simp [mapVertex, directDGULiftZeroObjectMap, SSet.const]
    let ea0 : SSet.Edge directDGULiftZeroVertex directDGULiftZeroVertex :=
      SSet.Edge.castEndpoints hv.symm hv.symm (internalHomEdgeApp (SSet.Edge.ofTruncated ea) t0)
    let eb0 : SSet.Edge directDGULiftZeroVertex directDGULiftZeroVertex :=
      SSet.Edge.castEndpoints hv.symm hv.symm (internalHomEdgeApp (SSet.Edge.ofTruncated eb) t0)
    have h0 : ea0 = eb0 := Subsingleton.elim _ _
    have h1 := congrArg SSet.Edge.edge h0
    simpa only [ea0, eb0, SSet.Edge.castEndpoints_edge, internalHomEdgeApp, SSet.Edge.map_edge,
      SSet.Edge.ofTruncated_edge]
      using h1
  have hab : aa = bb := by rw [← hea, ← heb, he_eq]
  apply (cancel_epi (eqToHom h.symm)).1
  apply (cancel_mono (eqToHom h)).1
  simpa only [Category.assoc, aa, bb] using hab

/-- The pointed structure on `directDGULiftQCat`. -/
noncomputable def directDGULiftPointedStructure : PointedStructure directDGULiftQCat where
  zeroObject := directDGULiftZeroObjectMap
  initialAdjunction :=
    { unit := eqToHom directDGULiftZeroObjectMap_comp_toTerminal.symm
      counit := directDGULiftZeroToIdentityTwoCell
      left_triangle := directDGULiftZeroObjectTwoCell_subsingleton.elim _ _
      right_triangle := (DrinfeldWord.qcatTwoCellToTerminal_subsingleton directDGULiftQCat _ _).elim _ _ }
  terminalAdjunction :=
    { unit := directDGULiftIdentityToZeroTwoCell
      counit := eqToHom directDGULiftZeroObjectMap_comp_toTerminal
      left_triangle := (DrinfeldWord.qcatTwoCellToTerminal_subsingleton directDGULiftQCat _ _).elim _ _
      right_triangle := directDGULiftZeroObjectTwoCell_subsingleton.elim _ _ }

/-- **Pointed structure on `directDGHomotopyCoherentNerveQCat`** (`K^b(MetrizableLCA)`). -/
noncomputable def directDGPointedStructure :
    PointedStructure directDGHomotopyCoherentNerveQCat :=
  PointedStructure.ofBicategoricalEquivalence directDGULiftPointedStructure
    (reverseBicategoricalEquivalence directDGHomotopyCoherentNerveQCatEquivULift)

end DirectDGPointed

/-! ### Part 4: Binary and finite discrete products/coproducts on `directDGHomotopyCoherentNerveQCat` -/

section DirectDGBiproducts

local instance directDGBiprodComplexCategoryHasBinaryBiproducts :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

local instance directDGBiprodQCatHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

local instance directDG_homObj_addCommGroup
    (X Y : DirectDGSimplicialCategory) (U : SimplexCategoryᵒᵖ) :
    AddCommGroup ((X ⟶[SSet.{0}] Y).obj U) :=
  (((show DirectDGSimplicialModuleCategoryOp from X) ⟶[DirectZSimp]
    (show DirectDGSimplicialModuleCategoryOp from Y)).obj U).isAddCommGroup

private theorem directDG_forget_μ_apply
    (M N : ModuleCat.{0} ℤ) (a : M) (b : N) :
    Functor.LaxMonoidal.μ (forget (ModuleCat.{0} ℤ)) M N (a, b) =
      a ⊗ₜ[ℤ] b := by
  have hμ := ModuleCat.FreeMonoidal.μIso_inv_freeMk (R := ℤ)
    (X := (M : Type 0)) (Y := (N : Type 0)) (a, b)
  have hstep := congrArg ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
    ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom) hμ
  change ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
      ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom)
    ((ModuleCat.FreeMonoidal.μIso ℤ (ToType M) (ToType N)).inv.hom
      (ModuleCat.freeMk (a, b))) = a ⊗ₜ[ℤ] b
  rw [hstep]
  change (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a)
      ⊗ₜ[ℤ]
    (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) =
    a ⊗ₜ[ℤ] b
  have ha : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a) = a := by
    change Finsupp.linearCombination ℤ (fun x : M ↦ x) (Finsupp.single a 1) = a
    rw [Finsupp.linearCombination_single, one_smul]
  have hb : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) = b := by
    change Finsupp.linearCombination ℤ (fun x : N ↦ x) (Finsupp.single b 1) = b
    rw [Finsupp.linearCombination_single, one_smul]
  rw [ha, hb]

/-- Bilinearity of enriched composition in `DirectDGSimplicialCategory` at any simplicial degree. -/
private lemma directDG_eComp_add_left {X Y Z : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ)
    (f₁ f₂ : (X ⟶[SSet.{0}] Y).obj U) (g : (Y ⟶[SSet.{0}] Z).obj U) :
    (eComp SSet.{0} X Y Z).app U (f₁ + f₂, g) =
      (eComp SSet.{0} X Y Z).app U (f₁, g) + (eComp SSet.{0} X Y Z).app U (f₂, g) := by
  have hμ : ∀ (u : (X ⟶[SSet.{0}] Y).obj U) (v : (Y ⟶[SSet.{0}] Z).obj U),
      (eComp SSet.{0} X Y Z).app U (u, v) =
        ((eComp DirectZSimp (show DirectDGSimplicialModuleCategoryOp from X)
          (show DirectDGSimplicialModuleCategoryOp from Y)
          (show DirectDGSimplicialModuleCategoryOp from Z)).app U).hom (u ⊗ₜ[ℤ] v) := by
    intro u v
    change ((eComp DirectZSimp (show DirectDGSimplicialModuleCategoryOp from X)
      (show DirectDGSimplicialModuleCategoryOp from Y)
      (show DirectDGSimplicialModuleCategoryOp from Z)).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{0} ℤ)) _ _ (u, v)) = _
    rw [directDG_forget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.add_tmul, map_add]

private lemma directDG_eComp_add_right {X Y Z : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet.{0}] Y).obj U) (g₁ g₂ : (Y ⟶[SSet.{0}] Z).obj U) :
    (eComp SSet.{0} X Y Z).app U (f, g₁ + g₂) =
      (eComp SSet.{0} X Y Z).app U (f, g₁) + (eComp SSet.{0} X Y Z).app U (f, g₂) := by
  have hμ : ∀ (u : (X ⟶[SSet.{0}] Y).obj U) (v : (Y ⟶[SSet.{0}] Z).obj U),
      (eComp SSet.{0} X Y Z).app U (u, v) =
        ((eComp DirectZSimp (show DirectDGSimplicialModuleCategoryOp from X)
          (show DirectDGSimplicialModuleCategoryOp from Y)
          (show DirectDGSimplicialModuleCategoryOp from Z)).app U).hom (u ⊗ₜ[ℤ] v) := by
    intro u v
    change ((eComp DirectZSimp (show DirectDGSimplicialModuleCategoryOp from X)
      (show DirectDGSimplicialModuleCategoryOp from Y)
      (show DirectDGSimplicialModuleCategoryOp from Z)).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{0} ℤ)) _ _ (u, v)) = _
    rw [directDG_forget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.tmul_add, map_add]

private lemma directDG_eComp_zero_left {X Y Z : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (g : (Y ⟶[SSet.{0}] Z).obj U) :
    (eComp SSet.{0} X Y Z).app U (0, g) = 0 := by
  have h := directDG_eComp_add_left U (0 : (X ⟶[SSet.{0}] Y).obj U) 0 g
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma directDG_eComp_zero_right {X Y Z : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet.{0}] Y).obj U) :
    (eComp SSet.{0} X Y Z).app U (f, 0) = 0 := by
  have h := directDG_eComp_add_right U f (0 : (Y ⟶[SSet.{0}] Z).obj U) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Enriched composition in `DirectDGSimplicialCategory` is associative elementwise. -/
private lemma sset_enriched_eComp_assoc {C : Type*} [EnrichedCategory SSet.{0} C]
    {W X Y Z : C} (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet.{0}] X).obj U) (g : (X ⟶[SSet.{0}] Y).obj U)
    (h : (Y ⟶[SSet.{0}] Z).obj U) :
    (eComp SSet.{0} W Y Z).app U ((eComp SSet.{0} W X Y).app U (f, g), h) =
      (eComp SSet.{0} W X Z).app U (f, (eComp SSet.{0} X Y Z).app U (g, h)) :=
  congrArg (fun k ↦ k.app U (f, (g, h))) (e_assoc SSet.{0} W X Y Z)

private lemma directDG_eComp_assoc {W X Y Z : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet.{0}] X).obj U) (g : (X ⟶[SSet.{0}] Y).obj U)
    (h : (Y ⟶[SSet.{0}] Z).obj U) :
    (eComp SSet.{0} W Y Z).app U ((eComp SSet.{0} W X Y).app U (f, g), h) =
      (eComp SSet.{0} W X Z).app U (f, (eComp SSet.{0} X Y Z).app U (g, h)) := by
  exact sset_enriched_eComp_assoc U f g h

private lemma directDG_eComp_id_left {X Y : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet.{0}] Y).obj U) :
    (eComp SSet.{0} X X Y).app U ((eId SSet.{0} X).app U PUnit.unit, f) = f := by
  have h1 := congrArg (fun t ↦ (t.app U) f) (e_id_comp SSet.{0} X Y)
  exact h1

private lemma directDG_eComp_id_right {X Y : DirectDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet.{0}] Y).obj U) :
    (eComp SSet.{0} X Y Y).app U (f, (eId SSet.{0} Y).app U PUnit.unit) = f := by
  have h1 := congrArg (fun t ↦ (t.app U) f) (e_comp_id SSet.{0} X Y)
  exact h1

private lemma directDG_eComp_naturality {X Y Z : DirectDGSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V)
    (a : (X ⟶[SSet.{0}] Y).obj U) (b : (Y ⟶[SSet.{0}] Z).obj U) :
    (X ⟶[SSet.{0}] Z).map α ((eComp SSet.{0} X Y Z).app U (a, b)) =
      (eComp SSet.{0} X Y Z).app V
        ((X ⟶[SSet.{0}] Y).map α a, (Y ⟶[SSet.{0}] Z).map α b) := by
  have h := congrArg (fun t ↦ t (a, b)) ((eComp SSet.{0} X Y Z).naturality α)
  exact h.symm

/-- The simplicial element representing a strict chain map `f : K ⟶ L` at degree `U`. -/
private def directDGMorphismSimplex {K L : ComplexCategory} (f : K ⟶ L)
    (U : SimplexCategoryᵒᵖ) :
    (directDGObject K ⟶[SSet.{0}] directDGObject L).obj U :=
  (eHomEquiv SSet.{0} (directDGMorphism f)).app U PUnit.unit

private lemma directDGMorphismSimplex_naturality {K L : ComplexCategory} (f : K ⟶ L)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) :
    (directDGObject K ⟶[SSet.{0}] directDGObject L).map α (directDGMorphismSimplex f U) =
      directDGMorphismSimplex f V := by
  exact (ConcreteCategory.congr_hom
    ((eHomEquiv SSet.{0} (directDGMorphism f)).naturality α) PUnit.unit).symm

private lemma directDGMorphismSimplex_id (K : ComplexCategory) (U : SimplexCategoryᵒᵖ) :
    directDGMorphismSimplex (𝟙 K) U = (eId SSet.{0} (directDGObject K)).app U PUnit.unit := by
  rw [directDGMorphismSimplex, directDGMorphism_id, eHomEquiv_id]

private lemma directDGMorphismSimplex_comp {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) (U : SimplexCategoryᵒᵖ) :
    (eComp SSet.{0} (directDGObject K) (directDGObject L) (directDGObject M)).app U
        (directDGMorphismSimplex f U, directDGMorphismSimplex g U) =
      directDGMorphismSimplex (f ≫ g) U := by
  have hc := congrArg (fun t ↦ (t.app U) PUnit.unit)
    (eHomEquiv_comp SSet.{0} (directDGMorphism f) (directDGMorphism g))
  have hfg : directDGMorphism (f ≫ g) = directDGMorphism f ≫ directDGMorphism g :=
    directDGMorphism_comp f g
  change _ = ((eHomEquiv SSet.{0} (directDGMorphism (f ≫ g))).app U) PUnit.unit
  rw [hfg]
  exact hc.symm

private lemma directDGMorphismSimplex_zero (K L : ComplexCategory) (U : SimplexCategoryᵒᵖ) :
    directDGMorphismSimplex (0 : K ⟶ L) U = 0 := by
  have h0 : (0 : K ⟶ L) = (0 : K ⟶ (0 : ComplexCategory)) ≫ (0 : (0 : ComplexCategory) ⟶ L) := by
    simp
  rw [h0, ← directDGMorphismSimplex_comp]
  have hsub : Subsingleton ((directDGObject K ⟶[SSet.{0}] directDGObject 0).obj U) := by
    let hT := (directDGZeroEnrichedHomRepresentability K).2
    refine ⟨fun a b ↦ ?_⟩
    have hab : SSet.yonedaEquiv.symm a = SSet.yonedaEquiv.symm b := hT.hom_ext _ _
    simpa using congrArg SSet.yonedaEquiv hab
  rw [hsub.elim (directDGMorphismSimplex (0 : K ⟶ (0 : ComplexCategory)) U) 0]
  exact directDG_eComp_zero_left U _

private lemma directDGMorphismSimplex_add {K L : ComplexCategory}
    (f g : K ⟶ L) (U : SimplexCategoryᵒᵖ) :
    directDGMorphismSimplex (f + g) U =
      directDGMorphismSimplex f U + directDGMorphismSimplex g U := by
  let e0 : (directDGObject K ⟶[SSet.{0}] directDGObject L) _⦋0⦌ ≃ (K ⟶ L) :=
    dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
  have h0 : directDGMorphismSimplex (f + g) (op ⦋0⦌) =
      directDGMorphismSimplex f (op ⦋0⦌) + directDGMorphismSimplex g (op ⦋0⦌) := by
    apply e0.injective
    have hadd : ∀ (x y : (directDGObject K ⟶[SSet.{0}] directDGObject L) _⦋0⦌),
        e0 (x + y) = e0 x + e0 y := fun x y ↦ by
      have h1 : ∀ z : (DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.obj
          (dgMappingDirectZModuleChainComplex K L)) _⦋0⦌,
          e0 z = (boundedCochainComplex MetrizableLCA.{0}).fullyFaithfulι.preimage
            (dgMappingChainComplexZeroEquivHom K L
              ((zModuleAddCommGrpEquivalence.counitIso.app ((dgMappingChainComplex K L).X 0)).hom.hom
                (((HomologicalComplex.Hom.isoApp (dgMappingZModuleChainComplexIsoDirect K L) 0).inv).hom
                  (((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).inv).hom z)))) :=
        fun _ ↦ rfl
      rw [h1 (x + y), h1 x, h1 y]
      apply (boundedCochainComplex MetrizableLCA.{0}).ι.map_injective
      simp only [Functor.map_add, map_add]
      rfl
    have hval : ∀ h : K ⟶ L, e0 (directDGMorphismSimplex h (op ⦋0⦌)) = h := fun h ↦ by
      have h1 := directDGToComplexFunctor_map_directDGMorphism h
      exact h1
    rw [hadd, hval (f + g), hval f, hval g]
  let α : op ⦋0⦌ ⟶ U := (SimplexCategory.const U.unop ⦋0⦌ 0).op
  rw [← directDGMorphismSimplex_naturality (f + g) α,
    ← directDGMorphismSimplex_naturality f α,
    ← directDGMorphismSimplex_naturality g α, h0]
  exact map_add ((dgMappingDirectZModuleSimplicialModule K L).map α).hom _ _

/-- Product simplicial category `DirectDGULiftSimplicialCategory × DirectDGULiftSimplicialCategory`. -/
abbrev DirectDGULiftProductSimplicialCategory :=
  SimplicialCategoryProduct DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory

private lemma sset_hom_ext {A B : SSet.{1}} {f g : A ⟶ B}
    (h : ∀ (U : SimplexCategoryᵒᵖ) (x : A.obj U), f.app U x = g.app U x) : f = g := by
  apply CategoryTheory.NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  exact h U

private lemma sset_tensorHom_app_apply {A B C D : SSet.{1}}
    (f : A ⟶ B) (g : C ⟶ D) (U : SimplexCategoryᵒᵖ) (a : A.obj U) (c : C.obj U) :
    (f ⊗ₘ g).app U (a, c) = (f.app U a, g.app U c) := rfl

private lemma typeCat_ofHom_apply {α β : Type 1} (f : α → β) (x : α) :
    (↾f : α ⟶ β) x = f x := rfl

private lemma sset_lift_app {A B C : SSet.{1}} (f : A ⟶ B) (g : A ⟶ C)
    (U : SimplexCategoryᵒᵖ) (a : A.obj U) :
    (CartesianMonoidalCategory.lift f g).app U a = (f.app U a, g.app U a) := rfl

private lemma sset_braiding_app {A B : SSet.{1}} (U : SimplexCategoryᵒᵖ)
    (a : A.obj U) (b : B.obj U) :
    (β_ A B).hom.app U (a, b) = (b, a) := rfl

private lemma ssetCentralUnit_beta_app {A : SSet.{1}} (U : SimplexCategoryᵒᵖ)
    (x : SSetCentralUnit.1.obj U) (a : A.obj U) :
    (SSetCentralUnit.snd.β A).hom.app U (x, a) = (a, x) := rfl

private lemma sset_leftUnitor_inv_app {A : SSet.{1}} (U : SimplexCategoryᵒᵖ) (a : A.obj U) :
    (λ_ A).inv.app U a = (PUnit.unit, a) := rfl

private abbrev directDGULiftUnderlying (X : DirectDGULiftSimplicialCategory) : ComplexCategory :=
  (show DirectDGSimplicialModuleCategory from X.unop).unop

private lemma directDGULiftUnderlying_object (K : ComplexCategory) :
    directDGULiftUnderlying (directDGULiftObject K) = K := rfl

private lemma directDGULift_eId_app (X : DirectDGULiftSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eId SSet.{1} X).app U x =
      ULift.up ((eId SSet.{0} (directDGObject (directDGULiftUnderlying X))).app U PUnit.unit) :=
  rfl

private lemma directDGULift_eComp_app (X Y Z : DirectDGULiftSimplicialCategory)
    (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet.{1}] Y).obj U) (b : (Y ⟶[SSet.{1}] Z).obj U) :
    (eComp SSet.{1} X Y Z).app U (a, b) =
      ULift.up ((eComp SSet.{0} (directDGObject (directDGULiftUnderlying X))
        (directDGObject (directDGULiftUnderlying Y))
        (directDGObject (directDGULiftUnderlying Z))).app U (a.down, b.down)) :=
  rfl

private lemma directDGULift_homMap_app {X Y : DirectDGULiftSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) (f : (X ⟶[SSet.{1}] Y).obj U) :
    (X ⟶[SSet.{1}] Y).map α f =
      ULift.up ((directDGObject (directDGULiftUnderlying X) ⟶[SSet.{0}]
        directDGObject (directDGULiftUnderlying Y)).map α f.down) :=
  rfl

private lemma directDGULiftProd_homMap_app {P Q : DirectDGULiftProductSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) (p : (P ⟶[SSet.{1}] Q).obj U) :
    (P ⟶[SSet.{1}] Q).map α p =
      ((P.1 ⟶[SSet.{1}] Q.1).map α p.1, (P.2 ⟶[SSet.{1}] Q.2).map α p.2) :=
  rfl

private lemma directDGULiftProd_eId_app (P : DirectDGULiftProductSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eId SSet.{1} P).app U x =
      ((eId SSet.{1} P.1).app U x, (eId SSet.{1} P.2).app U x) :=
  rfl

private lemma directDGULiftProd_eComp_app (P Q R : DirectDGULiftProductSimplicialCategory)
    (U : SimplexCategoryᵒᵖ)
    (f₁ : (P.1 ⟶[SSet.{1}] Q.1).obj U) (f₂ : (P.2 ⟶[SSet.{1}] Q.2).obj U)
    (g₁ : (Q.1 ⟶[SSet.{1}] R.1).obj U) (g₂ : (Q.2 ⟶[SSet.{1}] R.2).obj U) :
    (eComp SSet.{1} P Q R).app U ((f₁, f₂), (g₁, g₂)) =
      ((eComp SSet.{1} P.1 Q.1 R.1).app U (f₁, g₁),
       (eComp SSet.{1} P.2 Q.2 R.2).app U (f₂, g₂)) :=
  rfl

/-- The binary biproduct object in `DirectDGULiftSimplicialCategory`. -/
private def directDGULiftBiprodObj
    (P : DirectDGULiftProductSimplicialCategory) :
    DirectDGULiftSimplicialCategory :=
  directDGULiftObject
    (Limits.biprod
      (show DirectDGSimplicialModuleCategory from P.1.unop).unop
      (show DirectDGSimplicialModuleCategory from P.2.unop).unop)

/-- Elementwise formula for `directDGULiftBiprodHomMap` on `SSet.{0}` simplices. -/
private def directDGBiprodSimplexFormula
    {K₁ K₂ L₁ L₂ : ComplexCategory} (U : SimplexCategoryᵒᵖ)
    (f₁ : (directDGObject K₁ ⟶[SSet.{0}] directDGObject L₁).obj U)
    (f₂ : (directDGObject K₂ ⟶[SSet.{0}] directDGObject L₂).obj U) :
    (directDGObject (K₁ ⊞ K₂) ⟶[SSet.{0}] directDGObject (L₁ ⊞ L₂)).obj U :=
  (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₁) (directDGObject (L₁ ⊞ L₂))).app U
    ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₁) (directDGObject L₁)).app U
      (directDGMorphismSimplex (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) U, f₁),
     directDGMorphismSimplex (biprod.inl : L₁ ⟶ L₁ ⊞ L₂) U) +
  (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₂) (directDGObject (L₁ ⊞ L₂))).app U
    ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₂) (directDGObject L₂)).app U
      (directDGMorphismSimplex (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) U, f₂),
     directDGMorphismSimplex (biprod.inr : L₂ ⟶ L₁ ⊞ L₂) U)

private lemma directDG_homObj_map_add {X Y : DirectDGSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V)
    (a b : (X ⟶[SSet.{0}] Y).obj U) :
    (X ⟶[SSet.{0}] Y).map α (a + b) = (X ⟶[SSet.{0}] Y).map α a + (X ⟶[SSet.{0}] Y).map α b :=
  map_add (((show DirectDGSimplicialModuleCategoryOp from X) ⟶[DirectZSimp]
    (show DirectDGSimplicialModuleCategoryOp from Y)).map α).hom a b

/-- Enriched hom map of the binary biproduct functor on `DirectDGULiftSimplicialCategory`:
sends `(f₁, f₂)` to `(fst ≫ f₁ ≫ inl) + (snd ≫ f₂ ≫ inr)`. -/
private def directDGULiftBiprodHomMap
    (P Q : DirectDGULiftProductSimplicialCategory) :
    (P ⟶[SSet.{1}] Q) ⟶ (directDGULiftBiprodObj P ⟶[SSet.{1}] directDGULiftBiprodObj Q) := by
  let K₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.1.unop).unop
  let K₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.2.unop).unop
  let L₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.1.unop).unop
  let L₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.2.unop).unop
  refine
    { app := fun U ↦ ↾fun p ↦ ULift.up
        (directDGBiprodSimplexFormula U p.1.down p.2.down)
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p
        rcases p with ⟨⟨f₁⟩, ⟨f₂⟩⟩
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          directDGULiftProd_homMap_app, directDGULift_homMap_app,
          directDGULift_homMap_app, directDGULift_homMap_app,
          typeCat_ofHom_apply, typeCat_ofHom_apply]
        apply congrArg ULift.up
        simp only [directDGBiprodSimplexFormula, directDGULiftBiprodObj, directDGULiftUnderlying_object]
        rw [directDG_homObj_map_add]
        congr 1
        · symm
          rw [directDG_eComp_naturality (X := directDGObject (K₁ ⊞ K₂))
            (Y := directDGObject L₁) (Z := directDGObject (L₁ ⊞ L₂)) α,
            directDG_eComp_naturality (X := directDGObject (K₁ ⊞ K₂))
            (Y := directDGObject K₁) (Z := directDGObject L₁) α,
            directDGMorphismSimplex_naturality biprod.fst α,
            directDGMorphismSimplex_naturality biprod.inl α]
        · symm
          rw [directDG_eComp_naturality (X := directDGObject (K₁ ⊞ K₂))
            (Y := directDGObject L₂) (Z := directDGObject (L₁ ⊞ L₂)) α,
            directDG_eComp_naturality (X := directDGObject (K₁ ⊞ K₂))
            (Y := directDGObject K₂) (Z := directDGObject L₂) α,
            directDGMorphismSimplex_naturality biprod.snd α,
            directDGMorphismSimplex_naturality biprod.inr α]
        }

private lemma directDGULiftBiprodHomMap_app
    (P Q : DirectDGULiftProductSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (p : (P ⟶[SSet.{1}] Q).obj U) :
    (directDGULiftBiprodHomMap P Q).app U p =
      ULift.up (directDGBiprodSimplexFormula U p.1.down p.2.down) :=
  rfl

/-- The strict simplicially enriched binary biproduct functor `⊞ : C × C ⟶ C` on
`DirectDGULiftSimplicialCategory`. -/
noncomputable def directDGULiftBiprodEnrichedFunctor :
    EnrichedFunctor SSet.{1}
      DirectDGULiftProductSimplicialCategory
      DirectDGULiftSimplicialCategory where
  obj := directDGULiftBiprodObj
  map := directDGULiftBiprodHomMap
  map_id P := by
    apply sset_hom_ext; intro U x
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      directDGULiftProd_eId_app, directDGULiftBiprodHomMap_app,
      directDGULift_eId_app, directDGULift_eId_app, directDGULift_eId_app]
    apply congrArg ULift.up
    dsimp only [directDGBiprodSimplexFormula, directDGULiftBiprodObj, directDGULiftObject,
      directDGULiftUnderlying]
    rw [directDG_eComp_id_right, directDG_eComp_id_right,
      directDGMorphismSimplex_comp, directDGMorphismSimplex_comp,
      ← directDGMorphismSimplex_add, biprod.total, directDGMorphismSimplex_id]
    rfl
  map_comp P Q R := by
    apply sset_hom_ext; intro U p
    rcases p with ⟨⟨⟨f₁⟩, ⟨f₂⟩⟩, ⟨⟨g₁⟩, ⟨g₂⟩⟩⟩
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply,
      directDGULiftProd_eComp_app, directDGULiftBiprodHomMap_app,
      sset_tensorHom_app_apply, directDGULiftBiprodHomMap_app,
      directDGULiftBiprodHomMap_app, directDGULift_eComp_app,
      directDGULift_eComp_app, directDGULift_eComp_app]
    apply congrArg ULift.up
    simp only [directDGBiprodSimplexFormula, directDGULiftBiprodObj, directDGULiftUnderlying_object]
    let K₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.1.unop).unop
    let K₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.2.unop).unop
    let L₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.1.unop).unop
    let L₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.2.unop).unop
    let M₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from R.1.unop).unop
    let M₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from R.2.unop).unop
    set A₁ := (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₁) (directDGObject (L₁ ⊞ L₂))).app U
      ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₁) (directDGObject L₁)).app U
        (directDGMorphismSimplex (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) U, f₁),
       directDGMorphismSimplex (biprod.inl : L₁ ⟶ L₁ ⊞ L₂) U)
    set A₂ := (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₂) (directDGObject (L₁ ⊞ L₂))).app U
      ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₂) (directDGObject L₂)).app U
        (directDGMorphismSimplex (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) U, f₂),
       directDGMorphismSimplex (biprod.inr : L₂ ⟶ L₁ ⊞ L₂) U)
    set B₁ := (eComp SSet.{0} (directDGObject (L₁ ⊞ L₂)) (directDGObject M₁) (directDGObject (M₁ ⊞ M₂))).app U
      ((eComp SSet.{0} (directDGObject (L₁ ⊞ L₂)) (directDGObject L₁) (directDGObject M₁)).app U
        (directDGMorphismSimplex (biprod.fst : L₁ ⊞ L₂ ⟶ L₁) U, g₁),
       directDGMorphismSimplex (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) U)
    set B₂ := (eComp SSet.{0} (directDGObject (L₁ ⊞ L₂)) (directDGObject M₂) (directDGObject (M₁ ⊞ M₂))).app U
      ((eComp SSet.{0} (directDGObject (L₁ ⊞ L₂)) (directDGObject L₂) (directDGObject M₂)).app U
        (directDGMorphismSimplex (biprod.snd : L₁ ⊞ L₂ ⟶ L₂) U, g₂),
       directDGMorphismSimplex (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) U)
    rw [directDG_eComp_add_left, directDG_eComp_add_right, directDG_eComp_add_right]
    have h11 : (eComp SSet.{0} _ _ _).app U (A₁, B₁) =
        (eComp SSet.{0} _ _ _).app U
          ((eComp SSet.{0} _ _ _).app U
            (directDGMorphismSimplex (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) U,
             (eComp SSet.{0} (directDGObject K₁) (directDGObject L₁) (directDGObject M₁)).app U (f₁, g₁)),
           directDGMorphismSimplex (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) U) := by
      dsimp only [A₁, B₁]
      rw [← directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject (L₁ ⊞ L₂)) (Y := directDGObject M₁) (Z := directDGObject (M₁ ⊞ M₂)),
        directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject L₁) (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject M₁),
        ← directDG_eComp_assoc (W := directDGObject L₁)
          (X := directDGObject (L₁ ⊞ L₂)) (Y := directDGObject L₁) (Z := directDGObject M₁),
        directDGMorphismSimplex_comp, biprod.inl_fst, directDGMorphismSimplex_id,
        directDG_eComp_id_left,
        ← directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject K₁) (Y := directDGObject L₁) (Z := directDGObject M₁),
        directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject K₁) (Y := directDGObject L₁) (Z := directDGObject M₁)]
    have h22 : (eComp SSet.{0} _ _ _).app U (A₂, B₂) =
        (eComp SSet.{0} _ _ _).app U
          ((eComp SSet.{0} _ _ _).app U
            (directDGMorphismSimplex (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) U,
             (eComp SSet.{0} (directDGObject K₂) (directDGObject L₂) (directDGObject M₂)).app U (f₂, g₂)),
           directDGMorphismSimplex (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) U) := by
      dsimp only [A₂, B₂]
      rw [← directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject (L₁ ⊞ L₂)) (Y := directDGObject M₂) (Z := directDGObject (M₁ ⊞ M₂)),
        directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject L₂) (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject M₂),
        ← directDG_eComp_assoc (W := directDGObject L₂)
          (X := directDGObject (L₁ ⊞ L₂)) (Y := directDGObject L₂) (Z := directDGObject M₂),
        directDGMorphismSimplex_comp, biprod.inr_snd, directDGMorphismSimplex_id,
        directDG_eComp_id_left,
        ← directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject K₂) (Y := directDGObject L₂) (Z := directDGObject M₂),
        directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
          (X := directDGObject K₂) (Y := directDGObject L₂) (Z := directDGObject M₂)]
    have h12 : (eComp SSet.{0} _ _ _).app U (A₁, B₂) = 0 := by
      dsimp only [A₁, B₂]
      rw [← directDG_eComp_assoc, directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
        (X := directDGObject L₁) (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject M₂),
        ← directDG_eComp_assoc (W := directDGObject L₁) (X := directDGObject (L₁ ⊞ L₂))
          (Y := directDGObject L₂) (Z := directDGObject M₂),
        directDGMorphismSimplex_comp, biprod.inl_snd, directDGMorphismSimplex_zero,
        directDG_eComp_zero_left, directDG_eComp_zero_right, directDG_eComp_zero_left]
    have h21 : (eComp SSet.{0} _ _ _).app U (A₂, B₁) = 0 := by
      dsimp only [A₂, B₁]
      rw [← directDG_eComp_assoc, directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂))
        (X := directDGObject L₂) (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject M₁),
        ← directDG_eComp_assoc (W := directDGObject L₂) (X := directDGObject (L₁ ⊞ L₂))
          (Y := directDGObject L₁) (Z := directDGObject M₁),
        directDGMorphismSimplex_comp, biprod.inr_fst, directDGMorphismSimplex_zero,
        directDG_eComp_zero_left, directDG_eComp_zero_right, directDG_eComp_zero_left]
    rw [h11, h12, h21, h22, add_zero, zero_add]

private lemma sset_lift_id_app {A : SSet.{1}} (U : SimplexCategoryᵒᵖ) (a : A.obj U) :
    (CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)).app U a = (a, a) := by
  apply Prod.ext
  · change ((CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A) ≫
      CartesianMonoidalCategory.fst A A).app U a) = a
    rw [CartesianMonoidalCategory.lift_fst]; rfl
  · change ((CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A) ≫
      CartesianMonoidalCategory.snd A A).app U a) = a
    rw [CartesianMonoidalCategory.lift_snd]; rfl

/-- The diagonal enriched functor `Δ : C ⟶ C × C` on `DirectDGULiftSimplicialCategory`. -/
noncomputable def directDGULiftDiagonalEnrichedFunctor :
    EnrichedFunctor SSet.{1}
      DirectDGULiftSimplicialCategory
      DirectDGULiftProductSimplicialCategory where
  obj X := (X, X)
  map X Y := CartesianMonoidalCategory.lift (𝟙 (X ⟶[SSet.{1}] Y)) (𝟙 (X ⟶[SSet.{1}] Y))
  map_id X := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]; rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]; rfl
  map_comp X Y Z := by
    apply sset_hom_ext; intro U ⟨f, g⟩
    let P : DirectDGULiftProductSimplicialCategory := (X, X)
    let Q : DirectDGULiftProductSimplicialCategory := (Y, Y)
    let R : DirectDGULiftProductSimplicialCategory := (Z, Z)
    change (CartesianMonoidalCategory.lift (𝟙 (X ⟶[SSet.{1}] Z)) (𝟙 (X ⟶[SSet.{1}] Z))).app U
        ((eComp SSet.{1} X Y Z).app U (f, g)) =
      (eComp SSet.{1} P Q R).app U
        (((CartesianMonoidalCategory.lift (𝟙 (X ⟶[SSet.{1}] Y)) (𝟙 (X ⟶[SSet.{1}] Y))).app U f),
         ((CartesianMonoidalCategory.lift (𝟙 (Y ⟶[SSet.{1}] Z)) (𝟙 (Y ⟶[SSet.{1}] Z))).app U g))
    rw [sset_lift_id_app, sset_lift_id_app, sset_lift_id_app, directDGULiftProd_eComp_app]

/-- Lift a strict chain map `f : K ⟶ L` to a `SSet.{1}` point `𝟙_ SSet.{1} ⟶ (K ⟶[SSet.{1}] L)`. -/
private def directDGULiftMorphismPoint {K L : ComplexCategory} (f : K ⟶ L) :
    SSetCentralUnit.1 ⟶ (directDGULiftObject K ⟶[SSet.{1}] directDGULiftObject L) :=
  { app := fun U ↦ ↾fun _ ↦ ULift.up (directDGMorphismSimplex f U)
    naturality := fun _ _ α ↦ by
      ext _
      exact congrArg ULift.up (directDGMorphismSimplex_naturality f α).symm }

private lemma directDGULiftMorphismPoint_app {K L : ComplexCategory} (f : K ⟶ L)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (directDGULiftMorphismPoint f).app U x = ULift.up (directDGMorphismSimplex f U) := rfl

private def directDGULiftMorphism {K L : ComplexCategory} (f : K ⟶ L) :
    directDGULiftObject K ⟶ directDGULiftObject L :=
  (eHomEquiv SSet.{1}).symm (directDGULiftMorphismPoint f)

private lemma directDGULift_eHomEquiv_morphism {K L : ComplexCategory} (f : K ⟶ L) :
    eHomEquiv SSet.{1} (directDGULiftMorphism f) = directDGULiftMorphismPoint f :=
  Equiv.apply_symm_apply _ _

private lemma directDGULift_eHomWhiskerLeft_morphism_app
    {X Y Z : DirectDGULiftSimplicialCategory}
    (g : directDGULiftUnderlying Y ⟶ directDGULiftUnderlying Z) (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet.{1}] Y).obj U) :
    (eHomWhiskerLeft SSet.{1} X (show Y ⟶ Z from directDGULiftMorphism g)).app U f =
      ULift.up ((eComp SSet.{0} (directDGObject (directDGULiftUnderlying X))
        (directDGObject (directDGULiftUnderlying Y))
        (directDGObject (directDGULiftUnderlying Z))).app U (f.down, directDGMorphismSimplex g U)) := by
  change (eComp SSet.{1} X Y Z).app U
    (f, (eHomEquiv SSet.{1} (directDGULiftMorphism g)).app U PUnit.unit) = _
  rw [directDGULift_eHomEquiv_morphism, directDGULift_eComp_app]
  rfl

private lemma directDGULift_eHomWhiskerRight_morphism_app
    {X Y Z : DirectDGULiftSimplicialCategory}
    (f : directDGULiftUnderlying X ⟶ directDGULiftUnderlying Y) (U : SimplexCategoryᵒᵖ)
    (g : (Y ⟶[SSet.{1}] Z).obj U) :
    (eHomWhiskerRight SSet.{1} (show X ⟶ Y from directDGULiftMorphism f) Z).app U g =
      ULift.up ((eComp SSet.{0} (directDGObject (directDGULiftUnderlying X))
        (directDGObject (directDGULiftUnderlying Y))
        (directDGObject (directDGULiftUnderlying Z))).app U
          (directDGMorphismSimplex f U, g.down)) := by
  change (eComp SSet.{1} X Y Z).app U
    ((eHomEquiv SSet.{1} (directDGULiftMorphism f)).app U PUnit.unit, g) = _
  rw [directDGULift_eHomEquiv_morphism, directDGULift_eComp_app]
  rfl

private def directDGULiftProdMorphism {P Q : DirectDGULiftProductSimplicialCategory}
    (f₁ : P.1 ⟶ Q.1) (f₂ : P.2 ⟶ Q.2) : P ⟶ Q :=
  (eHomEquiv SSet.{1}).symm
    (CartesianMonoidalCategory.lift (eHomEquiv SSet.{1} f₁) (eHomEquiv SSet.{1} f₂))

private lemma directDGULiftProd_eHomWhiskerLeft_app
    {P Q R : DirectDGULiftProductSimplicialCategory}
    (g₁ : Q.1 ⟶ R.1) (g₂ : Q.2 ⟶ R.2) (U : SimplexCategoryᵒᵖ)
    (f₁ : (P.1 ⟶[SSet.{1}] Q.1).obj U) (f₂ : (P.2 ⟶[SSet.{1}] Q.2).obj U) :
    (eHomWhiskerLeft SSet.{1} P (directDGULiftProdMorphism g₁ g₂)).app U (f₁, f₂) =
      ((eHomWhiskerLeft SSet.{1} P.1 g₁).app U f₁,
       (eHomWhiskerLeft SSet.{1} P.2 g₂).app U f₂) := by
  change (eComp SSet.{1} P Q R).app U
    ((f₁, f₂), (eHomEquiv SSet.{1} (directDGULiftProdMorphism g₁ g₂)).app U PUnit.unit) = _
  dsimp only [directDGULiftProdMorphism]
  rw [Equiv.apply_symm_apply]
  change (eComp SSet.{1} P Q R).app U
    ((f₁, f₂), ((eHomEquiv SSet.{1} g₁).app U PUnit.unit, (eHomEquiv SSet.{1} g₂).app U PUnit.unit)) = _
  exact directDGULiftProd_eComp_app P Q R U f₁ f₂ _ _

private lemma directDGULiftProd_eHomWhiskerRight_app
    {P Q R : DirectDGULiftProductSimplicialCategory}
    (f₁ : P.1 ⟶ Q.1) (f₂ : P.2 ⟶ Q.2) (U : SimplexCategoryᵒᵖ)
    (g₁ : (Q.1 ⟶[SSet.{1}] R.1).obj U) (g₂ : (Q.2 ⟶[SSet.{1}] R.2).obj U) :
    (eHomWhiskerRight SSet.{1} (directDGULiftProdMorphism f₁ f₂) R).app U (g₁, g₂) =
      ((eHomWhiskerRight SSet.{1} f₁ R.1).app U g₁,
       (eHomWhiskerRight SSet.{1} f₂ R.2).app U g₂) := by
  change (eComp SSet.{1} P Q R).app U
    ((eHomEquiv SSet.{1} (directDGULiftProdMorphism f₁ f₂)).app U PUnit.unit, (g₁, g₂)) = _
  dsimp only [directDGULiftProdMorphism]
  rw [Equiv.apply_symm_apply]
  change (eComp SSet.{1} P Q R).app U
    (((eHomEquiv SSet.{1} f₁).app U PUnit.unit, (eHomEquiv SSet.{1} f₂).app U PUnit.unit), (g₁, g₂)) = _
  exact directDGULiftProd_eComp_app P Q R U _ _ g₁ g₂

private lemma directDGULiftMorphism_id (K : ComplexCategory) :
    directDGULiftMorphism (𝟙 K) = 𝟙 (directDGULiftObject K) := by
  apply (eHomEquiv SSet.{1}).injective
  rw [directDGULift_eHomEquiv_morphism, eHomEquiv_id]
  apply sset_hom_ext; intro U x
  change ULift.up (directDGMorphismSimplex (𝟙 K) U) =
    ULift.up ((eId SSet.{0} (directDGObject K)).app U PUnit.unit)
  exact congrArg ULift.up (directDGMorphismSimplex_id K U)

private lemma directDGULiftMorphism_comp {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    directDGULiftMorphism f ≫ directDGULiftMorphism g = directDGULiftMorphism (f ≫ g) := by
  apply (eHomEquiv SSet.{1}).injective
  rw [eHomEquiv_comp, directDGULift_eHomEquiv_morphism, directDGULift_eHomEquiv_morphism,
    directDGULift_eHomEquiv_morphism]
  apply sset_hom_ext; intro U x
  change (eComp SSet.{1} (directDGULiftObject K) (directDGULiftObject L) (directDGULiftObject M)).app U
      (ULift.up (directDGMorphismSimplex f U), ULift.up (directDGMorphismSimplex g U)) =
    ULift.up (directDGMorphismSimplex (f ≫ g) U)
  rw [directDGULift_eComp_app]
  exact congrArg ULift.up (directDGMorphismSimplex_comp f g U)

private lemma directDGULiftProdMorphism_id (P : DirectDGULiftProductSimplicialCategory) :
    directDGULiftProdMorphism (𝟙 P.1) (𝟙 P.2) = 𝟙 P := by
  apply (eHomEquiv SSet.{1}).injective
  dsimp only [directDGULiftProdMorphism]
  rw [Equiv.apply_symm_apply, eHomEquiv_id]
  apply sset_hom_ext; intro U x
  change ((eHomEquiv SSet.{1} (𝟙 P.1)).app U x, (eHomEquiv SSet.{1} (𝟙 P.2)).app U x) =
    (eId SSet.{1} P).app U x
  rw [eHomEquiv_id, eHomEquiv_id, directDGULiftProd_eId_app]

private lemma directDGULiftProdMorphism_comp {P Q R : DirectDGULiftProductSimplicialCategory}
    (f₁ : P.1 ⟶ Q.1) (f₂ : P.2 ⟶ Q.2) (g₁ : Q.1 ⟶ R.1) (g₂ : Q.2 ⟶ R.2) :
    directDGULiftProdMorphism f₁ f₂ ≫ directDGULiftProdMorphism g₁ g₂ =
      directDGULiftProdMorphism (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  apply (eHomEquiv SSet.{1}).injective
  rw [eHomEquiv_comp]
  dsimp only [directDGULiftProdMorphism]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply sset_hom_ext; intro U x
  change (eComp SSet.{1} P Q R).app U
      (((eHomEquiv SSet.{1} f₁).app U x, (eHomEquiv SSet.{1} f₂).app U x),
       ((eHomEquiv SSet.{1} g₁).app U x, (eHomEquiv SSet.{1} g₂).app U x)) =
    ((eHomEquiv SSet.{1} (f₁ ≫ g₁)).app U x, (eHomEquiv SSet.{1} (f₂ ≫ g₂)).app U x)
  rw [directDGULiftProd_eComp_app, eHomEquiv_comp, eHomEquiv_comp]
  rfl

private lemma directDGULiftDiagonal_map_app (X Y : DirectDGULiftSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet.{1}] Y).obj U) :
    (directDGULiftDiagonalEnrichedFunctor.map X Y).app U f = (f, f) :=
  sset_lift_id_app U f

private lemma directDGULift_targetMapHom_diagonal {X Y : DirectDGULiftSimplicialCategory}
    (f : X ⟶ Y) :
    EnrichedMappingCylinder.targetMapHom directDGULiftDiagonalEnrichedFunctor f =
      directDGULiftProdMorphism
        (P := directDGULiftDiagonalEnrichedFunctor.obj X)
        (Q := directDGULiftDiagonalEnrichedFunctor.obj Y) f f := by
  apply (eHomEquiv SSet.{1}).injective
  dsimp only [EnrichedMappingCylinder.targetMapHom, directDGULiftProdMorphism]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply sset_hom_ext; intro U x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (directDGULiftDiagonal_map_app X Y U ((eHomEquiv SSet.{1} f).app U x)).trans
    (sset_lift_app (eHomEquiv SSet.{1} f) (eHomEquiv SSet.{1} f) U x).symm

private lemma directDGULift_targetMapHom_biprod {P Q : DirectDGULiftProductSimplicialCategory}
    (f₁ : directDGULiftUnderlying P.1 ⟶ directDGULiftUnderlying Q.1)
    (f₂ : directDGULiftUnderlying P.2 ⟶ directDGULiftUnderlying Q.2) :
    EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor
      (directDGULiftProdMorphism
        (show P.1 ⟶ Q.1 from directDGULiftMorphism f₁)
        (show P.2 ⟶ Q.2 from directDGULiftMorphism f₂)) =
      directDGULiftMorphism (biprod.map f₁ f₂) := by
  apply (eHomEquiv SSet.{1}).injective
  dsimp only [EnrichedMappingCylinder.targetMapHom, directDGULiftProdMorphism,
    directDGULiftBiprodEnrichedFunctor]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply sset_hom_ext; intro U x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [sset_lift_app, directDGULiftBiprodHomMap_app]
  have h1 : (eHomEquiv SSet.{1} (directDGULiftMorphism f₁)).app U x =
      ULift.up (directDGMorphismSimplex f₁ U) := by
    rw [directDGULift_eHomEquiv_morphism]; rfl
  have h2 : (eHomEquiv SSet.{1} (directDGULiftMorphism f₂)).app U x =
      ULift.up (directDGMorphismSimplex f₂ U) := by
    rw [directDGULift_eHomEquiv_morphism]; rfl
  refine Eq.trans ?_ (congrArg (fun t ↦ t.app U x)
    (directDGULift_eHomEquiv_morphism (biprod.map f₁ f₂))).symm
  change ULift.up (directDGBiprodSimplexFormula U
      ((eHomEquiv SSet.{1} (directDGULiftMorphism f₁)).app U x).down
      ((eHomEquiv SSet.{1} (directDGULiftMorphism f₂)).app U x).down) =
    ULift.up (directDGMorphismSimplex (biprod.map f₁ f₂) U)
  rw [h1, h2]
  apply congrArg ULift.up
  dsimp only [directDGBiprodSimplexFormula]
  rw [directDGMorphismSimplex_comp, directDGMorphismSimplex_comp,
    directDGMorphismSimplex_comp, directDGMorphismSimplex_comp,
    ← directDGMorphismSimplex_add]
  congr 1
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

/-- Unit `id ⟶ Δ ≫ ⊞` for the product adjunction `Δ ⊣ ⊞`. -/
noncomputable def directDGULiftProdUnit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory)
      (EnrichedFunctor.comp SSet.{1} directDGULiftDiagonalEnrichedFunctor directDGULiftBiprodEnrichedFunctor) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun X ↦ directDGULiftMorphism
      (biprod.lift (𝟙 (directDGULiftUnderlying X)) (𝟙 (directDGULiftUnderlying X))))
    (fun X Y ↦ by
      apply sset_hom_ext; intro U f
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id, directDGULiftBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        directDGULiftDiagonal_map_app,
        directDGULiftBiprodHomMap_app,
        directDGULift_eHomWhiskerLeft_morphism_app, directDGULift_eHomWhiskerRight_morphism_app]
      apply congrArg ULift.up
      let K := directDGULiftUnderlying X
      let L := directDGULiftUnderlying Y
      dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
        directDGULiftBiprodObj, directDGULiftUnderlying_object]
      rw [directDG_eComp_add_right,
        ← directDG_eComp_assoc (W := directDGObject K) (X := directDGObject (K ⊞ K))
            (Y := directDGObject L) (Z := directDGObject (L ⊞ L)),
        ← directDG_eComp_assoc (W := directDGObject K) (X := directDGObject (K ⊞ K))
            (Y := directDGObject K) (Z := directDGObject L),
        directDGMorphismSimplex_comp, biprod.lift_fst, directDGMorphismSimplex_id,
        directDG_eComp_id_left,
        ← directDG_eComp_assoc (W := directDGObject K) (X := directDGObject (K ⊞ K))
            (Y := directDGObject L) (Z := directDGObject (L ⊞ L)),
        ← directDG_eComp_assoc (W := directDGObject K) (X := directDGObject (K ⊞ K))
            (Y := directDGObject K) (Z := directDGObject L),
        directDGMorphismSimplex_comp, biprod.lift_snd, directDGMorphismSimplex_id,
        directDG_eComp_id_left,
        ← directDG_eComp_add_right, ← directDGMorphismSimplex_add]
      have hsum : (biprod.inl : L ⟶ L ⊞ L) + (biprod.inr : L ⟶ L ⊞ L) = biprod.lift (𝟙 L) (𝟙 L) := by
        apply biprod.hom_ext <;> simp
      rw [hsum])

/-- Counit `⊞ ≫ Δ ⟶ id` for the product adjunction `Δ ⊣ ⊞`. -/
noncomputable def directDGULiftProdCounit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.comp SSet.{1} directDGULiftBiprodEnrichedFunctor directDGULiftDiagonalEnrichedFunctor)
      (EnrichedFunctor.id SSet.{1}
        DirectDGULiftProductSimplicialCategory) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun P ↦ directDGULiftProdMorphism
      (directDGULiftMorphism (biprod.fst : directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2 ⟶
        directDGULiftUnderlying P.1))
      (directDGULiftMorphism (biprod.snd : directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2 ⟶
        directDGULiftUnderlying P.2)))
    (fun P Q ↦ by
      apply sset_hom_ext; intro U p
      rcases p with ⟨f₁, f₂⟩
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id, directDGULiftBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply,
        directDGULiftBiprodHomMap_app,
        directDGULiftDiagonal_map_app,
        directDGULiftProd_eHomWhiskerLeft_app, directDGULiftProd_eHomWhiskerRight_app,
        directDGULift_eHomWhiskerLeft_morphism_app, directDGULift_eHomWhiskerLeft_morphism_app,
        directDGULift_eHomWhiskerRight_morphism_app, directDGULift_eHomWhiskerRight_morphism_app]
      let K₁ := directDGULiftUnderlying P.1
      let K₂ := directDGULiftUnderlying P.2
      let L₁ := directDGULiftUnderlying Q.1
      let L₂ := directDGULiftUnderlying Q.2
      apply Prod.ext <;> apply congrArg ULift.up
      · dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
          directDGULiftBiprodObj, directDGULiftUnderlying_object]
        rw [directDG_eComp_add_left,
          directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂)) (X := directDGObject L₁)
            (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject L₁),
          directDGMorphismSimplex_comp, biprod.inl_fst,
          directDGMorphismSimplex_id, directDG_eComp_id_right,
          directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂)) (X := directDGObject L₂)
            (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject L₁),
          directDGMorphismSimplex_comp, biprod.inr_fst,
          directDGMorphismSimplex_zero, directDG_eComp_zero_right, add_zero]
      · dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
          directDGULiftBiprodObj, directDGULiftUnderlying_object]
        rw [directDG_eComp_add_left,
          directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂)) (X := directDGObject L₁)
            (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject L₂),
          directDGMorphismSimplex_comp, biprod.inl_snd,
          directDGMorphismSimplex_zero, directDG_eComp_zero_right, zero_add,
          directDG_eComp_assoc (W := directDGObject (K₁ ⊞ K₂)) (X := directDGObject L₂)
            (Y := directDGObject (L₁ ⊞ L₂)) (Z := directDGObject L₂),
          directDGMorphismSimplex_comp, biprod.inr_snd,
          directDGMorphismSimplex_id, directDG_eComp_id_right])

/-- Unit `id ⟶ ⊞ ≫ Δ` for the coproduct adjunction `⊞ ⊣ Δ`. -/
noncomputable def directDGULiftCoprodUnit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet.{1}
        DirectDGULiftProductSimplicialCategory)
      (EnrichedFunctor.comp SSet.{1} directDGULiftBiprodEnrichedFunctor directDGULiftDiagonalEnrichedFunctor) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun P ↦ directDGULiftProdMorphism
      (directDGULiftMorphism (biprod.inl : directDGULiftUnderlying P.1 ⟶
        directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2))
      (directDGULiftMorphism (biprod.inr : directDGULiftUnderlying P.2 ⟶
        directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2)))
    (fun P Q ↦ by
      apply sset_hom_ext; intro U p
      rcases p with ⟨f₁, f₂⟩
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id, directDGULiftBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        directDGULiftBiprodHomMap_app,
        directDGULiftDiagonal_map_app,
        directDGULiftProd_eHomWhiskerLeft_app, directDGULiftProd_eHomWhiskerRight_app,
        directDGULift_eHomWhiskerLeft_morphism_app, directDGULift_eHomWhiskerLeft_morphism_app,
        directDGULift_eHomWhiskerRight_morphism_app, directDGULift_eHomWhiskerRight_morphism_app]
      let K₁ := directDGULiftUnderlying P.1
      let K₂ := directDGULiftUnderlying P.2
      let L₁ := directDGULiftUnderlying Q.1
      let L₂ := directDGULiftUnderlying Q.2
      apply Prod.ext <;> apply congrArg ULift.up
      · dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
          directDGULiftBiprodObj, directDGULiftUnderlying_object]
        rw [directDG_eComp_add_right,
          ← directDG_eComp_assoc (W := directDGObject K₁) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject L₁) (Z := directDGObject (L₁ ⊞ L₂)),
          ← directDG_eComp_assoc (W := directDGObject K₁) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject K₁) (Z := directDGObject L₁),
          directDGMorphismSimplex_comp, biprod.inl_fst, directDGMorphismSimplex_id,
          directDG_eComp_id_left,
          ← directDG_eComp_assoc (W := directDGObject K₁) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject L₂) (Z := directDGObject (L₁ ⊞ L₂)),
          ← directDG_eComp_assoc (W := directDGObject K₁) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject K₂) (Z := directDGObject L₂),
          directDGMorphismSimplex_comp, biprod.inl_snd, directDGMorphismSimplex_zero,
          directDG_eComp_zero_left, directDG_eComp_zero_left, add_zero]
      · dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
          directDGULiftBiprodObj, directDGULiftUnderlying_object]
        rw [directDG_eComp_add_right,
          ← directDG_eComp_assoc (W := directDGObject K₂) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject L₁) (Z := directDGObject (L₁ ⊞ L₂)),
          ← directDG_eComp_assoc (W := directDGObject K₂) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject K₁) (Z := directDGObject L₁),
          directDGMorphismSimplex_comp, biprod.inr_fst, directDGMorphismSimplex_zero,
          directDG_eComp_zero_left, directDG_eComp_zero_left, zero_add,
          ← directDG_eComp_assoc (W := directDGObject K₂) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject L₂) (Z := directDGObject (L₁ ⊞ L₂)),
          ← directDG_eComp_assoc (W := directDGObject K₂) (X := directDGObject (K₁ ⊞ K₂))
              (Y := directDGObject K₂) (Z := directDGObject L₂),
          directDGMorphismSimplex_comp, biprod.inr_snd, directDGMorphismSimplex_id,
          directDG_eComp_id_left])

/-- Counit `Δ ≫ ⊞ ⟶ id` for the coproduct adjunction `⊞ ⊣ Δ`. -/
noncomputable def directDGULiftCoprodCounit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.comp SSet.{1} directDGULiftDiagonalEnrichedFunctor directDGULiftBiprodEnrichedFunctor)
      (EnrichedFunctor.id SSet.{1} DirectDGULiftSimplicialCategory) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun X ↦ directDGULiftMorphism
      (biprod.desc (𝟙 (directDGULiftUnderlying X)) (𝟙 (directDGULiftUnderlying X))))
    (fun X Y ↦ by
      apply sset_hom_ext; intro U f
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id, directDGULiftBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply,
        directDGULiftDiagonal_map_app,
        directDGULiftBiprodHomMap_app,
        directDGULift_eHomWhiskerLeft_morphism_app, directDGULift_eHomWhiskerRight_morphism_app]
      apply congrArg ULift.up
      let K := directDGULiftUnderlying X
      let L := directDGULiftUnderlying Y
      dsimp only [directDGULiftDiagonalEnrichedFunctor, directDGBiprodSimplexFormula,
        directDGULiftBiprodObj, directDGULiftUnderlying_object]
      rw [directDG_eComp_add_left,
        directDG_eComp_assoc (W := directDGObject (K ⊞ K)) (X := directDGObject L)
          (Y := directDGObject (L ⊞ L)) (Z := directDGObject L),
        directDGMorphismSimplex_comp, biprod.inl_desc,
        directDGMorphismSimplex_id, directDG_eComp_id_right,
        directDG_eComp_assoc (W := directDGObject (K ⊞ K)) (X := directDGObject L)
          (Y := directDGObject (L ⊞ L)) (Z := directDGObject L),
        directDGMorphismSimplex_comp, biprod.inr_desc,
        directDGMorphismSimplex_id, directDG_eComp_id_right,
        ← directDG_eComp_add_left, ← directDGMorphismSimplex_add]
      have hsum : (biprod.fst : K ⊞ K ⟶ K) + (biprod.snd : K ⊞ K ⟶ K) = biprod.desc (𝟙 K) (𝟙 K) := by
        apply biprod.hom_ext' <;> simp
      rw [hsum])

private theorem directDGULiftProd_left_triangle (X : DirectDGULiftSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom directDGULiftDiagonalEnrichedFunctor
        (directDGULiftProdUnit.componentHom X) ≫
      directDGULiftProdCounit.componentHom (directDGULiftDiagonalEnrichedFunctor.obj X) =
    𝟙 (directDGULiftDiagonalEnrichedFunctor.obj X) := by
  dsimp only [directDGULiftProdUnit, directDGULiftProdCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    directDGULift_targetMapHom_diagonal, directDGULiftProdMorphism_comp,
    directDGULiftMorphism_comp, directDGULiftMorphism_comp]
  have h1 : directDGULiftMorphism
      (biprod.lift (𝟙 (directDGULiftUnderlying X)) (𝟙 (directDGULiftUnderlying X)) ≫ biprod.fst) =
      𝟙 X := by
    rw [biprod.lift_fst]; exact directDGULiftMorphism_id _
  have h2 : directDGULiftMorphism
      (biprod.lift (𝟙 (directDGULiftUnderlying X)) (𝟙 (directDGULiftUnderlying X)) ≫ biprod.snd) =
      𝟙 X := by
    rw [biprod.lift_snd]; exact directDGULiftMorphism_id _
  exact (congrArg₂
    (directDGULiftProdMorphism
      (P := directDGULiftDiagonalEnrichedFunctor.obj X)
      (Q := directDGULiftDiagonalEnrichedFunctor.obj X)) h1 h2).trans
    (directDGULiftProdMorphism_id (directDGULiftDiagonalEnrichedFunctor.obj X))

private theorem directDGULiftProd_right_triangle
    (P : DirectDGULiftProductSimplicialCategory) :
    directDGULiftProdUnit.componentHom (directDGULiftBiprodEnrichedFunctor.obj P) ≫
      EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor
        (directDGULiftProdCounit.componentHom P) =
    𝟙 (directDGULiftBiprodEnrichedFunctor.obj P) := by
  dsimp only [directDGULiftProdUnit, directDGULiftProdCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    directDGULift_targetMapHom_biprod, directDGULiftMorphism_comp]
  have hid :
      biprod.lift (𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2))
          (𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2)) ≫
        biprod.map (biprod.fst : directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2 ⟶ _)
          (biprod.snd : directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2 ⟶ _) =
      𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2) := by
    apply biprod.hom_ext <;> simp
  erw [hid, directDGULiftMorphism_id]
  rfl

private theorem directDGULiftCoprod_left_triangle
    (P : DirectDGULiftProductSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor
        (directDGULiftCoprodUnit.componentHom P) ≫
      directDGULiftCoprodCounit.componentHom (directDGULiftBiprodEnrichedFunctor.obj P) =
    𝟙 (directDGULiftBiprodEnrichedFunctor.obj P) := by
  dsimp only [directDGULiftCoprodUnit, directDGULiftCoprodCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    directDGULift_targetMapHom_biprod, directDGULiftMorphism_comp]
  have hid :
      biprod.map (biprod.inl : directDGULiftUnderlying P.1 ⟶
            directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2)
          (biprod.inr : directDGULiftUnderlying P.2 ⟶
            directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2) ≫
        biprod.desc (𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2))
          (𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2)) =
      𝟙 (directDGULiftUnderlying P.1 ⊞ directDGULiftUnderlying P.2) := by
    apply biprod.hom_ext' <;> simp
  erw [hid, directDGULiftMorphism_id]
  rfl

private theorem directDGULiftCoprod_right_triangle (X : DirectDGULiftSimplicialCategory) :
    directDGULiftCoprodUnit.componentHom (directDGULiftDiagonalEnrichedFunctor.obj X) ≫
      EnrichedMappingCylinder.targetMapHom directDGULiftDiagonalEnrichedFunctor
        (directDGULiftCoprodCounit.componentHom X) =
    𝟙 (directDGULiftDiagonalEnrichedFunctor.obj X) := by
  dsimp only [directDGULiftCoprodUnit, directDGULiftCoprodCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    directDGULift_targetMapHom_diagonal, directDGULiftProdMorphism_comp,
    directDGULiftMorphism_comp, biprod.inl_desc,
    directDGULiftMorphism_comp, biprod.inr_desc]
  have h1 : directDGULiftMorphism (𝟙 (directDGULiftUnderlying X)) = 𝟙 X :=
    directDGULiftMorphism_id _
  exact (congrArg₂
    (directDGULiftProdMorphism
      (P := directDGULiftDiagonalEnrichedFunctor.obj X)
      (Q := directDGULiftDiagonalEnrichedFunctor.obj X)) h1 h1).trans
    (directDGULiftProdMorphism_id (directDGULiftDiagonalEnrichedFunctor.obj X))

/-- The coherent nerve of `DirectDGULiftSimplicialCategory × DirectDGULiftSimplicialCategory`
is a quasicategory. -/
theorem directDGULiftProductHomotopyCoherentNerve_quasicategory :
    SSet.Quasicategory
      (CategoryTheory.SimplicialNerve
        DirectDGULiftProductSimplicialCategory) := by
  let : SSet.Quasicategory (CategoryTheory.SimplicialNerve DirectDGULiftSimplicialCategory) :=
    directDGULiftHomotopyCoherentNerve_quasicategory
  let : SSet.Quasicategory
      (CategoryTheory.SimplicialNerve DirectDGULiftSimplicialCategory ⊗
        CategoryTheory.SimplicialNerve DirectDGULiftSimplicialCategory) :=
    quasicategory_tensor
  exact quasicategory_ofIso
    (simplicialNerveProductIso DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory)

abbrev directDGULiftProductQCat : SSet.QCat.{1} :=
  EnrichedMappingCylinder.coherentNerveQCat
    DirectDGULiftProductSimplicialCategory
    directDGULiftProductHomotopyCoherentNerve_quasicategory

noncomputable def directDGULiftProductIsoFunctorQCat :
    directDGULiftProductQCat ≅
      functorQCat BinaryDiscreteShape.{1} directDGULiftQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGULiftQCat) where
  hom := ObjectProperty.homMk
    ((simplicialNerveProductIso DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory).inv ≫
      (binaryDiscreteInternalHomIso directDGULiftQCat.obj).hom)
  inv := ObjectProperty.homMk
    ((binaryDiscreteInternalHomIso directDGULiftQCat.obj).inv ≫
      (simplicialNerveProductIso DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory).hom)
  hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; simp
  inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; simp

private theorem directDGULiftDiagonalQCatMap_comp_iso :
    EnrichedMappingCylinder.coherentNerveQCatMap
        directDGULiftHomotopyCoherentNerve_quasicategory
        directDGULiftProductHomotopyCoherentNerve_quasicategory
        directDGULiftDiagonalEnrichedFunctor ≫
      directDGULiftProductIsoFunctorQCat.hom =
    constantDiagram BinaryDiscreteShape.{1} directDGULiftQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGULiftQCat) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  have hdiag :
      simplicialNerveMap directDGULiftDiagonalEnrichedFunctor ≫
        (simplicialNerveProductIso DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory).inv =
      CartesianMonoidalCategory.lift (𝟙 directDGULiftQCat.obj) (𝟙 directDGULiftQCat.obj) := by
    apply CategoryTheory.NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
    apply Prod.ext
    · change EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} σ directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.fst DirectDGULiftSimplicialCategory
            DirectDGULiftSimplicialCategory) = σ
      refine EnrichedFunctor.ext SSet.{1} (fun _ ↦ rfl) ?_
      intro i j
      ext V x
      rfl
    · change EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} σ directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.snd DirectDGULiftSimplicialCategory
            DirectDGULiftSimplicialCategory) = σ
      refine EnrichedFunctor.ext SSet.{1} (fun _ ↦ rfl) ?_
      intro i j
      ext V x
      rfl
  change (simplicialNerveMap directDGULiftDiagonalEnrichedFunctor ≫
      (simplicialNerveProductIso DirectDGULiftSimplicialCategory DirectDGULiftSimplicialCategory).inv) ≫
      (binaryDiscreteInternalHomIso directDGULiftQCat.obj).hom =
    curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} directDGULiftQCat.obj)
  rw [hdiag]
  rw [← Iso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    symm
    change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} directDGULiftQCat.obj)) ≫
        (MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app
          directDGULiftQCat.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := directDGULiftQCat.obj)).hom =
      𝟙 directDGULiftQCat.obj
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
    change (coprod.inl ▷ directDGULiftQCat.obj) ≫
        CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} directDGULiftQCat.obj =
      MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ directDGULiftQCat.obj).hom)
    rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
    ext U x
    rfl
  · rw [CartesianMonoidalCategory.lift_snd]
    symm
    change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} directDGULiftQCat.obj)) ≫
        (MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app
          directDGULiftQCat.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := directDGULiftQCat.obj)).hom =
      𝟙 directDGULiftQCat.obj
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
    change (coprod.inr ▷ directDGULiftQCat.obj) ≫
        CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} directDGULiftQCat.obj =
      MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ directDGULiftQCat.obj).hom)
    rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
    ext U x
    rfl

/-- `directDGULiftQCat` has infinity-categorical binary products. -/
theorem directDGULiftQCat_hasBinaryProducts :
    HasLimitsOfShape BinaryDiscreteShape.{1} directDGULiftQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGULiftQCat) := by
  let adj := coherentNerveAdjunction
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftProductHomotopyCoherentNerve_quasicategory
    directDGULiftDiagonalEnrichedFunctor
    directDGULiftBiprodEnrichedFunctor
    directDGULiftProdUnit
    directDGULiftProdCounit
    directDGULiftProd_left_triangle
    directDGULiftProd_right_triangle
  exact Bicategory.IsLeftAdjoint.mk
    ((adj.comp (bicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso directDGULiftProductIsoFunctorQCat))).ofIsoLeft
      (eqToIso directDGULiftDiagonalQCatMap_comp_iso.symm))

/-- `directDGULiftQCat` has infinity-categorical binary coproducts. -/
theorem directDGULiftQCat_hasBinaryCoproducts :
    HasColimitsOfShape BinaryDiscreteShape.{1} directDGULiftQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGULiftQCat) := by
  let adj := coherentNerveAdjunction
    directDGULiftProductHomotopyCoherentNerve_quasicategory
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftBiprodEnrichedFunctor
    directDGULiftDiagonalEnrichedFunctor
    directDGULiftCoprodUnit
    directDGULiftCoprodCounit
    directDGULiftCoprod_left_triangle
    directDGULiftCoprod_right_triangle
  exact Bicategory.IsRightAdjoint.mk
    (((reverseBicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso directDGULiftProductIsoFunctorQCat)).comp adj).ofIsoRight
      (eqToIso directDGULiftDiagonalQCatMap_comp_iso.symm))

/-- **`directDGHomotopyCoherentNerveQCat` has infinity-categorical binary products**. -/
theorem directDGQCat_hasBinaryProducts :
    HasLimitsOfShape BinaryDiscreteShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGHomotopyCoherentNerveQCat) :=
  hasLimitsOfShape_of_bicategoricalEquivalence BinaryDiscreteShape.{1}
    (reverseBicategoricalEquivalence directDGHomotopyCoherentNerveQCatEquivULift)
    directDGULiftQCat_hasBinaryProducts

/-- **`directDGHomotopyCoherentNerveQCat` has infinity-categorical binary coproducts**. -/
theorem directDGQCat_hasBinaryCoproducts :
    HasColimitsOfShape BinaryDiscreteShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGHomotopyCoherentNerveQCat) :=
  hasColimitsOfShape_of_bicategoricalEquivalence BinaryDiscreteShape.{1}
    (reverseBicategoricalEquivalence directDGHomotopyCoherentNerveQCatEquivULift)
    directDGULiftQCat_hasBinaryCoproducts

/-- **`directDGHomotopyCoherentNerveQCat` has all finite discrete products**. -/
theorem directDGQCat_hasFiniteDiscreteProducts {ι : Type 1} [Finite ι] :
    HasLimitsOfShape (∐ fun _ : ι ↦ (Δ[0] : SSet.{1})) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (∐ fun _ : ι ↦ (Δ[0] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat) :=
  hasLimitsOfShape_sigma_of_finite (fun _ : ι ↦ (Δ[0] : SSet.{1}))
    directDGHomotopyCoherentNerveQCat
    directDGPointedStructure.hasEmptyLimits directDGQCat_hasBinaryProducts
    (fun _ ↦ stdSimplex_hasLimits 0 directDGHomotopyCoherentNerveQCat)

/-- **`directDGHomotopyCoherentNerveQCat` has all finite discrete coproducts**. -/
theorem directDGQCat_hasFiniteDiscreteCoproducts {ι : Type 1} [Finite ι] :
    HasColimitsOfShape (∐ fun _ : ι ↦ (Δ[0] : SSet.{1})) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (∐ fun _ : ι ↦ (Δ[0] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat) :=
  hasColimitsOfShape_sigma_of_finite (fun _ : ι ↦ (Δ[0] : SSet.{1}))
    directDGHomotopyCoherentNerveQCat
    directDGPointedStructure.hasEmptyColimits directDGQCat_hasBinaryCoproducts
    (fun _ ↦ stdSimplex_hasColimits 0 directDGHomotopyCoherentNerveQCat)

end DirectDGBiproducts

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
