/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization

/-!
# Direct-DG Right-Roof & Left-Roof Quasicategories and Diagram Localization Bridge

This file constructs the general and direct-DG right-roof and left-roof quasicategories
(`rightRoofQCat`, `leftRoofQCat`, `directDGRightRoofQCat`, `directDGLeftRoofQCat`), equips them
with their canonical pointwise edge markings, and proves unconditionally that the degenerate-roof
inclusions and arrow projections form marked deformation retractions and hence
`IsWLocalizationEquivalence`s:

1. **Section 1 (`SimplicialCornerRetractionsAndHomotopies`)**:
   - Constructs the strict simplicial retraction `pullbackCornerLeftRetract : PullbackCornerShape ⟶ Δ[1]`
     of `pullbackCornerLeftInclusion` together with the simplicial homotopy
     `pullbackCornerLeftHomotopy : Δ[1] ⊗ PullbackCornerShape ⟶ PullbackCornerShape` from
     `𝟙 PullbackCornerShape` to `pullbackCornerLeftRetract ≫ pullbackCornerLeftInclusion`.
   - Dually constructs `pushoutCornerRightRetract : PushoutCornerShape ⟶ Δ[1]` and the simplicial
     homotopy `pushoutCornerRightHomotopy` from `pushoutCornerRightRetract ≫ pushoutCornerRightInclusion`
     to `𝟙 PushoutCornerShape`.
   - Constructs the general contravariant internal-hom homotopy `internalHomPrecompHomotopy` and
     its vertex-evaluation identity.

2. **Section 2 (`RightRoofAndLeftRoofMarkedEquivalences`)**:
   - Proves the general `IsWLocalizationEquivalence` theorem for marked deformation retractions
     (in either homotopy direction).
   - Defines `rightRoofQCat A W` (full sub-quasicategory of `Fun(PullbackCornerShape, A)` whose
     right leg lies in `W`) and `leftRoofQCat A W` (full sub-quasicategory of
     `Fun(PushoutCornerShape, A)` whose left leg lies in `W`), together with their canonical
     pointwise markings `rightRoofEdgeMarking A W` and `leftRoofEdgeMarking A W`.
   - Proves unconditionally that `arrowToRightRoof A W`, `rightRoofToArrow A W`,
     `arrowToLeftRoof A W`, and `leftRoofToArrow A W` are `IsWLocalizationEquivalence`s for
     **every** quasicategory `A` and **every** edge marking `W`.
   - Proves the bidirectional localization equivalences `mappingLocalization_arrow_iff_rightRoof`
     and `mappingLocalization_arrow_iff_leftRoof`.

3. **Section 3 (`DirectDGRightRoofAndLeftRoofLocalization`)**:
   - Specializes the right-roof and left-roof quasicategories and marked localization equivalences
     to `directDGHomotopyCoherentNerveQCat` and `directDGCoherentNerveEdgeMarking`.
   - Proves unconditional essential surjectivity of `directDGRightRoofToLocalizedArrow` and
     `directDGLeftRoofToLocalizedArrow` on homotopy categories (from
     `functorQCatPostcomp_arrow_essSurj`).
   - Reduces `MappingQuasicategoryLocalizationProperty` and `IsWhiskerLeftFullyFaithful` of
     `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` (and `SquareShape` from
     iterated `Δ[1]`) to the right-roof and left-roof localization maps.
-/

set_option autoImplicit false

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open scoped MonoidalCategory

universe u

local instance pullbackCornerIndexCategory_local : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategory_local : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-! ## Section 1: Simplicial Corner Retractions and Homotopies -/

section SimplicialCornerRetractionsAndHomotopies

/-- Nerve map from a `Category.{0}` category to a `Category.{w}` category (both nerves in
`SSet.{w}`). -/
private def nerveMapFromZero.{w} {C : Type w} [Category.{0} C]
    {D : Type w} [Category.{w} D] (F : C ⥤ D) :
    CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app _ := ↾fun φ ↦ φ ⋙ F
  naturality _ _ _ := by ext φ; rfl

/-- Nerve map from a `Category.{w}` category to a `Category.{0}` category (both nerves in
`SSet.{w}`). -/
private def nerveMapToZero.{w} {C : Type w} [Category.{w} C]
    {D : Type w} [Category.{0} D] (F : C ⥤ D) :
    CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app _ := ↾fun φ ↦ φ ⋙ F
  naturality _ _ _ := by ext φ; rfl

/-- Retraction functor `PullbackCornerIndex ⥤ ULift (Fin 2)` collapsing the right leg `right ⟶ one`
to vertex `1`. -/
def pullbackCornerLeftRetractFunctor : PullbackCornerIndex.{u} ⥤ ULift.{u, 0} (Fin 2) where
  obj x := ULift.up (match x.down with
    | WalkingCospan.left => (0 : Fin 2)
    | WalkingCospan.right => (1 : Fin 2)
    | WalkingCospan.one => (1 : Fin 2))
  map {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    let f' : WalkingCospan.Hom x y := f
    cases f'
    · exact 𝟙 _
    · rename_i j
      cases j
      · exact homOfLE (show (0 : Fin 2) ≤ 1 from by decide)
      · exact 𝟙 _
  map_id x := by rcases x with ⟨x⟩; cases x <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    let f' : WalkingCospan.Hom x y := f
    let g' : WalkingCospan.Hom y z := g
    cases f' with
    | id _ => cases g' <;> exact Subsingleton.elim _ _
    | term _ => cases g'; exact Subsingleton.elim _ _

theorem pullbackCornerLeftFunctor_comp_retract :
    pullbackCornerLeftFunctor.{u} ⋙ pullbackCornerLeftRetractFunctor.{u} =
      𝟭 (ULift.{u, 0} (Fin 2)) := by
  refine CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by rcases i with ⟨i⟩; fin_cases i <;> rfl)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Natural transformation `𝟭 PullbackCornerIndex ⟶ pullbackCornerLeftRetractFunctor ⋙ pullbackCornerLeftFunctor`
whose components are `left ↦ 𝟙`, `right ↦ inr`, `one ↦ 𝟙`. -/
def pullbackCornerLeftHomotopyNatTrans :
    𝟭 PullbackCornerIndex.{u} ⟶
      pullbackCornerLeftRetractFunctor.{u} ⋙ pullbackCornerLeftFunctor.{u} where
  app x := match x with
    | ⟨WalkingCospan.left⟩ => 𝟙 _
    | ⟨WalkingCospan.right⟩ => WalkingCospan.Hom.inr
    | ⟨WalkingCospan.one⟩ => 𝟙 _
  naturality {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change WalkingCospan.Hom x y at f
    cases f with
    | id _ =>
      cases x with
      | none => rfl
      | some p => cases p <;> rfl
    | term j => cases j <;> rfl

/-- Simplicial retraction `PullbackCornerShape ⟶ Δ[1]` of `pullbackCornerLeftInclusion`. -/
def pullbackCornerLeftRetract : PullbackCornerShape.{u} ⟶ (Δ[1] : SSet.{u}) :=
  nerveMapFromZero pullbackCornerLeftRetractFunctor.{u} ≫ (SSet.stdSimplex.isoNerve 1).inv

theorem pullbackCornerLeftInclusion_comp_retract :
    pullbackCornerLeftInclusion.{u} ≫ pullbackCornerLeftRetract.{u} =
      𝟙 (Δ[1] : SSet.{u}) := by
  unfold pullbackCornerLeftInclusion pullbackCornerLeftRetract
  rw [Category.assoc]
  have hcomp :
      nerveMapToZero pullbackCornerLeftFunctor.{u} ≫
        nerveMapFromZero pullbackCornerLeftRetractFunctor.{u} =
      𝟙 (CategoryTheory.nerve (ULift.{u, 0} (Fin 2))) := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
    let φ' : Fin (m.unop.len + 1) ⥤ ULift.{u, 0} (Fin 2) := φ
    change (φ' ⋙ pullbackCornerLeftFunctor.{u}) ⋙ pullbackCornerLeftRetractFunctor.{u} = φ'
    rw [CategoryTheory.Functor.assoc, pullbackCornerLeftFunctor_comp_retract]
    rfl
  change (SSet.stdSimplex.isoNerve 1).hom ≫
      (nerveMapToZero pullbackCornerLeftFunctor.{u} ≫
        nerveMapFromZero pullbackCornerLeftRetractFunctor.{u} ≫
        (SSet.stdSimplex.isoNerve 1).inv) = 𝟙 _
  rw [← Category.assoc (nerveMapToZero pullbackCornerLeftFunctor.{u}), hcomp, Category.id_comp,
    Iso.hom_inv_id]

/-- Simplicial homotopy `Δ[1] ⊗ PullbackCornerShape ⟶ PullbackCornerShape` from
`𝟙 PullbackCornerShape` to `pullbackCornerLeftRetract ≫ pullbackCornerLeftInclusion`. -/
def pullbackCornerLeftHomotopy :
    (Δ[1] : SSet.{u}) ⊗ PullbackCornerShape.{u} ⟶ PullbackCornerShape.{u} :=
  nerveNatTransHomotopy pullbackCornerLeftHomotopyNatTrans.{u}

theorem pullbackCornerLeftHomotopy_at_zero :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 PullbackCornerShape.{u}) ≫ pullbackCornerLeftHomotopy.{u} =
      𝟙 PullbackCornerShape.{u} := by
  unfold pullbackCornerLeftHomotopy
  rw [nerveNatTransHomotopy_zero]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
  rfl

theorem pullbackCornerLeftHomotopy_at_one :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 PullbackCornerShape.{u}) ≫ pullbackCornerLeftHomotopy.{u} =
      pullbackCornerLeftRetract.{u} ≫ pullbackCornerLeftInclusion.{u} := by
  unfold pullbackCornerLeftHomotopy pullbackCornerLeftRetract pullbackCornerLeftInclusion
  rw [nerveNatTransHomotopy_one, Category.assoc, ← Category.assoc (SSet.stdSimplex.isoNerve 1).inv,
    Iso.inv_hom_id, Category.id_comp]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
  rfl

/-- Retraction functor `PushoutCornerIndex ⥤ ULift (Fin 2)` collapsing the left leg `zero ⟶ left`
to vertex `0`. -/
def pushoutCornerRightRetractFunctor : PushoutCornerIndex.{u} ⥤ ULift.{u, 0} (Fin 2) where
  obj x := ULift.up (match x.down with
    | WalkingSpan.zero => (0 : Fin 2)
    | WalkingSpan.left => (0 : Fin 2)
    | WalkingSpan.right => (1 : Fin 2))
  map {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    let f' : WalkingSpan.Hom x y := f
    cases f'
    · exact 𝟙 _
    · rename_i j
      cases j
      · exact 𝟙 _
      · exact homOfLE (show (0 : Fin 2) ≤ 1 from by decide)
  map_id x := by rcases x with ⟨x⟩; cases x <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    let f' : WalkingSpan.Hom x y := f
    let g' : WalkingSpan.Hom y z := g
    cases f' with
    | id _ => cases g' <;> exact Subsingleton.elim _ _
    | init _ => cases g'; exact Subsingleton.elim _ _

theorem pushoutCornerRightFunctor_comp_retract :
    pushoutCornerRightFunctor.{u} ⋙ pushoutCornerRightRetractFunctor.{u} =
      𝟭 (ULift.{u, 0} (Fin 2)) := by
  refine CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by rcases i with ⟨i⟩; fin_cases i <;> rfl)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Natural transformation `pushoutCornerRightRetractFunctor ⋙ pushoutCornerRightFunctor ⟶ 𝟭 PushoutCornerIndex`
whose components are `zero ↦ 𝟙`, `left ↦ fst`, `right ↦ 𝟙`. -/
def pushoutCornerRightHomotopyNatTrans :
    pushoutCornerRightRetractFunctor.{u} ⋙ pushoutCornerRightFunctor.{u} ⟶
      𝟭 PushoutCornerIndex.{u} where
  app x := match x with
    | ⟨WalkingSpan.zero⟩ => 𝟙 _
    | ⟨WalkingSpan.left⟩ => WalkingSpan.Hom.fst
    | ⟨WalkingSpan.right⟩ => 𝟙 _
  naturality {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change WalkingSpan.Hom x y at f
    cases f with
    | id _ =>
      cases x with
      | none => rfl
      | some p => cases p <;> rfl
    | init j => cases j <;> rfl

/-- Simplicial retraction `PushoutCornerShape ⟶ Δ[1]` of `pushoutCornerRightInclusion`. -/
def pushoutCornerRightRetract : PushoutCornerShape.{u} ⟶ (Δ[1] : SSet.{u}) :=
  nerveMapFromZero pushoutCornerRightRetractFunctor.{u} ≫ (SSet.stdSimplex.isoNerve 1).inv

theorem pushoutCornerRightInclusion_comp_retract :
    pushoutCornerRightInclusion.{u} ≫ pushoutCornerRightRetract.{u} =
      𝟙 (Δ[1] : SSet.{u}) := by
  unfold pushoutCornerRightInclusion pushoutCornerRightRetract
  rw [Category.assoc]
  have hcomp :
      nerveMapToZero pushoutCornerRightFunctor.{u} ≫
        nerveMapFromZero pushoutCornerRightRetractFunctor.{u} =
      𝟙 (CategoryTheory.nerve (ULift.{u, 0} (Fin 2))) := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
    let φ' : Fin (m.unop.len + 1) ⥤ ULift.{u, 0} (Fin 2) := φ
    change (φ' ⋙ pushoutCornerRightFunctor.{u}) ⋙ pushoutCornerRightRetractFunctor.{u} = φ'
    rw [CategoryTheory.Functor.assoc, pushoutCornerRightFunctor_comp_retract]
    rfl
  change (SSet.stdSimplex.isoNerve 1).hom ≫
      (nerveMapToZero pushoutCornerRightFunctor.{u} ≫
        nerveMapFromZero pushoutCornerRightRetractFunctor.{u} ≫
        (SSet.stdSimplex.isoNerve 1).inv) = 𝟙 _
  rw [← Category.assoc (nerveMapToZero pushoutCornerRightFunctor.{u}), hcomp, Category.id_comp,
    Iso.hom_inv_id]

/-- Simplicial homotopy `Δ[1] ⊗ PushoutCornerShape ⟶ PushoutCornerShape` from
`pushoutCornerRightRetract ≫ pushoutCornerRightInclusion` to `𝟙 PushoutCornerShape`. -/
def pushoutCornerRightHomotopy :
    (Δ[1] : SSet.{u}) ⊗ PushoutCornerShape.{u} ⟶ PushoutCornerShape.{u} :=
  nerveNatTransHomotopy pushoutCornerRightHomotopyNatTrans.{u}

theorem pushoutCornerRightHomotopy_at_zero :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 PushoutCornerShape.{u}) ≫ pushoutCornerRightHomotopy.{u} =
      pushoutCornerRightRetract.{u} ≫ pushoutCornerRightInclusion.{u} := by
  unfold pushoutCornerRightHomotopy pushoutCornerRightRetract pushoutCornerRightInclusion
  rw [nerveNatTransHomotopy_zero, Category.assoc, ← Category.assoc (SSet.stdSimplex.isoNerve 1).inv,
    Iso.inv_hom_id, Category.id_comp]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
  rfl

theorem pushoutCornerRightHomotopy_at_one :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 PushoutCornerShape.{u}) ≫ pushoutCornerRightHomotopy.{u} =
      𝟙 PushoutCornerShape.{u} := by
  unfold pushoutCornerRightHomotopy
  rw [nerveNatTransHomotopy_one]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro φ
  rfl

/-- Contravariant simplicial homotopy on `(ihom K).obj A` induced by a simplicial homotopy
`H_K : Δ[1] ⊗ K ⟶ K`. -/
noncomputable def internalHomPrecompHomotopy {K A : SSet.{u}}
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ K) :
    (Δ[1] : SSet.{u}) ⊗ (ihom K).obj A ⟶ (ihom K).obj A :=
  MonoidalClosed.curry
    ((β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
          (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A))
      ≫ (ihom.ev K).app A)

theorem internalHomPrecompHomotopy_at_vertex {K A : SSet.{u}}
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ K)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) (f_K : K ⟶ K)
    (ht : CartesianMonoidalCategory.lift (SSet.const t) (𝟙 K) ≫ H_K = f_K) :
    CartesianMonoidalCategory.lift (SSet.const t) (𝟙 ((ihom K).obj A)) ≫
        internalHomPrecompHomotopy H_K =
      internalHomPrecomp f_K A := by
  apply MonoidalClosed.uncurry_injective
  unfold internalHomPrecompHomotopy internalHomPrecomp
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨k, s⟩
  have ht' := ConcreteCategory.congr_hom (NatTrans.congr_app ht m) k
  change ((ihom.ev K).app A).app m
      (H_K.app m ((Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op t, k), s) =
    ((ihom.ev K).app A).app m (f_K.app m k, s)
  exact congrArg (fun x ↦ ((ihom.ev K).app A).app m (x, s)) ht'

theorem internalHomPrecompHomotopy_eval_vertex_edge {K A : SSet.{u}}
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ K)
    (c : ((ihom K).obj A) _⦋0⦌) (k : K _⦋0⦌) :
    (internalHomEvaluationAtVertex K A k).app (op ⦋1⦌)
      ((internalHomPrecompHomotopy H_K).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((ihom K).obj A).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c) :
          ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A).obj (op ⦋1⦌))) =
      (internalHomVertexMap K A c).app (op ⦋1⦌)
        (H_K.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k) :
            ((Δ[1] : SSet.{u}) ⊗ K).obj (op ⦋1⦌))) := by
  rfl

theorem internalHomPrecompHomotopy_vertex_at {K A : SSet.{u}}
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ K)
    (f_K g_K : K ⟶ K)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫ H_K = f_K)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫ H_K = g_K)
    {U : SimplexCategoryᵒᵖ} (p : ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A).obj U)
    (i : Fin (U.unop.len + 1)) :
    ((ihom K).obj A).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((internalHomPrecompHomotopy H_K).app U p) =
    (if SSet.stdSimplex.asOrderHom p.1 i = 0
      then internalHomPrecomp f_K A
      else internalHomPrecomp g_K A).app (op ⦋0⦌)
      (((ihom K).obj A).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2) := by
  rw [← NatTrans.naturality_apply (internalHomPrecompHomotopy H_K)
    (SimplexCategory.const ⦋0⦌ U.unop i).op p]
  let t0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
    (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.1
  let s0 : ((ihom K).obj A) _⦋0⦌ :=
    ((ihom K).obj A).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2
  have ht0 : SSet.stdSimplex.asOrderHom t0 0 = SSet.stdSimplex.asOrderHom p.1 i := rfl
  by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
  · simp only [hi, ↓reduceIte]
    have ht0_eq : t0 = stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro j
      rw [Fin.eq_zero j]
      exact ht0.trans hi
    have h0' := internalHomPrecompHomotopy_at_vertex (A := A) H_K stdSimplex1Vertex0 f_K h0
    have h0app := ConcreteCategory.congr_hom (NatTrans.congr_app h0' (op ⦋0⦌)) s0
    change (internalHomPrecompHomotopy H_K).app (op ⦋0⦌) (t0, s0) = _
    rw [ht0_eq]
    exact h0app
  · simp only [hi, ↓reduceIte]
    have ht0_eq : t0 = stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro j
      rw [Fin.eq_zero j]
      have h1val : SSet.stdSimplex.asOrderHom p.1 i = 1 := by
        rcases h : SSet.stdSimplex.asOrderHom p.1 i with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact absurd h hi
        | 1, _ => rfl
      exact ht0.trans h1val
    have h1' := internalHomPrecompHomotopy_at_vertex (A := A) H_K stdSimplex1Vertex1 g_K h1
    have h1app := ConcreteCategory.congr_hom (NatTrans.congr_app h1' (op ⦋0⦌)) s0
    change (internalHomPrecompHomotopy H_K).app (op ⦋0⦌) (t0, s0) = _
    rw [ht0_eq]
    exact h1app

end SimplicialCornerRetractionsAndHomotopies

/-! ## Section 2: General Right-Roof & Left-Roof Quasicategories and Marked Deformation Retractions -/

section RightRoofAndLeftRoofMarkedEquivalences

private lemma map_edge_id_eq {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    f.app (op ⦋1⦌) (SSet.Edge.id x).edge = (SSet.Edge.id (f.app (op ⦋0⦌) x)).edge := by
  exact congrArg SSet.Edge.edge (SSet.Edge.map_id x f)

/-- **General marked deformation retraction theorem**: if `i : (X, WX) ⟶ (Y, WY)` and
`p : (Y, WY) ⟶ (X, WX)` preserve edge markings with `i ≫ p = 𝟙 X`, and `𝟙 Y` is `WY`-marked
homotopic to `p ≫ i` (in either direction), then BOTH `i` and `p` are
`IsWLocalizationEquivalence`s. -/
theorem isWLocalizationEquivalence_of_markedDeformationRetract
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (i : X ⟶ Y) (p : Y ⟶ X) (hip : i ≫ p = 𝟙 X)
    (hi : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (i.app (op ⦋1⦌) e))
    (hp : ∀ e : Y _⦋1⦌, WY.marked e → WX.marked (p.app (op ⦋1⦌) e))
    (hHom :
      (∃ H : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Y,
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Y) ≫ H = 𝟙 Y ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Y) ≫ H = p ≫ i ∧
        ∀ y : Y _⦋0⦌, WY.marked (H.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
            ((Δ[1] : SSet.{u}) ⊗ Y).obj (op ⦋1⦌)))) ∨
      (∃ H : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Y,
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Y) ≫ H = p ≫ i ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Y) ≫ H = 𝟙 Y ∧
        ∀ y : Y _⦋0⦌, WY.marked (H.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
            ((Δ[1] : SSet.{u}) ⊗ Y).obj (op ⦋1⦌))))) :
    IsWLocalizationEquivalence WX WY i hi ∧ IsWLocalizationEquivalence WY WX p hp := by
  have hpi : ∀ e : Y _⦋1⦌, WY.marked e → WY.marked ((p ≫ i).app (op ⦋1⦌) e) :=
    fun e he ↦ hi _ (hp e he)
  have hEquivQ : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking i hi Q) ∧
      IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking p hp Q) := by
    intro Q
    let F := relativeInternalHomPrecompQCatOfMarking p hp Q
    let G := relativeInternalHomPrecompQCatOfMarking i hi Q
    let _ : Category
        (relativeInternalHomQCat WX Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX) ⟶
          relativeInternalHomQCat WX Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)) :=
      SSet.QCat.bicategory.homCategory _ _
    let _ : Category
        (relativeInternalHomQCat WY Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY) ⟶
          relativeInternalHomQCat WY Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY)) :=
      SSet.QCat.bicategory.homCategory _ _
    have hFG : F ≫ G = 𝟙 _ := by
      dsimp only [F, G]
      rw [relativeInternalHomPrecompQCatOfMarking_comp i hi p hp Q]
      have hid : relativeInternalHomPrecompQCatOfMarking (i ≫ p) (fun e he ↦ hp _ (hi e he)) Q =
          relativeInternalHomPrecompQCatOfMarking (𝟙 X) (fun _ h ↦ h) Q := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
        change relativeInternalHomPrecompOfMarking (i ≫ p) (fun e he ↦ hp _ (hi e he)) Q ≫
            (relativeInternalHom WX Q.obj).ι =
          relativeInternalHomPrecompOfMarking (𝟙 X) (fun _ h ↦ h) Q ≫
            (relativeInternalHom WX Q.obj).ι
        rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι,
          hip]
      rw [hid, relativeInternalHomPrecompQCatOfMarking_id]
    have hGF_eq : G ≫ F = relativeInternalHomPrecompQCatOfMarking (p ≫ i) hpi Q := by
      dsimp only [F, G]
      exact relativeInternalHomPrecompQCatOfMarking_comp p hp i hi Q
    have hGF_iso : Nonempty (G ≫ F ≅ 𝟙 _) := by
      rcases hHom with ⟨H, h0, h1, hmark⟩ | ⟨H, h0, h1, hmark⟩
      · let hIso := relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
          (WX := WY) (WY := WY) (fun _ h ↦ h) hpi H h0 h1 hmark Q
        exact ⟨(eqToIso hGF_eq) ≪≫ hIso.symm ≪≫
          (eqToIso (relativeInternalHomPrecompQCatOfMarking_id WY Q))⟩
      · let hIso := relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
          (WX := WY) (WY := WY) hpi (fun _ h ↦ h) H h0 h1 hmark Q
        exact ⟨(eqToIso hGF_eq) ≪≫ hIso ≪≫
          (eqToIso (relativeInternalHomPrecompQCatOfMarking_id WY Q))⟩
    obtain ⟨ε⟩ := hGF_iso
    let eFG := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hFG.symm) ε
    let eGF := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm (eqToIso hFG)
    exact ⟨⟨eGF, rfl⟩, ⟨eFG, rfl⟩⟩
  exact ⟨fun Q ↦ (hEquivQ Q).1, fun Q ↦ (hEquivQ Q).2⟩

/-- A cospan vertex `X ⟶ Z ⟵ Y` in `Fun(PullbackCornerShape, A)` is a **right roof** with respect
to `W` when its right leg `Y ⟶ Z` is marked in `W`. -/
def isRightRoofVertex (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (c : (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌) : Prop :=
  W.marked ((internalHomVertexMap PullbackCornerShape.{u} A.obj c).app (op ⦋1⦌)
    (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))

/-- The **right-roof quasicategory** `R_W(A) ⊆ Fun(PullbackCornerShape, A)`: the full
sub-quasicategory spanned by cospans `X ⟶ Z ⟵^w Y` with `w ∈ W`. -/
noncomputable def rightRoofQCat (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) : SSet.QCat.{u} :=
  fullSubQCat
    (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A))
    (isRightRoofVertex A W)

/-- Canonical inclusion `rightRoofQCat A W ⟶ Fun(PullbackCornerShape, A)`. -/
noncomputable def rightRoofQCatIncl (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    rightRoofQCat A W ⟶
      functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) :=
  fullSubQCatIncl
    (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A))
    (isRightRoofVertex A W)

/-- Pointwise `W`-marking on `rightRoofQCat A W`, pulled back from
`pointwiseEdgeMarking PullbackCornerShape W`. -/
noncomputable def rightRoofEdgeMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    EdgeMarking (rightRoofQCat A W).obj :=
  pullbackEdgeMarkingAlong (rightRoofQCatIncl A W).hom
    (pointwiseEdgeMarking PullbackCornerShape.{u} W)

private lemma pullbackCornerRight_comp_leftRetract_edge :
    pullbackCornerLeftRetract.{u}.app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
    (SSet.Edge.id stdSimplex1Vertex1).edge := by
  apply SSet.stdSimplex.ext; intro j
  fin_cases j <;> rfl

private lemma internalHomPrecomp_leftRetract_isRightRoofVertex
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (a : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌) :
    isRightRoofVertex A W
      ((internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj).app (op ⦋0⦌) a) := by
  unfold isRightRoofVertex
  have hmap :
      internalHomVertexMap PullbackCornerShape.{u} A.obj
        ((internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj).app (op ⦋0⦌) a) =
      pullbackCornerLeftRetract.{u} ≫ internalHomVertexMap (Δ[1] : SSet.{u}) A.obj a := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    rfl
  rw [hmap]
  change W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) A.obj a).app (op ⦋1⦌)
    (pullbackCornerLeftRetract.{u}.app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
  rw [pullbackCornerRight_comp_leftRetract_edge, map_edge_id_eq]
  exact W.id_marked _

private lemma arrowToRightRoof_range (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    SSet.Subcomplex.range (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj) ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj
        (isRightRoofVertex A W) := by
  rintro U _ ⟨x, rfl⟩ i
  change isRightRoofVertex A W
    (((ihom PullbackCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj).app U x))
  rw [← NatTrans.naturality_apply (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj)
    (SimplexCategory.const ⦋0⦌ U.unop i).op x]
  exact internalHomPrecomp_leftRetract_isRightRoofVertex A W _

/-- Canonical inclusion `Fun(Δ[1], A) ⟶ rightRoofQCat A W` sending an arrow `X ⟶ Y` to the
degenerate right roof `X ⟶ Y ⟵^{id} Y`. -/
noncomputable def arrowToRightRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A) ⟶
      rightRoofQCat A W :=
  ObjectProperty.homMk
    (SSet.Subcomplex.lift (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj)
      (arrowToRightRoof_range A W))

/-- Canonical arrow projection `rightRoofQCat A W ⟶ Fun(Δ[1], A)` restricting a right roof
`X ⟶ Z ⟵^w Y` to its left leg `X ⟶ Z`. -/
noncomputable def rightRoofToArrow (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    rightRoofQCat A W ⟶
      functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A) :=
  ObjectProperty.homMk
    ((rightRoofQCatIncl A W).hom ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj)

theorem arrowToRightRoof_comp_incl (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    arrowToRightRoof A W ≫ rightRoofQCatIncl A W =
      ObjectProperty.homMk (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact SSet.Subcomplex.lift_ι (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj)
    (arrowToRightRoof_range A W)

theorem arrowToRightRoof_comp_rightRoofToArrow (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    arrowToRightRoof A W ≫ rightRoofToArrow A W = 𝟙 _ := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  let incl : (rightRoofQCat A W).obj ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    (rightRoofQCatIncl A W).hom
  let arr : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ (rightRoofQCat A W).obj :=
    (arrowToRightRoof A W).hom
  change arr ≫ (incl ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) = 𝟙 _
  rw [← Category.assoc,
    show arr ≫ incl = internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj from
      congrArg (·.hom) (arrowToRightRoof_comp_incl A W),
    internalHomPrecomp_comp, pullbackCornerLeftInclusion_comp_retract]
  simp [internalHomPrecomp]

theorem arrowToRightRoof_preservesMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    ∀ e : (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj _⦋1⦌,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e →
        (rightRoofEdgeMarking A W).marked ((arrowToRightRoof A W).hom.app (op ⦋1⦌) e) := by
  intro e he k
  let e0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := e
  have hev := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) pullbackCornerLeftRetract.{u} k)
      (op ⦋1⦌)) e0
  change W.marked ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj k).app (op ⦋1⦌)
    ((internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj).app (op ⦋1⦌) e0))
  exact hev.symm ▸ he (pullbackCornerLeftRetract.{u}.app (op ⦋0⦌) k)

theorem rightRoofToArrow_preservesMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    ∀ e : (rightRoofQCat A W).obj _⦋1⦌,
      (rightRoofEdgeMarking A W).marked e →
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked
          ((rightRoofToArrow A W).hom.app (op ⦋1⦌) e) := by
  intro e he k
  let e' : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋1⦌ :=
    (rightRoofQCatIncl A W).hom.app (op ⦋1⦌) e
  have hev := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) pullbackCornerLeftInclusion.{u} k)
      (op ⦋1⦌)) e'
  change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj k).app (op ⦋1⦌)
    ((internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj).app (op ⦋1⦌) e'))
  exact hev.symm ▸ he (pullbackCornerLeftInclusion.{u}.app (op ⦋0⦌) k)

private lemma rightRoofHomotopy_range (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    SSet.Subcomplex.range
      (((Δ[1] : SSet.{u}) ◁ (rightRoofQCatIncl A W).hom) ≫
        internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u}) ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj
        (isRightRoofVertex A W) := by
  rintro U _ ⟨p, rfl⟩ i
  let p' : ((Δ[1] : SSet.{u}) ⊗ (ihom PullbackCornerShape.{u}).obj A.obj).obj U :=
    (p.1, (rightRoofQCatIncl A W).hom.app U p.2)
  change isRightRoofVertex A W
    (((ihom PullbackCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u}).app U p'))
  rw [internalHomPrecompHomotopy_vertex_at (A := A.obj) pullbackCornerLeftHomotopy.{u}
    (𝟙 PullbackCornerShape.{u})
    (pullbackCornerLeftRetract.{u} ≫ pullbackCornerLeftInclusion.{u})
    pullbackCornerLeftHomotopy_at_zero pullbackCornerLeftHomotopy_at_one p' i]
  split_ifs
  · have hmem := p.2.property i
    have hid : internalHomPrecomp (𝟙 PullbackCornerShape.{u}) A.obj = 𝟙 _ := by
      simp [internalHomPrecomp]
    rw [hid]
    exact hmem
  · rw [← internalHomPrecomp_comp]
    exact internalHomPrecomp_leftRetract_isRightRoofVertex A W _

/-- Marked deformation-retraction homotopy on `rightRoofQCat A W` from `𝟙` to
`rightRoofToArrow A W ≫ arrowToRightRoof A W`. -/
noncomputable def rightRoofHomotopy (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (Δ[1] : SSet.{u}) ⊗ (rightRoofQCat A W).obj ⟶ (rightRoofQCat A W).obj :=
  SSet.Subcomplex.lift
    (((Δ[1] : SSet.{u}) ◁ (rightRoofQCatIncl A W).hom) ≫
      internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u})
    (rightRoofHomotopy_range A W)

theorem rightRoofHomotopy_at_zero (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 (rightRoofQCat A W).obj) ≫ rightRoofHomotopy A W =
      𝟙 (rightRoofQCat A W).obj := by
  let incl : (rightRoofQCat A W).obj ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    (rightRoofQCatIncl A W).hom
  have : Mono incl := inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
  apply (cancel_mono incl).1
  rw [Category.assoc, show rightRoofHomotopy A W ≫ incl =
      ((Δ[1] : SSet.{u}) ◁ incl) ≫
        internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u} from
      SSet.Subcomplex.lift_ι _ (rightRoofHomotopy_range A W)]
  rw [← Category.assoc]
  have hlift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (rightRoofQCat A W).obj) ≫
        ((Δ[1] : SSet.{u}) ◁ incl) =
      incl ≫
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
          (𝟙 ((ihom PullbackCornerShape.{u}).obj A.obj)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · simp
  rw [hlift, Category.assoc,
    internalHomPrecompHomotopy_at_vertex _ _ _ pullbackCornerLeftHomotopy_at_zero]
  simp [internalHomPrecomp]

theorem rightRoofHomotopy_at_one (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 (rightRoofQCat A W).obj) ≫ rightRoofHomotopy A W =
      (rightRoofToArrow A W ≫ arrowToRightRoof A W).hom := by
  let incl : (rightRoofQCat A W).obj ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    (rightRoofQCatIncl A W).hom
  let arr : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ (rightRoofQCat A W).obj :=
    (arrowToRightRoof A W).hom
  have : Mono incl := inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
  apply (cancel_mono incl).1
  rw [Category.assoc, show rightRoofHomotopy A W ≫ incl =
      ((Δ[1] : SSet.{u}) ◁ incl) ≫
        internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u} from
      SSet.Subcomplex.lift_ι _ (rightRoofHomotopy_range A W)]
  rw [← Category.assoc]
  have hlift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (rightRoofQCat A W).obj) ≫
        ((Δ[1] : SSet.{u}) ◁ incl) =
      incl ≫
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 ((ihom PullbackCornerShape.{u}).obj A.obj)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · simp
  rw [hlift, Category.assoc,
    internalHomPrecompHomotopy_at_vertex _ _ _ pullbackCornerLeftHomotopy_at_one]
  change incl ≫
      internalHomPrecomp (pullbackCornerLeftRetract.{u} ≫ pullbackCornerLeftInclusion.{u}) A.obj =
    (incl ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) ≫ arr ≫ incl
  rw [show arr ≫ incl = internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj from
      congrArg (·.hom) (arrowToRightRoof_comp_incl A W),
    Category.assoc, internalHomPrecomp_comp]

private lemma pullbackCorner_inr_edge_eq :
    (CategoryTheory.nerve.edgeMk (C := PullbackCornerIndex.{u})
      (x := ULift.up WalkingCospan.right) (y := ULift.up WalkingCospan.one)
      WalkingCospan.Hom.inr).edge =
    pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  refine CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by fin_cases i <;> rfl)
    (h_map := fun i j f ↦ ?_)
  have hij : i ≤ j := leOfHom f
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd hij (by decide)
  · rfl

theorem rightRoofHomotopy_marked (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (y : (rightRoofQCat A W).obj _⦋0⦌) :
    (rightRoofEdgeMarking A W).marked
      ((rightRoofHomotopy A W).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
          ((Δ[1] : SSet.{u}) ⊗ (rightRoofQCat A W).obj).obj (op ⦋1⦌))) := by
  intro k
  let yval : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌ :=
    (rightRoofQCatIncl A W).hom.app (op ⦋0⦌) y
  have hcomp :
      (rightRoofQCatIncl A W).hom.app (op ⦋1⦌)
        ((rightRoofHomotopy A W).app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
            ((Δ[1] : SSet.{u}) ⊗ (rightRoofQCat A W).obj).obj (op ⦋1⦌))) =
      (internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u}).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((ihom PullbackCornerShape.{u}).obj A.obj).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op yval) :
          ((Δ[1] : SSet.{u}) ⊗ (ihom PullbackCornerShape.{u}).obj A.obj).obj (op ⦋1⦌)) := by
    have hlift := SSet.Subcomplex.lift_ι
      (((Δ[1] : SSet.{u}) ◁ (rightRoofQCatIncl A W).hom) ≫
        internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u})
      (rightRoofHomotopy_range A W)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlift (op ⦋1⦌)) _
  change W.marked ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj k).app (op ⦋1⦌)
    ((rightRoofQCatIncl A W).hom.app (op ⦋1⦌) _))
  rw [hcomp, internalHomPrecompHomotopy_eval_vertex_edge]
  obtain ⟨c, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective k
  unfold pullbackCornerLeftHomotopy
  rw [nerveNatTransHomotopy_vertex]
  rcases c with ⟨c⟩
  cases c with
  | none =>
    change W.marked ((internalHomVertexMap PullbackCornerShape.{u} A.obj yval).app (op ⦋1⦌)
      (CategoryTheory.nerve.edgeMk (C := PullbackCornerIndex.{u})
        (𝟙 (ULift.up WalkingCospan.one : PullbackCornerIndex.{u}))).edge)
    rw [CategoryTheory.nerve.edgeMk_id]
    have heq := map_edge_id_eq (internalHomVertexMap PullbackCornerShape.{u} A.obj yval)
      (CategoryTheory.nerveEquiv.symm (ULift.up WalkingCospan.one : PullbackCornerIndex.{u}))
    exact heq.symm ▸ W.id_marked _
  | some p =>
    cases p with
    | left =>
      change W.marked ((internalHomVertexMap PullbackCornerShape.{u} A.obj yval).app (op ⦋1⦌)
        (CategoryTheory.nerve.edgeMk (C := PullbackCornerIndex.{u})
          (𝟙 (ULift.up WalkingCospan.left : PullbackCornerIndex.{u}))).edge)
      rw [CategoryTheory.nerve.edgeMk_id]
      have heq := map_edge_id_eq (internalHomVertexMap PullbackCornerShape.{u} A.obj yval)
        (CategoryTheory.nerveEquiv.symm (ULift.up WalkingCospan.left : PullbackCornerIndex.{u}))
      exact heq.symm ▸ W.id_marked _
    | right =>
      change W.marked ((internalHomVertexMap PullbackCornerShape.{u} A.obj yval).app (op ⦋1⦌)
        (CategoryTheory.nerve.edgeMk (C := PullbackCornerIndex.{u})
          (x := ULift.up WalkingCospan.right) (y := ULift.up WalkingCospan.one)
          WalkingCospan.Hom.inr).edge)
      rw [pullbackCorner_inr_edge_eq]
      exact y.property (0 : Fin 1)

/-- **Unconditional right-roof `W`-localization equivalence**: for every quasicategory `A` and
every edge marking `W`, the degenerate-roof inclusion `Fun(Δ[1], A) ⟶ rightRoofQCat A W` is an
`IsWLocalizationEquivalence`. -/
theorem arrowToRightRoof_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (rightRoofEdgeMarking A W)
      (arrowToRightRoof A W).hom
      (arrowToRightRoof_preservesMarking A W) :=
  (isWLocalizationEquivalence_of_markedDeformationRetract
    (arrowToRightRoof A W).hom (rightRoofToArrow A W).hom
    (congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow A W))
    (arrowToRightRoof_preservesMarking A W)
    (rightRoofToArrow_preservesMarking A W)
    (Or.inl ⟨rightRoofHomotopy A W, rightRoofHomotopy_at_zero A W,
      rightRoofHomotopy_at_one A W, rightRoofHomotopy_marked A W⟩)).1

/-- **Unconditional right-roof projection `W`-localization equivalence**: for every quasicategory
`A` and every edge marking `W`, `rightRoofToArrow A W : rightRoofQCat A W ⟶ Fun(Δ[1], A)` is an
`IsWLocalizationEquivalence`. -/
theorem rightRoofToArrow_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    IsWLocalizationEquivalence
      (rightRoofEdgeMarking A W)
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (rightRoofToArrow A W).hom
      (rightRoofToArrow_preservesMarking A W) :=
  (isWLocalizationEquivalence_of_markedDeformationRetract
    (arrowToRightRoof A W).hom (rightRoofToArrow A W).hom
    (congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow A W))
    (arrowToRightRoof_preservesMarking A W)
    (rightRoofToArrow_preservesMarking A W)
    (Or.inl ⟨rightRoofHomotopy A W, rightRoofHomotopy_at_zero A W,
      rightRoofHomotopy_at_one A W, rightRoofHomotopy_marked A W⟩)).2

/-- **Bidirectional right-roof arrow localization criterion**: for any `ell : A ⟶ L`,
`functorQCatPostcomp Δ[1] ell` is a `pointwiseEdgeMarking Δ[1] W`-localization if and only if
`rightRoofToArrow A W ≫ functorQCatPostcomp Δ[1] ell` is a `rightRoofEdgeMarking A W`-localization. -/
theorem mappingLocalization_arrow_iff_rightRoof
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) :
    MappingQuasicategoryLocalizationProperty
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) ↔
      MappingQuasicategoryLocalizationProperty
        (rightRoofEdgeMarking A W)
        (rightRoofToArrow A W ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) := by
  constructor
  · intro hArrow
    exact mappingLocalization_of_isWLocalizationEquivalence_comp
      (rightRoofToArrow_preservesMarking A W)
      (rightRoofToArrow_isWLocalizationEquivalence A W)
      hArrow
  · intro hRoof
    have hcomp := mappingLocalization_of_isWLocalizationEquivalence_comp
      (arrowToRightRoof_preservesMarking A W)
      (arrowToRightRoof_isWLocalizationEquivalence A W)
      hRoof
    have hseq :
        arrowToRightRoof A W ≫
          (rightRoofToArrow A W ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) =
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change (arrowToRightRoof A W).hom ≫
          ((rightRoofToArrow A W).hom ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell).hom) = _
      rw [← Category.assoc,
        show (arrowToRightRoof A W).hom ≫ (rightRoofToArrow A W).hom = 𝟙 _ from
          congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow A W),
        Category.id_comp]
    rwa [hseq] at hcomp

/-! ### Dual Left-Roof Quasicategory & Marked Deformation Retraction -/

/-- A span vertex `Y ⟵ X ⟶ Z` in `Fun(PushoutCornerShape, A)` is a **left roof** with respect
to `W` when its left leg `X ⟶ Y` is marked in `W`. -/
def isLeftRoofVertex (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (c : (functorQCat PushoutCornerShape.{u} A
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)).obj _⦋0⦌) : Prop :=
  W.marked ((internalHomVertexMap PushoutCornerShape.{u} A.obj c).app (op ⦋1⦌)
    (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))

/-- The **left-roof quasicategory** `L_W(A) ⊆ Fun(PushoutCornerShape, A)`: the full
sub-quasicategory spanned by spans `Y ⟵^w X ⟶ Z` with `w ∈ W`. -/
noncomputable def leftRoofQCat (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) : SSet.QCat.{u} :=
  fullSubQCat
    (functorQCat PushoutCornerShape.{u} A
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} A))
    (isLeftRoofVertex A W)

/-- Canonical inclusion `leftRoofQCat A W ⟶ Fun(PushoutCornerShape, A)`. -/
noncomputable def leftRoofQCatIncl (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    leftRoofQCat A W ⟶
      functorQCat PushoutCornerShape.{u} A
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) :=
  fullSubQCatIncl
    (functorQCat PushoutCornerShape.{u} A
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} A))
    (isLeftRoofVertex A W)

/-- Pointwise `W`-marking on `leftRoofQCat A W`, pulled back from
`pointwiseEdgeMarking PushoutCornerShape W`. -/
noncomputable def leftRoofEdgeMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    EdgeMarking (leftRoofQCat A W).obj :=
  pullbackEdgeMarkingAlong (leftRoofQCatIncl A W).hom
    (pointwiseEdgeMarking PushoutCornerShape.{u} W)

private lemma pushoutCornerLeft_comp_rightRetract_edge :
    pushoutCornerRightRetract.{u}.app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
    (SSet.Edge.id stdSimplex1Vertex0).edge := by
  apply SSet.stdSimplex.ext; intro j
  fin_cases j <;> rfl

private lemma internalHomPrecomp_rightRetract_isLeftRoofVertex
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (a : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌) :
    isLeftRoofVertex A W
      ((internalHomPrecomp pushoutCornerRightRetract.{u} A.obj).app (op ⦋0⦌) a) := by
  unfold isLeftRoofVertex
  have hmap :
      internalHomVertexMap PushoutCornerShape.{u} A.obj
        ((internalHomPrecomp pushoutCornerRightRetract.{u} A.obj).app (op ⦋0⦌) a) =
      pushoutCornerRightRetract.{u} ≫ internalHomVertexMap (Δ[1] : SSet.{u}) A.obj a := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    rfl
  rw [hmap]
  change W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) A.obj a).app (op ⦋1⦌)
    (pushoutCornerRightRetract.{u}.app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
  rw [pushoutCornerLeft_comp_rightRetract_edge, map_edge_id_eq]
  exact W.id_marked _

private lemma arrowToLeftRoof_range (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    SSet.Subcomplex.range (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj) ≤
      fullSubcomplexOnVertices
        (functorQCat PushoutCornerShape.{u} A
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)).obj
        (isLeftRoofVertex A W) := by
  rintro U _ ⟨x, rfl⟩ i
  change isLeftRoofVertex A W
    (((ihom PushoutCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((internalHomPrecomp pushoutCornerRightRetract.{u} A.obj).app U x))
  rw [← NatTrans.naturality_apply (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj)
    (SimplexCategory.const ⦋0⦌ U.unop i).op x]
  exact internalHomPrecomp_rightRetract_isLeftRoofVertex A W _

/-- Canonical inclusion `Fun(Δ[1], A) ⟶ leftRoofQCat A W` sending an arrow `X ⟶ Y` to the
degenerate left roof `X ⟵^{id} X ⟶ Y`. -/
noncomputable def arrowToLeftRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A) ⟶
      leftRoofQCat A W :=
  ObjectProperty.homMk
    (SSet.Subcomplex.lift (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj)
      (arrowToLeftRoof_range A W))

/-- Canonical arrow projection `leftRoofQCat A W ⟶ Fun(Δ[1], A)` restricting a left roof
`Y ⟵^w X ⟶ Z` to its right leg `X ⟶ Z`. -/
noncomputable def leftRoofToArrow (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    leftRoofQCat A W ⟶
      functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A) :=
  ObjectProperty.homMk
    ((leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj)

theorem arrowToLeftRoof_comp_incl (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    arrowToLeftRoof A W ≫ leftRoofQCatIncl A W =
      ObjectProperty.homMk (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact SSet.Subcomplex.lift_ι (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj)
    (arrowToLeftRoof_range A W)

theorem arrowToLeftRoof_comp_leftRoofToArrow (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    arrowToLeftRoof A W ≫ leftRoofToArrow A W = 𝟙 _ := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  let incl : (leftRoofQCat A W).obj ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    (leftRoofQCatIncl A W).hom
  let arr : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ (leftRoofQCat A W).obj :=
    (arrowToLeftRoof A W).hom
  change arr ≫ (incl ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj) = 𝟙 _
  rw [← Category.assoc,
    show arr ≫ incl = internalHomPrecomp pushoutCornerRightRetract.{u} A.obj from
      congrArg (·.hom) (arrowToLeftRoof_comp_incl A W),
    internalHomPrecomp_comp, pushoutCornerRightInclusion_comp_retract]
  simp [internalHomPrecomp]

theorem arrowToLeftRoof_preservesMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    ∀ e : (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj _⦋1⦌,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e →
        (leftRoofEdgeMarking A W).marked ((arrowToLeftRoof A W).hom.app (op ⦋1⦌) e) := by
  intro e he k
  let e0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := e
  have hev := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) pushoutCornerRightRetract.{u} k)
      (op ⦋1⦌)) e0
  change W.marked ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj k).app (op ⦋1⦌)
    ((internalHomPrecomp pushoutCornerRightRetract.{u} A.obj).app (op ⦋1⦌) e0))
  exact hev.symm ▸ he (pushoutCornerRightRetract.{u}.app (op ⦋0⦌) k)

theorem leftRoofToArrow_preservesMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    ∀ e : (leftRoofQCat A W).obj _⦋1⦌,
      (leftRoofEdgeMarking A W).marked e →
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked
          ((leftRoofToArrow A W).hom.app (op ⦋1⦌) e) := by
  intro e he k
  let e' : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋1⦌ :=
    (leftRoofQCatIncl A W).hom.app (op ⦋1⦌) e
  have hev := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) pushoutCornerRightInclusion.{u} k)
      (op ⦋1⦌)) e'
  change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj k).app (op ⦋1⦌)
    ((internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj).app (op ⦋1⦌) e'))
  exact hev.symm ▸ he (pushoutCornerRightInclusion.{u}.app (op ⦋0⦌) k)

private lemma leftRoofHomotopy_range (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    SSet.Subcomplex.range
      (((Δ[1] : SSet.{u}) ◁ (leftRoofQCatIncl A W).hom) ≫
        internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u}) ≤
      fullSubcomplexOnVertices
        (functorQCat PushoutCornerShape.{u} A
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)).obj
        (isLeftRoofVertex A W) := by
  rintro U _ ⟨p, rfl⟩ i
  let p' : ((Δ[1] : SSet.{u}) ⊗ (ihom PushoutCornerShape.{u}).obj A.obj).obj U :=
    (p.1, (leftRoofQCatIncl A W).hom.app U p.2)
  change isLeftRoofVertex A W
    (((ihom PushoutCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u}).app U p'))
  rw [internalHomPrecompHomotopy_vertex_at (A := A.obj) pushoutCornerRightHomotopy.{u}
    (pushoutCornerRightRetract.{u} ≫ pushoutCornerRightInclusion.{u})
    (𝟙 PushoutCornerShape.{u})
    pushoutCornerRightHomotopy_at_zero pushoutCornerRightHomotopy_at_one p' i]
  split_ifs
  · rw [← internalHomPrecomp_comp]
    exact internalHomPrecomp_rightRetract_isLeftRoofVertex A W _
  · have hmem := p.2.property i
    have hid : internalHomPrecomp (𝟙 PushoutCornerShape.{u}) A.obj = 𝟙 _ := by
      simp [internalHomPrecomp]
    rw [hid]
    exact hmem

/-- Marked deformation-retraction homotopy on `leftRoofQCat A W` from
`leftRoofToArrow A W ≫ arrowToLeftRoof A W` to `𝟙`. -/
noncomputable def leftRoofHomotopy (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (Δ[1] : SSet.{u}) ⊗ (leftRoofQCat A W).obj ⟶ (leftRoofQCat A W).obj :=
  SSet.Subcomplex.lift
    (((Δ[1] : SSet.{u}) ◁ (leftRoofQCatIncl A W).hom) ≫
      internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u})
    (leftRoofHomotopy_range A W)

theorem leftRoofHomotopy_at_zero (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 (leftRoofQCat A W).obj) ≫ leftRoofHomotopy A W =
      (leftRoofToArrow A W ≫ arrowToLeftRoof A W).hom := by
  let incl : (leftRoofQCat A W).obj ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    (leftRoofQCatIncl A W).hom
  let arr : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ (leftRoofQCat A W).obj :=
    (arrowToLeftRoof A W).hom
  have : Mono incl := inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
  apply (cancel_mono incl).1
  rw [Category.assoc, show leftRoofHomotopy A W ≫ incl =
      ((Δ[1] : SSet.{u}) ◁ incl) ≫
        internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u} from
      SSet.Subcomplex.lift_ι _ (leftRoofHomotopy_range A W)]
  rw [← Category.assoc]
  have hlift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (leftRoofQCat A W).obj) ≫
        ((Δ[1] : SSet.{u}) ◁ incl) =
      incl ≫
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
          (𝟙 ((ihom PushoutCornerShape.{u}).obj A.obj)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · simp
  rw [hlift, Category.assoc,
    internalHomPrecompHomotopy_at_vertex _ _ _ pushoutCornerRightHomotopy_at_zero]
  change incl ≫
      internalHomPrecomp (pushoutCornerRightRetract.{u} ≫ pushoutCornerRightInclusion.{u}) A.obj =
    (incl ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj) ≫ arr ≫ incl
  rw [show arr ≫ incl = internalHomPrecomp pushoutCornerRightRetract.{u} A.obj from
      congrArg (·.hom) (arrowToLeftRoof_comp_incl A W),
    Category.assoc, internalHomPrecomp_comp]

theorem leftRoofHomotopy_at_one (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 (leftRoofQCat A W).obj) ≫ leftRoofHomotopy A W =
      𝟙 (leftRoofQCat A W).obj := by
  let incl : (leftRoofQCat A W).obj ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    (leftRoofQCatIncl A W).hom
  have : Mono incl := inferInstanceAs (Mono (fullSubcomplexOnVertices _ _).ι)
  apply (cancel_mono incl).1
  rw [Category.assoc, show leftRoofHomotopy A W ≫ incl =
      ((Δ[1] : SSet.{u}) ◁ incl) ≫
        internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u} from
      SSet.Subcomplex.lift_ι _ (leftRoofHomotopy_range A W)]
  rw [← Category.assoc]
  have hlift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (leftRoofQCat A W).obj) ≫
        ((Δ[1] : SSet.{u}) ◁ incl) =
      incl ≫
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 ((ihom PushoutCornerShape.{u}).obj A.obj)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · simp
  rw [hlift, Category.assoc,
    internalHomPrecompHomotopy_at_vertex _ _ _ pushoutCornerRightHomotopy_at_one]
  simp [internalHomPrecomp]

private lemma pushoutCorner_fst_edge_eq :
    (CategoryTheory.nerve.edgeMk (C := PushoutCornerIndex.{u})
      (x := ULift.up WalkingSpan.zero) (y := ULift.up WalkingSpan.left)
      WalkingSpan.Hom.fst).edge =
    pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  refine CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by fin_cases i <;> rfl)
    (h_map := fun i j f ↦ ?_)
  have hij : i ≤ j := leOfHom f
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd hij (by decide)
  · rfl

theorem leftRoofHomotopy_marked (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (y : (leftRoofQCat A W).obj _⦋0⦌) :
    (leftRoofEdgeMarking A W).marked
      ((leftRoofHomotopy A W).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
          ((Δ[1] : SSet.{u}) ⊗ (leftRoofQCat A W).obj).obj (op ⦋1⦌))) := by
  intro k
  let yval : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋0⦌ :=
    (leftRoofQCatIncl A W).hom.app (op ⦋0⦌) y
  have hcomp :
      (leftRoofQCatIncl A W).hom.app (op ⦋1⦌)
        ((leftRoofHomotopy A W).app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
            ((Δ[1] : SSet.{u}) ⊗ (leftRoofQCat A W).obj).obj (op ⦋1⦌))) =
      (internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u}).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((ihom PushoutCornerShape.{u}).obj A.obj).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op yval) :
          ((Δ[1] : SSet.{u}) ⊗ (ihom PushoutCornerShape.{u}).obj A.obj).obj (op ⦋1⦌)) := by
    have hlift := SSet.Subcomplex.lift_ι
      (((Δ[1] : SSet.{u}) ◁ (leftRoofQCatIncl A W).hom) ≫
        internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u})
      (leftRoofHomotopy_range A W)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlift (op ⦋1⦌)) _
  change W.marked ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj k).app (op ⦋1⦌)
    ((leftRoofQCatIncl A W).hom.app (op ⦋1⦌) _))
  rw [hcomp, internalHomPrecompHomotopy_eval_vertex_edge]
  obtain ⟨c, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective k
  unfold pushoutCornerRightHomotopy
  rw [nerveNatTransHomotopy_vertex]
  rcases c with ⟨c⟩
  cases c with
  | none =>
    change W.marked ((internalHomVertexMap PushoutCornerShape.{u} A.obj yval).app (op ⦋1⦌)
      (CategoryTheory.nerve.edgeMk (C := PushoutCornerIndex.{u})
        (𝟙 (ULift.up WalkingSpan.zero : PushoutCornerIndex.{u}))).edge)
    rw [CategoryTheory.nerve.edgeMk_id]
    have heq := map_edge_id_eq (internalHomVertexMap PushoutCornerShape.{u} A.obj yval)
      (CategoryTheory.nerveEquiv.symm (ULift.up WalkingSpan.zero : PushoutCornerIndex.{u}))
    exact heq.symm ▸ W.id_marked _
  | some p =>
    cases p with
    | left =>
      change W.marked ((internalHomVertexMap PushoutCornerShape.{u} A.obj yval).app (op ⦋1⦌)
        (CategoryTheory.nerve.edgeMk (C := PushoutCornerIndex.{u})
          (x := ULift.up WalkingSpan.zero) (y := ULift.up WalkingSpan.left)
          WalkingSpan.Hom.fst).edge)
      rw [pushoutCorner_fst_edge_eq]
      exact y.property (0 : Fin 1)
    | right =>
      change W.marked ((internalHomVertexMap PushoutCornerShape.{u} A.obj yval).app (op ⦋1⦌)
        (CategoryTheory.nerve.edgeMk (C := PushoutCornerIndex.{u})
          (𝟙 (ULift.up WalkingSpan.right : PushoutCornerIndex.{u}))).edge)
      rw [CategoryTheory.nerve.edgeMk_id]
      have heq := map_edge_id_eq (internalHomVertexMap PushoutCornerShape.{u} A.obj yval)
        (CategoryTheory.nerveEquiv.symm (ULift.up WalkingSpan.right : PushoutCornerIndex.{u}))
      exact heq.symm ▸ W.id_marked _

/-- **Unconditional left-roof `W`-localization equivalence**: for every quasicategory `A` and
every edge marking `W`, the degenerate-roof inclusion `Fun(Δ[1], A) ⟶ leftRoofQCat A W` is an
`IsWLocalizationEquivalence`. -/
theorem arrowToLeftRoof_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (leftRoofEdgeMarking A W)
      (arrowToLeftRoof A W).hom
      (arrowToLeftRoof_preservesMarking A W) :=
  (isWLocalizationEquivalence_of_markedDeformationRetract
    (arrowToLeftRoof A W).hom (leftRoofToArrow A W).hom
    (congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow A W))
    (arrowToLeftRoof_preservesMarking A W)
    (leftRoofToArrow_preservesMarking A W)
    (Or.inr ⟨leftRoofHomotopy A W, leftRoofHomotopy_at_zero A W,
      leftRoofHomotopy_at_one A W, leftRoofHomotopy_marked A W⟩)).1

/-- **Unconditional left-roof projection `W`-localization equivalence**: for every quasicategory
`A` and every edge marking `W`, `leftRoofToArrow A W : leftRoofQCat A W ⟶ Fun(Δ[1], A)` is an
`IsWLocalizationEquivalence`. -/
theorem leftRoofToArrow_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    IsWLocalizationEquivalence
      (leftRoofEdgeMarking A W)
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (leftRoofToArrow A W).hom
      (leftRoofToArrow_preservesMarking A W) :=
  (isWLocalizationEquivalence_of_markedDeformationRetract
    (arrowToLeftRoof A W).hom (leftRoofToArrow A W).hom
    (congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow A W))
    (arrowToLeftRoof_preservesMarking A W)
    (leftRoofToArrow_preservesMarking A W)
    (Or.inr ⟨leftRoofHomotopy A W, leftRoofHomotopy_at_zero A W,
      leftRoofHomotopy_at_one A W, leftRoofHomotopy_marked A W⟩)).2

/-- **Bidirectional left-roof arrow localization criterion**: for any `ell : A ⟶ L`,
`functorQCatPostcomp Δ[1] ell` is a `pointwiseEdgeMarking Δ[1] W`-localization if and only if
`leftRoofToArrow A W ≫ functorQCatPostcomp Δ[1] ell` is a `leftRoofEdgeMarking A W`-localization. -/
theorem mappingLocalization_arrow_iff_leftRoof
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) :
    MappingQuasicategoryLocalizationProperty
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) ↔
      MappingQuasicategoryLocalizationProperty
        (leftRoofEdgeMarking A W)
        (leftRoofToArrow A W ≫
          MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) := by
  constructor
  · intro hArrow
    exact mappingLocalization_of_isWLocalizationEquivalence_comp
      (leftRoofToArrow_preservesMarking A W)
      (leftRoofToArrow_isWLocalizationEquivalence A W)
      hArrow
  · intro hRoof
    have hcomp := mappingLocalization_of_isWLocalizationEquivalence_comp
      (arrowToLeftRoof_preservesMarking A W)
      (arrowToLeftRoof_isWLocalizationEquivalence A W)
      hRoof
    have hseq :
        arrowToLeftRoof A W ≫
          (leftRoofToArrow A W ≫
            MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell) =
        MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change (arrowToLeftRoof A W).hom ≫
          ((leftRoofToArrow A W).hom ≫
            (MetrizableBoundedComplexes.functorQCatPostcomp (Δ[1] : SSet.{u}) ell).hom) = _
      rw [← Category.assoc,
        show (arrowToLeftRoof A W).hom ≫ (leftRoofToArrow A W).hom = 𝟙 _ from
          congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow A W),
        Category.id_comp]
    rwa [hseq] at hcomp

end RightRoofAndLeftRoofMarkedEquivalences

/-! ## Section 3: Direct-DG Right-Roof & Left-Roof Localization Specialization -/

namespace MetrizableBoundedComplexes

section DirectDGRightRoofAndLeftRoofLocalization

/-- Direct-DG edge marking typed over `directDGHomotopyCoherentNerveQCat.obj`. -/
abbrev directDGRoofBaseMarking : EdgeMarking directDGHomotopyCoherentNerveQCat.obj :=
  directDGCoherentNerveEdgeMarking

/-- The **direct-DG right-roof quasicategory** `R_W(N_dg(Ch^b_met)) ⊆ Fun(PullbackCornerShape, N_dg)`:
full sub-quasicategory of cospans `X ⟶ Z ⟵^w Y` with `w` a corrected weak equivalence. -/
noncomputable abbrev directDGRightRoofQCat : SSet.QCat.{1} :=
  rightRoofQCat directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Pointwise `W`-marking on `directDGRightRoofQCat`. -/
noncomputable abbrev directDGRightRoofMarking : EdgeMarking directDGRightRoofQCat.obj :=
  rightRoofEdgeMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Degenerate right-roof inclusion `Fun(Δ[1], N_dg) ⟶ directDGRightRoofQCat`. -/
noncomputable abbrev directDGArrowToRightRoof :
    functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat) ⟶
      directDGRightRoofQCat :=
  arrowToRightRoof directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Right-roof arrow projection `directDGRightRoofQCat ⟶ Fun(Δ[1], N_dg)`. -/
noncomputable abbrev directDGRightRoofToArrow :
    directDGRightRoofQCat ⟶
      functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat) :=
  rightRoofToArrow directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Right-roof localization map `directDGRightRoofQCat ⟶ Fun(Δ[1], L_dg)`. -/
noncomputable abbrev directDGRightRoofToLocalizedArrow :
    directDGRightRoofQCat ⟶
      functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat) :=
  directDGRightRoofToArrow ≫
    functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional `IsWLocalizationEquivalence` for `directDGArrowToRightRoof`. -/
theorem directDGArrowToRightRoof_isWLocalizationEquivalence :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
      directDGRightRoofMarking
      directDGArrowToRightRoof.hom
      (arrowToRightRoof_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking) :=
  arrowToRightRoof_isWLocalizationEquivalence
    directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Unconditional `IsWLocalizationEquivalence` for `directDGRightRoofToArrow`. -/
theorem directDGRightRoofToArrow_isWLocalizationEquivalence :
    IsWLocalizationEquivalence
      directDGRightRoofMarking
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
      directDGRightRoofToArrow.hom
      (rightRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking) :=
  rightRoofToArrow_isWLocalizationEquivalence
    directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- **Direct-DG arrow localization iff right-roof localization**. -/
theorem directDG_mappingLocalization_arrow_iff_rightRoof :
    MappingQuasicategoryLocalizationProperty
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) ↔
      MappingQuasicategoryLocalizationProperty
        directDGRightRoofMarking
        directDGRightRoofToLocalizedArrow :=
  mappingLocalization_arrow_iff_rightRoof directDGRoofBaseMarking
    directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional essential surjectivity of `directDGRightRoofToLocalizedArrow` on homotopy
categories, deduced from `functorQCatPostcomp_arrow_essSurj` and the strict section
`directDGArrowToRightRoof`. -/
theorem directDGRightRoofToLocalizedArrow_essSurj :
    (SSet.hoFunctor.map directDGRightRoofToLocalizedArrow.hom).toFunctor.EssSurj where
  mem_essImage Y := by
    have : (SSet.hoFunctor.map
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj :=
      functorQCatPostcomp_arrow_essSurj
    let X := (SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.objPreimage Y
    have hIso := (SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.objObjPreimageIso Y
    have hcomp :
        directDGArrowToRightRoof.hom ≫ directDGRightRoofToLocalizedArrow.hom =
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom := by
      have hsec : directDGArrowToRightRoof.hom ≫ directDGRightRoofToArrow.hom = 𝟙 _ :=
        congrArg (·.hom)
          (arrowToRightRoof_comp_rightRoofToArrow directDGHomotopyCoherentNerveQCat
            directDGRoofBaseMarking)
      change directDGArrowToRightRoof.hom ≫
          (directDGRightRoofToArrow.hom ≫
            (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom) = _
      rw [← Category.assoc, hsec, Category.id_comp]
    refine ⟨(SSet.hoFunctor.map directDGArrowToRightRoof.hom).toFunctor.obj X, ⟨?_⟩⟩
    have hfun :
        (SSet.hoFunctor.map directDGRightRoofToLocalizedArrow.hom).toFunctor.obj
          ((SSet.hoFunctor.map directDGArrowToRightRoof.hom).toFunctor.obj X) =
        (SSet.hoFunctor.map
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.obj X := by
      change (SSet.hoFunctor.map directDGArrowToRightRoof.hom ≫
          SSet.hoFunctor.map directDGRightRoofToLocalizedArrow.hom).toFunctor.obj X = _
      rw [← SSet.hoFunctor.map_comp, hcomp]
    exact eqToIso hfun ≪≫ hIso

/-- The **direct-DG left-roof quasicategory** `L_W(N_dg(Ch^b_met)) ⊆ Fun(PushoutCornerShape, N_dg)`:
full sub-quasicategory of spans `Y ⟵^w X ⟶ Z` with `w` a corrected weak equivalence. -/
noncomputable abbrev directDGLeftRoofQCat : SSet.QCat.{1} :=
  leftRoofQCat directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Pointwise `W`-marking on `directDGLeftRoofQCat`. -/
noncomputable abbrev directDGLeftRoofMarking : EdgeMarking directDGLeftRoofQCat.obj :=
  leftRoofEdgeMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Degenerate left-roof inclusion `Fun(Δ[1], N_dg) ⟶ directDGLeftRoofQCat`. -/
noncomputable abbrev directDGArrowToLeftRoof :
    functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat) ⟶
      directDGLeftRoofQCat :=
  arrowToLeftRoof directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Left-roof arrow projection `directDGLeftRoofQCat ⟶ Fun(Δ[1], N_dg)`. -/
noncomputable abbrev directDGLeftRoofToArrow :
    directDGLeftRoofQCat ⟶
      functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat) :=
  leftRoofToArrow directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Left-roof localization map `directDGLeftRoofQCat ⟶ Fun(Δ[1], L_dg)`. -/
noncomputable abbrev directDGLeftRoofToLocalizedArrow :
    directDGLeftRoofQCat ⟶
      functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat) :=
  directDGLeftRoofToArrow ≫
    functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional `IsWLocalizationEquivalence` for `directDGArrowToLeftRoof`. -/
theorem directDGArrowToLeftRoof_isWLocalizationEquivalence :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
      directDGLeftRoofMarking
      directDGArrowToLeftRoof.hom
      (arrowToLeftRoof_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking) :=
  arrowToLeftRoof_isWLocalizationEquivalence
    directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- Unconditional `IsWLocalizationEquivalence` for `directDGLeftRoofToArrow`. -/
theorem directDGLeftRoofToArrow_isWLocalizationEquivalence :
    IsWLocalizationEquivalence
      directDGLeftRoofMarking
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
      directDGLeftRoofToArrow.hom
      (leftRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking) :=
  leftRoofToArrow_isWLocalizationEquivalence
    directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking

/-- **Direct-DG arrow localization iff left-roof localization**. -/
theorem directDG_mappingLocalization_arrow_iff_leftRoof :
    MappingQuasicategoryLocalizationProperty
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking)
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) ↔
      MappingQuasicategoryLocalizationProperty
        directDGLeftRoofMarking
        directDGLeftRoofToLocalizedArrow :=
  mappingLocalization_arrow_iff_leftRoof directDGRoofBaseMarking
    directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional essential surjectivity of `directDGLeftRoofToLocalizedArrow` on homotopy
categories, deduced from `functorQCatPostcomp_arrow_essSurj` and the strict section
`directDGArrowToLeftRoof`. -/
theorem directDGLeftRoofToLocalizedArrow_essSurj :
    (SSet.hoFunctor.map directDGLeftRoofToLocalizedArrow.hom).toFunctor.EssSurj where
  mem_essImage Y := by
    have : (SSet.hoFunctor.map
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj :=
      functorQCatPostcomp_arrow_essSurj
    let X := (SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.objPreimage Y
    have hIso := (SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.objObjPreimageIso Y
    have hcomp :
        directDGArrowToLeftRoof.hom ≫ directDGLeftRoofToLocalizedArrow.hom =
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom := by
      have hsec : directDGArrowToLeftRoof.hom ≫ directDGLeftRoofToArrow.hom = 𝟙 _ :=
        congrArg (·.hom)
          (arrowToLeftRoof_comp_leftRoofToArrow directDGHomotopyCoherentNerveQCat
            directDGRoofBaseMarking)
      change directDGArrowToLeftRoof.hom ≫
          (directDGLeftRoofToArrow.hom ≫
            (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom) = _
      rw [← Category.assoc, hsec, Category.id_comp]
    refine ⟨(SSet.hoFunctor.map directDGArrowToLeftRoof.hom).toFunctor.obj X, ⟨?_⟩⟩
    have hfun :
        (SSet.hoFunctor.map directDGLeftRoofToLocalizedArrow.hom).toFunctor.obj
          ((SSet.hoFunctor.map directDGArrowToLeftRoof.hom).toFunctor.obj X) =
        (SSet.hoFunctor.map
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.obj X := by
      change (SSet.hoFunctor.map directDGArrowToLeftRoof.hom ≫
          SSet.hoFunctor.map directDGLeftRoofToLocalizedArrow.hom).toFunctor.obj X = _
      rw [← SSet.hoFunctor.map_comp, hcomp]
    exact eqToIso hfun ≪≫ hIso

/-- **Direct-DG `IsWhiskerLeftFullyFaithful` for `Δ[1]` from right-roof localization**. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_rightRoof
    (hRoof : MappingQuasicategoryLocalizationProperty
      directDGRightRoofMarking directDGRightRoofToLocalizedArrow) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_arrow_iff_rightRoof.mpr hRoof)

/-- **Direct-DG `IsWhiskerLeftFullyFaithful` for `Δ[1]` from left-roof localization**. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_leftRoof
    (hRoof : MappingQuasicategoryLocalizationProperty
      directDGLeftRoofMarking directDGLeftRoofToLocalizedArrow) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_arrow_iff_leftRoof.mpr hRoof)

/-- **Direct-DG `IsWhiskerLeftFullyFaithful` for `SquareShape` from iterated `Δ[1]`
localization**. -/
theorem directDG_isWhiskerLeftFullyFaithful_squareShape_of_iteratedArrow
    (hIterArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGRoofBaseMarking))
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    SquareShape.{1}
    (mappingLocalization_functorQCatPostcomp_squareShape hIterArrow)

end DirectDGRightRoofAndLeftRoofLocalization

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
