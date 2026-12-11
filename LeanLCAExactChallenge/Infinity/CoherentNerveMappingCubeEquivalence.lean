/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingHigherLift
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceTwoOfThree
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-! # Bicategorical equivalence for pinched-cube and right mapping-space comparisons

This module proves unconditionally that for every Kan-enriched simplicial category `C` and
objects `X Y : C`, the pinched-cube comparison
`rightMappingCubeProjRightQCatMap C X Y : coherentHomQCat C X Y ⟶ rightMappingSpaceQRightQCat C X Y`
is a bicategorical equivalence in `SSet.QCat`, and therefore closes
`coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence`.

The proof proceeds in five stages:
1. Kan fibration (`SSet.anodyneExtensions.rlp`) and relative homotopy lifting utilities, showing
   that `∀ m, RelativeHomotopyLiftAt F m` implies `IsBicategoricalEquivalence F` for any map `F`
   into a Kan complex.
2. Cogluing lemma for pullbacks of Kan fibrations along bicategorical equivalences (factoring
   through right properness and fiberwise relative homotopy lifting via `Λ[1, 1]`, `Λ[1, 0]`,
   and `Λ[2, 0]` pushout-products).
3. Explicit subcomplex identification `Q_!(S) ≅ Q_S ⊆ Q^n` for every subcomplex
   `S : SSet.Subcomplex Δ[n]`, yielding `Mono (rightMappingCubeLeft.map S.ι)`.
4. Finite subcomplex strong induction on the face count of `S : SSet.Subcomplex Δ[n]` proving
   `IsBicategoricalEquivalence (pre (rightMappingCubeProjLeft.app S))` on `(ihom -).obj K` for
   every Kan complex `K`, in particular for `S = ∂Δ[m]`.
5. Fiberwise relative homotopy lifting for `rightMappingCubeProjRight.app K` via the canonical
   comparison `Q_!(A ⊗ B) ⟶ Q_!(A) ⊗ B`, closing `rightMappingCubeProjRightQCatMap` and
   `coherentArrowRightMappingSpaceQCatMap` unconditionally.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Kan fibrations and relative homotopy lifting -/

section KanFibrationUtilities

private lemma natTrans_app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) : f.app U x = g.app U x := by
  rw [h]

private lemma natTrans_nat_eq {X Y : SSet.{u}} (f : X ⟶ Y) {U V : SimplexCategoryᵒᵖ}
    (α : U ⟶ V) (x : X.obj U) : f.app V (X.map α x) = Y.map α (f.app U x) :=
  ConcreteCategory.congr_hom (f.naturality α) x

open SSet.modelCategoryQuillen in
/-- Precomposition along any monomorphism into a Kan complex is a Kan fibration
(`SSet.anodyneExtensions.rlp`). -/
theorem pre_mono_mem_anodyneExtensions_rlp
    {A B Q : SSet.{u}} {i : A ⟶ B} [SSet.KanComplex Q] [Mono i] :
    SSet.anodyneExtensions.rlp ((MonoidalClosed.pre i).app Q) := by
  intro K L j hj
  rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (Limits.terminalIsTerminal : IsTerminal (⊤_ SSet.{u}))]
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hbox : SSet.anodyneExtensions sq.ι :=
    SSet.anodyneExtensions_pushoutObjObjι sq hj
  have hp : SSet.modelCategoryQuillen.J.rlp (Limits.terminalIsTerminal.from Q) := by
    rw [← SSet.modelCategoryQuillen.fibration_iff]
    exact (isFibrant_iff Q).1 inferInstance
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hbox
  exact hbox _ hp

/-- The pullback of a Kan fibration (`SSet.anodyneExtensions.rlp`) along any morphism is again
a Kan fibration. -/
theorem anodyneExtensions_rlp_of_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) (hp : SSet.anodyneExtensions.rlp p) :
    SSet.anodyneExtensions.rlp fst := by
  intro K L j hj
  have : HasLiftingProperty j p := hp j hj
  constructor
  intro u v sq
  have sq' : CommSq (u ≫ snd) j p (v ≫ g) :=
    ⟨by rw [Category.assoc, ← hpb.w, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{
    l := hpb.lift v sq'.lift sq'.fac_right.symm
    fac_left := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, sq.w]
      · rw [Category.assoc, hpb.lift_snd, sq'.fac_left]
    fac_right := hpb.lift_fst _ _ _
  }⟩⟩

open SSet.modelCategoryQuillen in
/-- If `p : E ⟶ B` is a Kan fibration and `B` is a Kan complex, then `E` is a Kan complex. -/
theorem kanComplex_of_anodyneExtensions_rlp
    {E B : SSet.{u}} {p : E ⟶ B} [SSet.KanComplex B]
    (hp : SSet.anodyneExtensions.rlp p) :
    SSet.KanComplex E := by
  apply (isFibrant_iff E).2
  change Fibration (Limits.terminalIsTerminal.from E)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L j hj
  have hj_an : SSet.anodyneExtensions j := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    intro _ _ _ hp'
    exact hp' _ hj
  have : HasLiftingProperty j p := hp j hj_an
  have hB : SSet.modelCategoryQuillen.J.rlp (Limits.terminalIsTerminal.from B) := by
    rw [← SSet.modelCategoryQuillen.fibration_iff]
    exact (isFibrant_iff B).1 inferInstance
  have : HasLiftingProperty j (Limits.terminalIsTerminal.from B) := hB j hj
  have hcomp : p ≫ Limits.terminalIsTerminal.from B = Limits.terminalIsTerminal.from E :=
    Limits.terminalIsTerminal.hom_ext _ _
  rw [← hcomp]
  infer_instance

/-- For any morphism `F : X ⟶ Y` in `SSet.QCat` whose codomain is a Kan complex,
relative homotopy lifting in all dimensions `m : ℕ` implies `IsBicategoricalEquivalence F`. -/
theorem isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) [SSet.KanComplex Y.obj]
    (hrel : ∀ m : ℕ, RelativeHomotopyLiftAt F m) :
    IsBicategoricalEquivalence F := by
  have hchoice : ∀ y : Y.obj _⦋0⦌,
      ∃ (x : X.obj _⦋0⦌) (e : SSet.Edge (F.hom.app (op ⦋0⦌) x) y),
        EdgeIsEquivalence e := by
    intro y
    have hbd0_empty : ∀ {U : SimplexCategoryᵒᵖ},
        (SSet.boundary.{u} 0 : SSet.{u}).obj U → False := by
      intro U ⟨z, hz⟩
      rw [SSet.boundary_zero] at hz
      exact hz
    let fX : (SSet.boundary.{u} 0 : SSet.{u}) ⟶ X.obj :=
      { app := fun _ ↦ TypeCat.ofHom fun z ↦ False.elim (hbd0_empty z)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z; exact False.elim (hbd0_empty z) }
    let g₀ : (Δ[0] : SSet.{u}) ⟶ Y.obj := SSet.yonedaEquiv.symm y
    have hcompat : fX ≫ F.hom = (SSet.boundary.{u} 0).ι ≫ g₀ := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (hbd0_empty z)
    obtain ⟨lX, K, _, hK0, hK1, _⟩ := hrel 0 fX g₀ hcompat
    let edgeMap : (Δ[1] : SSet.{u}) ⟶ Y.obj :=
      { app := fun U ↦ TypeCat.ofHom fun t ↦
          (MonoidalClosed.uncurry K).app U
            ((t, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) :
              ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U)
        naturality := fun U V α ↦ by
          apply ConcreteCategory.hom_ext; intro t
          have hnat := natTrans_nat_eq (MonoidalClosed.uncurry K) α
            ((t, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) :
              ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U)
          have h0 : (Δ[0] : SSet.{u}).map α
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0) := by
            apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)
          change (MonoidalClosed.uncurry K).app V
              ((Δ[1] : SSet.{u}).map α t,
                (Δ[0] : SSet.{u}).map α
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
              Y.obj.map α ((MonoidalClosed.uncurry K).app U
                (t, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) at hnat
          rw [h0] at hnat
          exact hnat }
    have hsrc : Y.obj.δ 1 (SSet.yonedaEquiv edgeMap) =
        F.hom.app (op ⦋0⦌) (SSet.yonedaEquiv lX) := by
      have h1 : Y.obj.δ 1 (SSet.yonedaEquiv edgeMap) =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap) :=
        (natTrans_nat_eq edgeMap (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
      rw [h1]
      have hcomp : SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap = lX ≫ F.hom := by
        rw [← hK0]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have hz : z = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
          apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)
        subst hz
        have hv : ((SSet.stdSimplex.δ (1 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
          apply SSet.stdSimplex.ext; intro i; rfl
        change (MonoidalClosed.uncurry K).app U
            ((SSet.stdSimplex.δ (1 : Fin 2)).app U _, _) =
          (K ≫ (MonoidalCategory.leftUnitor _).inv ≫
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0) ⊗ₘ 𝟙 _) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U _
        rw [hv]
        rfl
      rw [hcomp, SSet.yonedaEquiv_comp]
    have htgt : Y.obj.δ 0 (SSet.yonedaEquiv edgeMap) = y := by
      have h0 : Y.obj.δ 0 (SSet.yonedaEquiv edgeMap) =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap) :=
        (natTrans_nat_eq edgeMap (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
      rw [h0]
      have hcomp : SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap = g₀ := by
        rw [← hK1]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        have hz : z = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
          apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)
        subst hz
        have hv : ((SSet.stdSimplex.δ (0 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit := by
          apply SSet.stdSimplex.ext; intro i; rfl
        change (MonoidalClosed.uncurry K).app U
            ((SSet.stdSimplex.δ (0 : Fin 2)).app U _, _) =
          (K ≫ (MonoidalCategory.leftUnitor _).inv ≫
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1) ⊗ₘ 𝟙 _) ≫
            (ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U _
        rw [hv]
        rfl
      rw [hcomp]
      exact Equiv.apply_symm_apply _ _
    let e : SSet.Edge (F.hom.app (op ⦋0⦌) (SSet.yonedaEquiv lX)) y :=
      SSet.Edge.mk (SSet.yonedaEquiv edgeMap) hsrc htgt
    exact ⟨SSet.yonedaEquiv lX, e, edgeIsEquivalence_of_kan Y.obj e⟩
  let choices : EndpointFiberObjectChoice F :=
    { preimage := fun y ↦ (hchoice y).choose
      counitEdge := fun y ↦ (hchoice y).choose_spec.choose
      counitEdge_isEquivalence := fun y ↦ (hchoice y).choose_spec.choose_spec }
  have hpos : ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj F) :=
    fun n ↦ counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift
      F n (hrel (n + 1))
  exact isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP F
    (counitMappingCylinderProj_monoRLP_of_posBoundaryLifts F choices hpos)

end KanFibrationUtilities

/-! ## Section 2: Cogluing lemma for pullbacks of Kan fibrations -/

section KanPullbackCogluing

private lemma uncurry_comp_eval₀ {X Y : SSet.{u}} (K : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (MonoidalClosed.uncurry K).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x) =
      (K ≫ internalHomEdgeEval₀ Y).app U x := by
  have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 =
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [hv]
  rfl

private lemma uncurry_comp_eval₁ {X Y : SSet.{u}} (K : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (MonoidalClosed.uncurry K).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x) =
      (K ≫ internalHomEdgeEval₁ Y).app U x := by
  have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 =
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [hv]
  rfl

private lemma ihom_map_comp_eval₀' {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₀ B =
      internalHomEdgeEval₀ A ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  rw [← uncurry_comp_eval₀]
  have huncurry : MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map f) =
      MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A)) ≫ f := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f), MonoidalClosed.uncurry_natural_right]
  rw [huncurry, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [uncurry_comp_eval₀]
  rw [Category.id_comp]; rfl

private lemma ihom_map_comp_eval₁' {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₁ B =
      internalHomEdgeEval₁ A ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  rw [← uncurry_comp_eval₁]
  have huncurry : MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map f) =
      MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A)) ≫ f := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f), MonoidalClosed.uncurry_natural_right]
  rw [huncurry, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [uncurry_comp_eval₁]
  rw [Category.id_comp]; rfl

private lemma horn11_app_eq {U : SimplexCategoryᵒᵖ}
    (t : (SSet.horn.{u} 1 (1 : Fin 2) : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (1 : Fin 2)).ι.app U t =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
  rcases t with ⟨t, ht⟩
  apply SSet.stdSimplex.ext
  intro a
  have hne : (SSet.stdSimplex.objEquiv t).toOrderHom a ≠ 0 := by
    intro h0
    have hmem : (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom := ⟨a, h0⟩
    rw [SSet.mem_horn_iff] at ht
    have hsub : Set.range (SSet.stdSimplex.objEquiv t).toOrderHom ∪ {(1 : Fin 2)} = Set.univ := by
      ext j; fin_cases j <;> simp [hmem]
    exact ht hsub
  change (SSet.stdSimplex.objEquiv t).toOrderHom a = (1 : Fin 2)
  generalize hval : (SSet.stdSimplex.objEquiv t).toOrderHom a = j at hne ⊢
  fin_cases j
  · exact absurd rfl hne
  · rfl

private lemma horn10_app_eq {U : SimplexCategoryᵒᵖ}
    (t : (SSet.horn.{u} 1 (0 : Fin 2) : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι.app U t =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
  rcases t with ⟨t, ht⟩
  apply SSet.stdSimplex.ext
  intro a
  have hne : (SSet.stdSimplex.objEquiv t).toOrderHom a ≠ 1 := by
    intro h1
    have hmem : (1 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom := ⟨a, h1⟩
    rw [SSet.mem_horn_iff] at ht
    have hsub : Set.range (SSet.stdSimplex.objEquiv t).toOrderHom ∪ {(0 : Fin 2)} = Set.univ := by
      ext j; fin_cases j <;> simp [hmem]
    exact ht hsub
  change (SSet.stdSimplex.objEquiv t).toOrderHom a = (0 : Fin 2)
  generalize hval : (SSet.stdSimplex.objEquiv t).toOrderHom a = j at hne ⊢
  fin_cases j
  · rfl
  · exact absurd rfl hne

/-- Lift a relative homotopy `H_C : Δ[m] ⟶ (ihom Δ[1]).obj C'` backwards from endpoint `1`
along a Kan fibration `q : B' ⟶ C'`. -/
private lemma lift_homotopy_from_one
    {B' C' : SSet.{u}} {q : B' ⟶ C'} (hq : SSet.anodyneExtensions.rlp q)
    {m : ℕ} (uB : (SSet.boundary.{u} m : SSet.{u}) ⟶ B')
    (vB : (Δ[m] : SSet.{u}) ⟶ B')
    (H_C : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C')
    (huv : (SSet.boundary.{u} m).ι ≫ vB = uB)
    (hH1 : H_C ≫ internalHomEdgeEval₁ C' = vB ≫ q)
    (hHbd : (SSet.boundary.{u} m).ι ≫ H_C =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (uB ≫ q)) :
    ∃ H_B : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B',
      H_B ≫ (ihom (Δ[1] : SSet.{u})).map q = H_C ∧
      H_B ≫ internalHomEdgeEval₁ B' = vB ∧
      (SSet.boundary.{u} m).ι ≫ H_B =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) uB := by
  let T := SSet.horn.{u} 1 (1 : Fin 2)
  let S := SSet.boundary.{u} m
  have han : SSet.anodyneExtensions (T.unionProd S).ι :=
    SSet.anodyneExtensions_unionProd_ι' T S (SSet.anodyneExtensions.horn_ι (1 : Fin 2))
  have : HasLiftingProperty (T.unionProd S).ι q := hq _ han
  let f₁ : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ B' :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (S : SSet.{u}) ≫ uB
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ B' :=
    CartesianMonoidalCategory.snd (T : SSet.{u}) (Δ[m] : SSet.{u}) ≫ vB
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change uB.app U p.2 = (S.ι ≫ vB).app U p.2
    rw [huv]
  let top : (T.unionProd S : SSet.{u}) ⟶ B' :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  have hsq : CommSq top (T.unionProd S).ι q (MonoidalClosed.uncurry H_C) := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hbd := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg MonoidalClosed.uncurry hHbd) U) p
      simpa [f₁, MonoidalClosed.uncurry_natural_left, constantInternalHomFamily] using hbd.symm
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change (vB ≫ q).app U p.2 = (MonoidalClosed.uncurry H_C).app U (T.ι.app U p.1, p.2)
      rw [horn11_app_eq p.1, uncurry_comp_eval₁, hH1]
  let liftMap : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ B' := hsq.lift
  refine ⟨MonoidalClosed.curry liftMap, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact hsq.fac_right
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₁, MonoidalClosed.uncurry_curry]
    let t₁ : (T : SSet.{u}).obj U :=
      ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, by
        rw [SSet.mem_horn_iff]
        intro h
        have h0 : (0 : Fin 2) ∈ Set.range
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)).toOrderHom ∪
              {(1 : Fin 2)} := h.symm ▸ Set.mem_univ (0 : Fin 2)
        rcases h0 with ⟨a, ha⟩ | h01
        · change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
        · exact absurd h01 (by decide)⟩
    have hl_nat : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ liftMap = f₂ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
    exact natTrans_app_eq hl_nat U ((t₁, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hl_nat : ((Δ[1] : SSet.{u}) ◁ S.ι) ≫ liftMap = f₁ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
    simpa [f₁, constantInternalHomFamily] using hl_nat

/-- Lift a relative homotopy `H_C : Δ[m] ⟶ (ihom Δ[1]).obj C'` forward from endpoint `0`
along a Kan fibration `p : E ⟶ C`. -/
private lemma lift_homotopy_from_zero
    {E C : SSet.{u}} {p : E ⟶ C} (hp : SSet.anodyneExtensions.rlp p)
    {m : ℕ} (uE : (SSet.boundary.{u} m : SSet.{u}) ⟶ E)
    (vE : (Δ[m] : SSet.{u}) ⟶ E)
    (H_C : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (huv : (SSet.boundary.{u} m).ι ≫ vE = uE)
    (hH0 : H_C ≫ internalHomEdgeEval₀ C = vE ≫ p)
    (hHbd : (SSet.boundary.{u} m).ι ≫ H_C =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (uE ≫ p)) :
    ∃ H_E : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E,
      H_E ≫ (ihom (Δ[1] : SSet.{u})).map p = H_C ∧
      H_E ≫ internalHomEdgeEval₀ E = vE ∧
      (SSet.boundary.{u} m).ι ≫ H_E =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) uE := by
  let T := SSet.horn.{u} 1 (0 : Fin 2)
  let S := SSet.boundary.{u} m
  have han : SSet.anodyneExtensions (T.unionProd S).ι :=
    SSet.anodyneExtensions_unionProd_ι' T S (SSet.anodyneExtensions.horn_ι (0 : Fin 2))
  have : HasLiftingProperty (T.unionProd S).ι p := hp _ han
  let f₁ : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (S : SSet.{u}) ≫ uE
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.snd (T : SSet.{u}) (Δ[m] : SSet.{u}) ≫ vE
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change uE.app U x.2 = (S.ι ≫ vE).app U x.2
    rw [huv]
  let top : (T.unionProd S : SSet.{u}) ⟶ E :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  have hsq : CommSq top (T.unionProd S).ι p (MonoidalClosed.uncurry H_C) := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have hbd := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg MonoidalClosed.uncurry hHbd) U) x
      simpa [f₁, MonoidalClosed.uncurry_natural_left, constantInternalHomFamily] using hbd.symm
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      change (vE ≫ p).app U x.2 = (MonoidalClosed.uncurry H_C).app U (T.ι.app U x.1, x.2)
      rw [horn10_app_eq x.1, uncurry_comp_eval₀, hH0]
  let liftMap : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E := hsq.lift
  refine ⟨MonoidalClosed.curry liftMap, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact hsq.fac_right
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₀, MonoidalClosed.uncurry_curry]
    let t₀ : (T : SSet.{u}).obj U :=
      ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, by
        rw [SSet.mem_horn_iff]
        intro h
        have h1 : (1 : Fin 2) ∈ Set.range
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)).toOrderHom ∪
              {(0 : Fin 2)} := h.symm ▸ Set.mem_univ (1 : Fin 2)
        rcases h1 with ⟨a, ha⟩ | h10
        · change (0 : Fin 2) = 1 at ha; exact absurd ha (by decide)
        · exact absurd h10 (by decide)⟩
    have hl_nat : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ liftMap = f₂ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
    exact natTrans_app_eq hl_nat U ((t₀, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hl_nat : ((Δ[1] : SSet.{u}) ◁ S.ι) ≫ liftMap = f₁ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
    simpa [f₁, constantInternalHomFamily] using hl_nat

/-- Right properness for bicategorical equivalences pulled back along a Kan fibration:
given `P = A ×_{C'} B'` and `P' = A' ×_{C'} B'` with `q : B' ⟶ C'` a Kan fibration and
`fA : A ⟶ A'` a bicategorical equivalence, the induced pullback morphism `P ⟶ P'` is a
bicategorical equivalence. -/
theorem isBicategoricalEquivalence_pullback_left_of_kanFibration
    {P P' A A' B' C' : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
    {fst : P ⟶ A} {snd : P ⟶ B'} {g : A ⟶ C'} {q : B' ⟶ C'}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'}
    (hpb : IsPullback fst snd g q) (hpb' : IsPullback fst' snd' g' q)
    (hq : SSet.anodyneExtensions.rlp q)
    (fA : A ⟶ A') (hfAg : fA ≫ g' = g)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)) :
    haveI : SSet.KanComplex P := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb hq)
    haveI : SSet.KanComplex P' := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb' hq)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : SSet.KanComplex P := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb hq)
  have : SSet.KanComplex P' := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb' hq)
  let fP : P ⟶ P' := hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])
  have hfP_fst : fP ≫ fst' = fst ≫ fA := hpb'.lift_fst _ _ _
  have hfP_snd : fP ≫ snd' = snd := hpb'.lift_snd _ _ _
  let FP : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩ := ObjectProperty.homMk fP
  apply isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan FP
  intro m u v hcompat
  have hcompat' : u ≫ fP = (SSet.boundary.{u} m).ι ≫ v := hcompat
  have hcompatA : (u ≫ fst) ≫ fA = (SSet.boundary.{u} m).ι ≫ (v ≫ fst') := by
    rw [Category.assoc, ← hfP_fst, ← Category.assoc, hcompat', Category.assoc]
  have hcompatB : (SSet.boundary.{u} m).ι ≫ (v ≫ snd') = u ≫ snd := by
    rw [← Category.assoc, ← hcompat', Category.assoc, hfP_snd]
  obtain ⟨lA, HA, hlA, hHA0, hHA1, hHAbd⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)
      hfA m (u ≫ fst) (v ≫ fst') hcompatA
  change HA ≫ internalHomEdgeEval₀ A' = lA ≫ fA at hHA0
  change (SSet.boundary.{u} m).ι ≫ HA =
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ fst) ≫ fA) at hHAbd
  let HC : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C' :=
    HA ≫ (ihom (Δ[1] : SSet.{u})).map g'
  have hHC1 : HC ≫ internalHomEdgeEval₁ C' = (v ≫ snd') ≫ q := by
    dsimp only [HC]
    rw [Category.assoc, ihom_map_comp_eval₁', ← Category.assoc, hHA1, Category.assoc, hpb'.w,
      Category.assoc]
  have hHCbd : (SSet.boundary.{u} m).ι ≫ HC =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd) ≫ q) := by
    dsimp only [HC]
    rw [← Category.assoc, hHAbd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    simp only [Category.assoc, hfAg, hpb.w]
  obtain ⟨HB, hHBq, hHB1, hHBbd⟩ :=
    lift_homotopy_from_one hq (u ≫ snd) (v ≫ snd') HC hcompatB hHC1 hHCbd
  let lB : (Δ[m] : SSet.{u}) ⟶ B' := HB ≫ internalHomEdgeEval₀ B'
  have hlB_q : lA ≫ g = lB ≫ q := by
    dsimp only [lB]
    rw [Category.assoc, ← ihom_map_comp_eval₀', ← Category.assoc, hHBq]
    dsimp only [HC]
    rw [Category.assoc, ihom_map_comp_eval₀', ← Category.assoc, hHA0, Category.assoc, hfAg]
  let lP : (Δ[m] : SSet.{u}) ⟶ P := hpb.lift lA lB hlB_q
  let HP : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj P' :=
    MonoidalClosed.curry (hpb'.lift (MonoidalClosed.uncurry HA) (MonoidalClosed.uncurry HB) (by
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hHBq]))
  refine ⟨lP, HP, ?_, ?_, ?_, ?_⟩
  · apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, hlA]
    · rw [Category.assoc, hpb.lift_snd]
      dsimp only [lB]
      rw [← Category.assoc, hHBbd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₀, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
  · apply hpb'.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₀', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst' = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_fst]
      rw [h1, hHA0]
      change lA ≫ fA = lP ≫ fP ≫ fst'
      rw [hfP_fst, ← Category.assoc, hpb.lift_fst]
    · rw [Category.assoc, ← ihom_map_comp_eval₀', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd' = HB := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_snd]
      rw [h2]
      change HB ≫ internalHomEdgeEval₀ B' = lP ≫ fP ≫ snd'
      rw [hfP_snd, hpb.lift_snd]
  · apply hpb'.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₁', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst' = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_fst]
      rw [h1, hHA1]
    · rw [Category.assoc, ← ihom_map_comp_eval₁', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd' = HB := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_snd]
      rw [h2, hHB1]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply hpb'.hom_ext
    · rw [Category.assoc, hpb'.lift_fst, ← MonoidalClosed.uncurry_natural_left, hHAbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fst) ≫ fA =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ fst'
      simp only [Category.assoc, hfP_fst]
    · rw [Category.assoc, hpb'.lift_snd, ← MonoidalClosed.uncurry_natural_left, hHBbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ u ≫ snd =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ snd'
      simp only [Category.assoc, hfP_snd]

/-- Given two relative homotopies `H₁, H₀ : Δ[m] ⟶ (ihom Δ[1]).obj E₂` starting at the same
`0`-endpoint, constant on `∂Δ[m]`, and having the same projection along a Kan fibration
`p₂ : E₂ ⟶ C`, construct a strictly fiberwise relative homotopy from `H₁|_1` to `H₀|_1`
via a `Λ[2, 0] ↪ Δ[2]` pushout-product fill. -/
private lemma lift_homotopy_horn20
    {E₂ C : SSet.{u}} {p₂ : E₂ ⟶ C} (hp₂ : SSet.anodyneExtensions.rlp p₂)
    {m : ℕ} (u : (SSet.boundary.{u} m : SSet.{u}) ⟶ E₂)
    (H₁ H₀ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂)
    (h0 : H₁ ≫ internalHomEdgeEval₀ E₂ = H₀ ≫ internalHomEdgeEval₀ E₂)
    (hbd1 : (SSet.boundary.{u} m).ι ≫ H₁ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u)
    (hbd0 : (SSet.boundary.{u} m).ι ≫ H₀ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u)
    (hproj : H₁ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
      H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂) :
    ∃ H : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂,
      H ≫ internalHomEdgeEval₀ E₂ = H₁ ≫ internalHomEdgeEval₁ E₂ ∧
      H ≫ internalHomEdgeEval₁ E₂ = H₀ ≫ internalHomEdgeEval₁ E₂ ∧
      (SSet.boundary.{u} m).ι ≫ H =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u ∧
      H ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u}))
          (H₀ ≫ internalHomEdgeEval₁ E₂ ≫ p₂) := by
  classical
  let T := SSet.horn.{u} 2 (0 : Fin 3)
  let S := SSet.boundary.{u} m
  have han : SSet.anodyneExtensions (T.unionProd S).ι :=
    SSet.anodyneExtensions_unionProd_ι' T S (SSet.anodyneExtensions.horn_ι (0 : Fin 3))
  have : HasLiftingProperty (T.unionProd S).ι p₂ := hp₂ _ han
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.σ (1 : Fin 2)
  have hconst0 : ∀ {U : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj U),
      (1 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom →
      (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom →
      σ₁.app U t =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
    intro U t h1 h2
    apply SSet.stdSimplex.ext; intro a
    have ha : (SSet.stdSimplex.objEquiv t).toOrderHom a = 0 := by
      generalize hval : (SSet.stdSimplex.objEquiv t).toOrderHom a = j
      fin_cases j
      · rfl
      · exact absurd ⟨a, hval⟩ h1
      · exact absurd ⟨a, hval⟩ h2
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv t).toOrderHom a) = (0 : Fin 2)
    rw [ha]; rfl
  let f₁ : (Δ[2] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ E₂ :=
    CartesianMonoidalCategory.snd (Δ[2] : SSet.{u}) (S : SSet.{u}) ≫ u
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E₂ :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
          (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
        else
          (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2)
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p
        dsimp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
        have hsub : Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom ⊆
            Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom := by
          rintro y ⟨a, rfl⟩
          exact ⟨α.unop.toOrderHom a, rfl⟩
        have hσ : σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1) =
            (Δ[1] : SSet.{u}).map α (σ₁.app U p.1.1) :=
          ConcreteCategory.congr_hom (σ₁.naturality α) p.1.1
        have hn1 := natTrans_nat_eq (MonoidalClosed.uncurry H₁) α
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        have hn0 := natTrans_nat_eq (MonoidalClosed.uncurry H₀) α
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        change (if (2 : Fin 3) ∉ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom then
            (MonoidalClosed.uncurry H₁).app V
              (σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1), (Δ[m] : SSet.{u}).map α p.2)
          else
            (MonoidalClosed.uncurry H₀).app V
              (σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1), (Δ[m] : SSet.{u}).map α p.2)) =
          E₂.map α (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
            (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
          else
            (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2))
        by_cases h2V : (2 : Fin 3) ∉
            Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom
        · by_cases h2U : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
          · simp only [h2V, h2U, not_false_eq_true, ite_true]; rw [hσ]; exact hn1
          · simp only [h2V, h2U, not_false_eq_true, ite_true, ite_false]
            have h1U : (1 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom := by
              intro h1U
              have h2U_in : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom :=
                not_not.mp h2U
              have ht := p.1.2
              rw [SSet.mem_horn_iff] at ht
              apply ht
              ext j; fin_cases j
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr rfl⟩
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl h1U⟩
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl h2U_in⟩
            have h1V : (1 : Fin 3) ∉
                Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom :=
              fun h ↦ h1U (hsub h)
            rw [hconst0 _ h1V h2V, uncurry_comp_eval₀, h0, ← uncurry_comp_eval₀,
              ← hconst0 _ h1V h2V, hσ]
            exact hn0
        · have h2U : ¬ ((2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom) :=
            fun h ↦ h2V (fun h' ↦ h (hsub h'))
          simp only [h2V, h2U, ite_false]; rw [hσ]; exact hn0 }
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change u.app U p.2 =
      if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, S.ι.app U p.2)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, S.ι.app U p.2)
    have hb1 := natTrans_app_eq (congrArg MonoidalClosed.uncurry hbd1) U
      ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
    have hb0 := natTrans_app_eq (congrArg MonoidalClosed.uncurry hbd0) U
      ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
    simp only [MonoidalClosed.uncurry_natural_left, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry] at hb1 hb0
    by_cases h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
    · simp only [h2, not_false_eq_true, ite_true]; exact hb1.symm
    · simp only [h2, ite_false]; exact hb0.symm
  let top : (T.unionProd S : SSet.{u}) ⟶ E₂ :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  let base : (Δ[2] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ C :=
    (σ₁ ▷ (Δ[m] : SSet.{u})) ≫ MonoidalClosed.uncurry H₀ ≫ p₂
  have hsq : CommSq top (T.unionProd S).ι p₂ base := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hb0 := natTrans_app_eq (congrArg MonoidalClosed.uncurry hbd0) U
        ((σ₁.app U p.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
      simp only [MonoidalClosed.uncurry_natural_left, constantInternalHomFamily,
        MonoidalClosed.uncurry_curry] at hb0
      exact congrArg (p₂.app U) hb0.symm
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      dsimp only [f₂, base, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
      change p₂.app U
          (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
            (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
          else
            (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2)) =
        p₂.app U ((MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2))
      by_cases h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
      · simp only [h2, not_false_eq_true, ite_true]
        have hp := natTrans_app_eq (congrArg MonoidalClosed.uncurry hproj) U
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        simpa [MonoidalClosed.uncurry_natural_right] using hp
      · simp only [h2, ite_false]
  let Φ : (Δ[2] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E₂ := hsq.lift
  let δ₀ : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) := SSet.stdSimplex.δ (0 : Fin 3)
  let H : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂ :=
    MonoidalClosed.curry ((δ₀ ▷ (Δ[m] : SSet.{u})) ≫ Φ)
  have hΦ_f₂ : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ Φ = f₂ := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
  have hΦ_f₁ : ((Δ[2] : SSet.{u}) ◁ S.ι) ≫ Φ = f₁ := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₀, MonoidalClosed.uncurry_curry]
    let v₁ : (Δ[2] : SSet.{u}).obj U :=
      δ₀.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)
    have hv₁_not2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom := by
      rintro ⟨a, ha⟩
      change (1 : Fin 3) = 2 at ha
      exact absurd ha (by decide)
    let t₁ : (T : SSet.{u}).obj U := ⟨v₁, by
      rw [SSet.mem_horn_iff]; intro h
      have h2 : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom ∪ {(0 : Fin 3)} :=
        h.symm ▸ Set.mem_univ (2 : Fin 3)
      rcases h2 with h2 | h20
      · exact hv₁_not2 h2
      · exact absurd h20 (by decide)⟩
    have hl := natTrans_app_eq hΦ_f₂ U ((t₁, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
    change Φ.app U (v₁, x) = (H₁ ≫ internalHomEdgeEval₁ E₂).app U x
    refine hl.trans ?_
    change (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U v₁, x)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U v₁, x)) =
      (H₁ ≫ internalHomEdgeEval₁ E₂).app U x
    simp only [hv₁_not2, not_false_eq_true, ite_true]
    have hσv₁ : σ₁.app U v₁ =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [hσv₁, uncurry_comp_eval₁]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₁, MonoidalClosed.uncurry_curry]
    let v₂ : (Δ[2] : SSet.{u}).obj U :=
      δ₀.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)
    have hv₂_in2 : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom :=
      ⟨0, rfl⟩
    let t₂ : (T : SSet.{u}).obj U := ⟨v₂, by
      rw [SSet.mem_horn_iff]; intro h
      have h1 : (1 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom ∪ {(0 : Fin 3)} :=
        h.symm ▸ Set.mem_univ (1 : Fin 3)
      rcases h1 with ⟨a, ha⟩ | h10
      · change (2 : Fin 3) = 1 at ha; exact absurd ha (by decide)
      · exact absurd h10 (by decide)⟩
    have hl := natTrans_app_eq hΦ_f₂ U ((t₂, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
    change Φ.app U (v₂, x) = (H₀ ≫ internalHomEdgeEval₁ E₂).app U x
    refine hl.trans ?_
    change (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U v₂, x)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U v₂, x)) =
      (H₀ ≫ internalHomEdgeEval₁ E₂).app U x
    simp only [hv₂_in2, not_true_eq_false, ite_false]
    have hσv₂ : σ₁.app U v₂ =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [hσv₂, uncurry_comp_eval₁]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hΦ_f₁]
    rfl
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      Category.assoc, hsq.fac_right, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hδσ : σ₁.app U (δ₀.app U p.1) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
          ((SSet.stdSimplex.objEquiv p.1).toOrderHom a)) = (1 : Fin 2)
      generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom a = j
      fin_cases j <;> rfl
    change p₂.app U ((MonoidalClosed.uncurry H₀).app U (σ₁.app U (δ₀.app U p.1), p.2)) =
      p₂.app U ((H₀ ≫ internalHomEdgeEval₁ E₂).app U p.2)
    rw [hδσ, uncurry_comp_eval₁]

/-- Pulling back a bicategorical equivalence `h : E₁ ⟶ E₂` over `C` between Kan fibrations
along any morphism `g : A ⟶ C` yields a bicategorical equivalence `A ×_C E₁ ⟶ A ×_C E₂`. -/
theorem isBicategoricalEquivalence_pullback_right_of_kanFibration
    {P₁ P₂ A E₁ E₂ C : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex E₁] [SSet.KanComplex E₂] [SSet.KanComplex C]
    {fst₁ : P₁ ⟶ A} {snd₁ : P₁ ⟶ E₁} {g : A ⟶ C} {p₁ : E₁ ⟶ C}
    {fst₂ : P₂ ⟶ A} {snd₂ : P₂ ⟶ E₂} {p₂ : E₂ ⟶ C}
    (hpb₁ : IsPullback fst₁ snd₁ g p₁) (hpb₂ : IsPullback fst₂ snd₂ g p₂)
    (hp₁ : SSet.anodyneExtensions.rlp p₁) (hp₂ : SSet.anodyneExtensions.rlp p₂)
    (h : E₁ ⟶ E₂) (hhp : h ≫ p₂ = p₁)
    (hh : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    haveI : SSet.KanComplex P₁ := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb₁ hp₁)
    haveI : SSet.KanComplex P₂ := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb₂ hp₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])) :
        (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩) := by
  have : SSet.KanComplex P₁ := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb₁ hp₁)
  have : SSet.KanComplex P₂ := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb₂ hp₂)
  let fP : P₁ ⟶ P₂ := hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])
  have hfP_fst : fP ≫ fst₂ = fst₁ := hpb₂.lift_fst _ _ _
  have hfP_snd : fP ≫ snd₂ = snd₁ ≫ h := hpb₂.lift_snd _ _ _
  let FP : (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩ := ObjectProperty.homMk fP
  apply isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan FP
  intro m u v hcompat
  have hcompat' : u ≫ fP = (SSet.boundary.{u} m).ι ≫ v := hcompat
  have hcompatE : (u ≫ snd₁) ≫ h = (SSet.boundary.{u} m).ι ≫ (v ≫ snd₂) := by
    rw [Category.assoc, ← hfP_snd, ← Category.assoc, hcompat', Category.assoc]
  have hcompatA : (SSet.boundary.{u} m).ι ≫ (v ≫ fst₂) = u ≫ fst₁ := by
    rw [← Category.assoc, ← hcompat', Category.assoc, hfP_fst]
  obtain ⟨l₀, H₀, hl₀, hH₀0, hH₀1, hH₀bd⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)
      hh m (u ≫ snd₁) (v ≫ snd₂) hcompatE
  change H₀ ≫ internalHomEdgeEval₀ E₂ = l₀ ≫ h at hH₀0
  change (SSet.boundary.{u} m).ι ≫ H₀ =
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ h) at hH₀bd
  let K₀ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂
  have hK₀0 : K₀ ≫ internalHomEdgeEval₀ C = l₀ ≫ p₁ := by
    dsimp only [K₀]
    rw [Category.assoc, ihom_map_comp_eval₀', ← Category.assoc, hH₀0, Category.assoc, hhp]
  have hK₀bd : (SSet.boundary.{u} m).ι ≫ K₀ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ p₁) := by
    dsimp only [K₀]
    rw [← Category.assoc, hH₀bd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc,
      hhp]
  obtain ⟨L, hLp₁, hL0, hLbd⟩ :=
    lift_homotopy_from_zero hp₁ (u ≫ snd₁) l₀ K₀ hl₀ hK₀0 hK₀bd
  let lE : (Δ[m] : SSet.{u}) ⟶ E₁ := L ≫ internalHomEdgeEval₁ E₁
  have hlE_p₁ : (v ≫ fst₂) ≫ g = lE ≫ p₁ := by
    calc (v ≫ fst₂) ≫ g = (v ≫ snd₂) ≫ p₂ := by simp only [Category.assoc, hpb₂.w]
      _ = (H₀ ≫ internalHomEdgeEval₁ E₂) ≫ p₂ := by rw [hH₀1]
      _ = K₀ ≫ internalHomEdgeEval₁ C := by
        simp only [K₀, Category.assoc, ihom_map_comp_eval₁']
      _ = (L ≫ (ihom (Δ[1] : SSet.{u})).map p₁) ≫ internalHomEdgeEval₁ C := by rw [hLp₁]
      _ = lE ≫ p₁ := by dsimp only [lE]; rw [Category.assoc, ihom_map_comp_eval₁', Category.assoc]
  let H₁ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂ :=
    L ≫ (ihom (Δ[1] : SSet.{u})).map h
  have hH₁0 : H₁ ≫ internalHomEdgeEval₀ E₂ = H₀ ≫ internalHomEdgeEval₀ E₂ := by
    dsimp only [H₁]
    rw [Category.assoc, ihom_map_comp_eval₀', ← Category.assoc, hL0, hH₀0]
  have hH₁bd : (SSet.boundary.{u} m).ι ≫ H₁ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ h) := by
    dsimp only [H₁]
    rw [← Category.assoc, hLbd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc]
  have hH₁proj : H₁ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
      H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ := by
    dsimp only [H₁]
    rw [Category.assoc, ← Functor.map_comp, hhp, hLp₁]
  obtain ⟨HE, hHE0, hHE1, hHEbd, hHEproj⟩ :=
    lift_homotopy_horn20 hp₂ ((u ≫ snd₁) ≫ h) H₁ H₀ hH₁0 hH₁bd hH₀bd hH₁proj
  let lP : (Δ[m] : SSet.{u}) ⟶ P₁ := hpb₁.lift (v ≫ fst₂) lE hlE_p₁
  let HA : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A :=
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (v ≫ fst₂)
  have hHP_w : MonoidalClosed.uncurry HA ≫ g = MonoidalClosed.uncurry HE ≫ p₂ := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hHEproj]
    dsimp only [HA]
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rw [Category.assoc, Category.assoc, hpb₂.w, ← Category.assoc v snd₂ p₂, ← hH₀1, Category.assoc]
  let HP : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj P₂ :=
    MonoidalClosed.curry (hpb₂.lift (MonoidalClosed.uncurry HA) (MonoidalClosed.uncurry HE) hHP_w)
  refine ⟨lP, HP, ?_, ?_, ?_, ?_⟩
  · apply hpb₁.hom_ext
    · rw [Category.assoc, hpb₁.lift_fst, hcompatA]
    · rw [Category.assoc, hpb₁.lift_snd]
      dsimp only [lE]
      rw [← Category.assoc, hLbd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₁, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
  · apply hpb₂.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₀', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst₂ = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_fst]
      rw [h1]
      change HA ≫ internalHomEdgeEval₀ A = lP ≫ fP ≫ fst₂
      rw [hfP_fst, hpb₁.lift_fst]
      dsimp only [HA]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₀, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, ← ihom_map_comp_eval₀', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd₂ = HE := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_snd]
      rw [h2, hHE0]
      change H₁ ≫ internalHomEdgeEval₁ E₂ = lP ≫ fP ≫ snd₂
      rw [hfP_snd, ← Category.assoc, hpb₁.lift_snd]
      dsimp only [H₁, lE]; rw [Category.assoc, ihom_map_comp_eval₁', Category.assoc]
  · apply hpb₂.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₁', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst₂ = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_fst]
      rw [h1]
      dsimp only [HA]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₁, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, ← ihom_map_comp_eval₁', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd₂ = HE := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_snd]
      rw [h2, hHE1, hH₀1]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply hpb₂.hom_ext
    · rw [Category.assoc, hpb₂.lift_fst]
      change ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) ≫ MonoidalClosed.uncurry HA =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ fst₂
      dsimp only [HA]
      rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry, Category.assoc, hfP_fst,
        ← hcompatA]
      rfl
    · rw [Category.assoc, hpb₂.lift_snd, ← MonoidalClosed.uncurry_natural_left, hHEbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ snd₁) ≫ h =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ snd₂
      simp only [Category.assoc, hfP_snd]

/-- General cogluing lemma for pullbacks of Kan fibrations: a morphism of pullback squares of
Kan complexes whose vertical legs `p : B ⟶ C` and `q : B' ⟶ C'` are Kan fibrations and whose
three corner maps `fA, fB, fC` are bicategorical equivalences induces a bicategorical equivalence
`P ⟶ P'` on pullbacks. -/
theorem isBicategoricalEquivalence_pullback_of_kanFibrations
    {P P' A B C A' B' C' : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
    {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'} {q : B' ⟶ C'}
    (hpb : IsPullback fst snd g p) (hpb' : IsPullback fst' snd' g' q)
    (hp : SSet.anodyneExtensions.rlp p) (hq : SSet.anodyneExtensions.rlp q)
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hfg : g ≫ fC = fA ≫ g') (hfp : p ≫ fC = fB ≫ q)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩))
    (hfB : IsBicategoricalEquivalence
      (ObjectProperty.homMk fB : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩))
    (hfC : IsBicategoricalEquivalence
      (ObjectProperty.homMk fC : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C', inferInstance⟩)) :
    haveI : SSet.KanComplex P := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb hp)
    haveI : SSet.KanComplex P' := kanComplex_of_anodyneExtensions_rlp
      (anodyneExtensions_rlp_of_isPullback hpb' hq)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb.w, Category.assoc, hfp,
            ← Category.assoc])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : SSet.KanComplex P := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb hp)
  have : SSet.KanComplex P' := kanComplex_of_anodyneExtensions_rlp
    (anodyneExtensions_rlp_of_isPullback hpb' hq)
  let E : SSet.{u} := pullback fC q
  let hpbE : IsPullback (pullback.fst fC q) (pullback.snd fC q) fC q :=
    IsPullback.of_hasPullback fC q
  have hpE : SSet.anodyneExtensions.rlp (pullback.fst fC q) :=
    anodyneExtensions_rlp_of_isPullback hpbE hq
  have : SSet.KanComplex E := kanComplex_of_anodyneExtensions_rlp hpE
  have hpbB' : IsPullback q (𝟙 B') (𝟙 C') q := IsPullback.of_id_snd
  have hE_to_B' : IsBicategoricalEquivalence
      (ObjectProperty.homMk (pullback.snd fC q) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_kanFibration
      hpbE hpbB' hq fC (Category.comp_id fC) hfC
    have heq : hpbB'.lift (pullback.fst fC q ≫ fC) (pullback.snd fC q)
        (by rw [Category.comp_id, hpbE.w]) = pullback.snd fC q := by
      apply hpbB'.hom_ext
      · rw [hpbB'.lift_fst, hpbE.w]
      · rw [hpbB'.lift_snd, Category.comp_id]
    simpa [heq] using h1
  let h : B ⟶ E := hpbE.lift p fB hfp
  have hhp : h ≫ pullback.fst fC q = p := hpbE.lift_fst p fB hfp
  have hh_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    apply IsBicategoricalEquivalence.of_comp_right hE_to_B'
    have hcomp :
        (ObjectProperty.homMk h : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ≫
          (ObjectProperty.homMk (pullback.snd fC q) :
            (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) =
        ObjectProperty.homMk fB := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hpbE.lift_snd p fB hfp
    rw [hcomp]
    exact hfB
  let P₁ : SSet.{u} := pullback g (pullback.fst fC q)
  let hpb₁ : IsPullback (pullback.fst g (pullback.fst fC q))
      (pullback.snd g (pullback.fst fC q)) g (pullback.fst fC q) :=
    IsPullback.of_hasPullback g (pullback.fst fC q)
  have hp₁ : SSet.anodyneExtensions.rlp (pullback.fst g (pullback.fst fC q)) :=
    anodyneExtensions_rlp_of_isPullback hpb₁ hpE
  have : SSet.KanComplex P₁ := kanComplex_of_anodyneExtensions_rlp hp₁
  let hpb₁_outer : IsPullback (pullback.fst g (pullback.fst fC q))
      (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q) (g ≫ fC) q :=
    hpb₁.paste_vert hpbE
  have hf₁ := isBicategoricalEquivalence_pullback_right_of_kanFibration
    hpb hpb₁ hp hpE h hhp hh_eq
  have hf₂ := isBicategoricalEquivalence_pullback_left_of_kanFibration
    hpb₁_outer hpb' hq fA hfg.symm hfA
  have hcomp :
      (ObjectProperty.homMk (hpb₁.lift fst (snd ≫ h) (by rw [Category.assoc, hhp, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₁, inferInstance⟩) ≫
      (ObjectProperty.homMk (hpb'.lift (pullback.fst g (pullback.fst fC q) ≫ fA)
        (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q)
        (by rw [Category.assoc, ← hfg, hpb₁_outer.w])) :
        (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) =
      ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb.w, Category.assoc, hfp,
            ← Category.assoc])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    let g₁ : P ⟶ P₁ := hpb₁.lift fst (snd ≫ h) (by rw [Category.assoc, hhp, hpb.w])
    let g₂ : P₁ ⟶ P' := hpb'.lift (pullback.fst g (pullback.fst fC q) ≫ fA)
      (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q)
      (by rw [Category.assoc, ← hfg, hpb₁_outer.w])
    change g₁ ≫ g₂ = hpb'.lift (fst ≫ fA) (snd ≫ fB) _
    have hg₁_fst : g₁ ≫ pullback.fst g (pullback.fst fC q) = fst := hpb₁.lift_fst _ _ _
    have hg₁_snd : g₁ ≫ pullback.snd g (pullback.fst fC q) = snd ≫ h := hpb₁.lift_snd _ _ _
    have hg₂_fst : g₂ ≫ fst' = pullback.fst g (pullback.fst fC q) ≫ fA := hpb'.lift_fst _ _ _
    have hg₂_snd : g₂ ≫ snd' = pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q :=
      hpb'.lift_snd _ _ _
    apply hpb'.hom_ext
    · rw [Category.assoc, hg₂_fst, ← Category.assoc, hg₁_fst, hpb'.lift_fst]
    · rw [Category.assoc, hg₂_snd, ← Category.assoc, hg₁_snd, Category.assoc,
        hpbE.lift_snd, hpb'.lift_snd]
  rw [← hcomp]
  exact IsBicategoricalEquivalence.comp hf₁ hf₂

end KanPullbackCogluing

/-! ## Section 3: `Q_!` preserves subcomplex inclusions of standard simplices -/

section QLeftMonomorphisms

private lemma finalAdjoinOrderHom_strictMono {m n : ℕ}
    {f : SimplexCategory.mk m ⟶ SimplexCategory.mk n}
    (hf : StrictMono f.toOrderHom) :
    StrictMono (finalAdjoinOrderHom f) := by
  intro a b hab
  by_cases hb : b = Fin.last (m + 1)
  · subst hb
    have ha : a ≠ Fin.last (m + 1) := ne_of_lt hab
    rw [← Fin.castSucc_castPred a ha, RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc,
      RightMappingCubeSimplexData.finalAdjoinOrderHom_last]
    exact Fin.castSucc_lt_last _
  · have ha : a ≠ Fin.last (m + 1) := ne_of_lt (lt_of_lt_of_le hab (Fin.le_last _))
    rw [← Fin.castSucc_castPred a ha, ← Fin.castSucc_castPred b hb,
      RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc,
      RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc]
    have hab' : a.castPred ha < b.castPred hb := by
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
      exact hab
    exact Fin.castSucc_lt_castSucc_iff.mpr (hf hab')

private lemma push_injective_of_strictMono {m n k : ℕ}
    {f : SimplexCategory.mk m ⟶ SimplexCategory.mk n}
    (hf : StrictMono f.toOrderHom) :
    Function.Injective (RightMappingCubeSimplexData.push (k := k) f) := by
  intro s₁ s₂ h
  have hfa : Function.Injective (finalAdjoinOrderHom f) :=
    (finalAdjoinOrderHom_strictMono hf).injective
  apply RightMappingCubeSimplexData.ext
  · exact hf.injective (congrArg RightMappingCubeSimplexData.init h)
  · ext a x
    have hch : (s₁.chain a).image (finalAdjoinOrderHom f) =
        (s₂.chain a).image (finalAdjoinOrderHom f) :=
      congrFun (congrArg (fun t ↦ t.chain.toFun) h) a
    constructor
    · intro hx
      have : finalAdjoinOrderHom f x ∈ (s₂.chain a).image (finalAdjoinOrderHom f) :=
        hch ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hxy⟩
      exact hfa hxy ▸ hy
    · intro hx
      have : finalAdjoinOrderHom f x ∈ (s₁.chain a).image (finalAdjoinOrderHom f) :=
        hch.symm ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hxy⟩
      exact hfa hxy ▸ hy

/-- The support vertex set of a simplex `s` of `Q^n`: all `j : Fin (n + 1)` whose `castSucc`
appears in the top set `s.chain (Fin.last k)`. -/
private def supportVertices {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j : Fin (n + 1) ↦ j.castSucc ∈ s.chain (Fin.last k)

private lemma init_mem_supportVertices {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    s.init ∈ supportVertices s := by
  simp only [supportVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  apply s.chain.monotone (Fin.zero_le (Fin.last k))
  rw [s.chain_zero]
  simp

private lemma supportVertices_card_pos {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    0 < (supportVertices s).card :=
  Finset.card_pos.mpr ⟨s.init, init_mem_supportVertices s⟩

private lemma mem_supportVertices_of_mem_chain {n k : ℕ} (s : RightMappingCubeSimplexData n k)
    (a : Fin (k + 1)) {j : Fin (n + 1)} (hj : j.castSucc ∈ s.chain a) :
    j ∈ supportVertices s := by
  simp only [supportVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact s.chain.monotone (Fin.le_last a) hj

/-- Strictly increasing enumeration of `supportVertices s`. -/
private def supportOrderIso {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    Fin ((supportVertices s).card - 1 + 1) ≃o supportVertices s :=
  (supportVertices s).orderIsoOfFin (Nat.sub_add_cancel (supportVertices_card_pos s)).symm

/-- Canonical strictly increasing simplicial inclusion `⦋|supportVertices s| - 1⦌ ⟶ ⦋n⦌`. -/
private def supportIncl {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    SimplexCategory.mk ((supportVertices s).card - 1) ⟶ SimplexCategory.mk n :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ (supportOrderIso s i).1
      monotone' := fun _ _ hab ↦ (supportOrderIso s).monotone hab }

private lemma supportIncl_strictMono {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    StrictMono (supportIncl s).toOrderHom :=
  fun _ _ hab ↦ (supportOrderIso s).strictMono hab

/-- The unique core simplex in `Q^{|supportVertices s| - 1}` whose pushforward along
`supportIncl s` equals `s`. -/
private def coreSimplex {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    RightMappingCubeSimplexData ((supportVertices s).card - 1) k where
  init := (supportOrderIso s).symm ⟨s.init, init_mem_supportVertices s⟩
  chain :=
    { toFun := fun a ↦ Finset.univ.filter fun y ↦
        finalAdjoinOrderHom (supportIncl s) y ∈ s.chain a
      monotone' := fun _ _ hab y hy ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, s.chain.monotone hab (Finset.mem_filter.mp hy).2⟩ }
  chain_zero := by
    ext y
    simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and, s.chain_zero,
      Finset.mem_insert, Finset.mem_singleton]
    have hinj : Function.Injective (finalAdjoinOrderHom (supportIncl s)) :=
      (finalAdjoinOrderHom_strictMono (supportIncl_strictMono s)).injective
    have hinit : finalAdjoinOrderHom (supportIncl s)
        ((supportOrderIso s).symm ⟨s.init, init_mem_supportVertices s⟩).castSucc =
        s.init.castSucc := by
      rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc]
      change ((supportOrderIso s ((supportOrderIso s).symm
        ⟨s.init, init_mem_supportVertices s⟩)).1).castSucc = s.init.castSucc
      rw [(supportOrderIso s).apply_symm_apply]
    have hlast : finalAdjoinOrderHom (supportIncl s) (Fin.last _) = Fin.last (n + 1) :=
      RightMappingCubeSimplexData.finalAdjoinOrderHom_last _
    constructor
    · rintro (h | h)
      · exact Or.inl (hinj (h.trans hinit.symm))
      · exact Or.inr (hinj (h.trans hlast.symm))
    · rintro (rfl | rfl)
      · exact Or.inl hinit
      · exact Or.inr hlast
  init_le := fun a y hy ↦ by
    simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hsm := finalAdjoinOrderHom_strictMono (supportIncl_strictMono s)
    have hinit : finalAdjoinOrderHom (supportIncl s)
        ((supportOrderIso s).symm ⟨s.init, init_mem_supportVertices s⟩).castSucc =
        s.init.castSucc := by
      rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc]
      change ((supportOrderIso s ((supportOrderIso s).symm
        ⟨s.init, init_mem_supportVertices s⟩)).1).castSucc = s.init.castSucc
      rw [(supportOrderIso s).apply_symm_apply]
    exact hsm.le_iff_le.mp (hinit.symm ▸ s.init_le a _ hy)

private lemma coreSimplex_push {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    (coreSimplex s).push (supportIncl s) = s := by
  apply RightMappingCubeSimplexData.ext
  · change (supportOrderIso s ((supportOrderIso s).symm
      ⟨s.init, init_mem_supportVertices s⟩)).1 = s.init
    rw [(supportOrderIso s).apply_symm_apply]
  · ext a x
    simp only [RightMappingCubeSimplexData.push, coreSimplex, OrderHom.coe_mk, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      by_cases hlast : x = Fin.last (n + 1)
      · subst hlast
        exact ⟨Fin.last _,
          by rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_last]; exact hx,
          RightMappingCubeSimplexData.finalAdjoinOrderHom_last _⟩
      · let j : Fin (n + 1) := x.castPred hlast
        have hj_eq : j.castSucc = x := Fin.castSucc_castPred x hlast
        have hj_mem : j ∈ supportVertices s :=
          mem_supportVertices_of_mem_chain s a (hj_eq.symm ▸ hx)
        refine ⟨((supportOrderIso s).symm ⟨j, hj_mem⟩).castSucc, ?_, ?_⟩
        · rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc]
          change ((supportOrderIso s ((supportOrderIso s).symm ⟨j, hj_mem⟩)).1).castSucc ∈
            s.chain a
          rw [(supportOrderIso s).apply_symm_apply, hj_eq]
          exact hx
        · rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc]
          change ((supportOrderIso s ((supportOrderIso s).symm ⟨j, hj_mem⟩)).1).castSucc = x
          rw [(supportOrderIso s).apply_symm_apply, hj_eq]

private lemma supportVertices_map_subset {n k l : ℕ}
    (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (s : RightMappingCubeSimplexData n k) :
    supportVertices (s.map α) ⊆ supportVertices s := by
  intro j hj
  simp only [supportVertices, RightMappingCubeSimplexData.map, OrderHom.coe_mk,
    Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact s.chain.monotone (Fin.le_last _) hj.1

private lemma supportVertices_push {m n k : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (s : RightMappingCubeSimplexData m k) :
    supportVertices (s.push f) = (supportVertices s).image f.toOrderHom := by
  ext j
  simp only [supportVertices, RightMappingCubeSimplexData.push, OrderHom.coe_mk,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hfy⟩
    by_cases hlast : y = Fin.last (m + 1)
    · subst hlast
      rw [RightMappingCubeSimplexData.finalAdjoinOrderHom_last] at hfy
      exact absurd hfy.symm (Fin.castSucc_ne_last j)
    · refine ⟨y.castPred hlast, ?_, ?_⟩
      · rw [Fin.castSucc_castPred]; exact hy
      · rw [← Fin.castSucc_castPred y hlast,
          RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc] at hfy
        exact Fin.castSucc_injective _ hfy
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, hi, RightMappingCubeSimplexData.finalAdjoinOrderHom_castSucc f i⟩

/-- For a subcomplex `S : SSet.Subcomplex Δ[n]`, the corresponding subcomplex `Q_S ⊆ Q^n`
consisting of simplices whose support inclusion lies in `S`. -/
private def rightMappingCubeSubcomplex {n : ℕ} (S : SSet.Subcomplex (Δ[n] : SSet.{u})) :
    SSet.Subcomplex (rightMappingCubeObj.{u} n) where
  obj U := { s | SSet.stdSimplex.objEquiv.symm (supportIncl s.down) ∈
      S.obj (op ⦋(supportVertices s.down).card - 1⦌) }
  map {U V} α s hs := by
    let s' := s.down.map α.unop
    have hsub : supportVertices s' ⊆ supportVertices s.down :=
      supportVertices_map_subset α.unop s.down
    let ι : SimplexCategory.mk ((supportVertices s').card - 1) ⟶
        SimplexCategory.mk ((supportVertices s.down).card - 1) :=
      SimplexCategory.mkHom
        { toFun := fun i ↦ (supportOrderIso s.down).symm
            ⟨(supportOrderIso s' i).1, hsub (supportOrderIso s' i).2⟩
          monotone' := fun _ _ hab ↦
            (supportOrderIso s.down).symm.monotone
              ((supportOrderIso s').monotone hab) }
    have hfac : ι ≫ supportIncl s.down = supportIncl s' := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change (supportOrderIso s.down ((supportOrderIso s.down).symm
        ⟨(supportOrderIso s' i).1, _⟩)).1 = (supportOrderIso s' i).1
      rw [(supportOrderIso s.down).apply_symm_apply]
    have hmem : (Δ[n] : SSet.{u}).map ι.op (SSet.stdSimplex.objEquiv.symm (supportIncl s.down)) ∈
        S.obj (op ⦋(supportVertices s').card - 1⦌) :=
      S.map ι.op hs
    have heq : (Δ[n] : SSet.{u}).map ι.op (SSet.stdSimplex.objEquiv.symm (supportIncl s.down)) =
        SSet.stdSimplex.objEquiv.symm (supportIncl s') := by
      rw [← hfac]
      apply SSet.stdSimplex.ext; intro i; rfl
    change SSet.stdSimplex.objEquiv.symm (supportIncl s') ∈
      S.obj (op ⦋(supportVertices s').card - 1⦌)
    rwa [← heq]

/-- Helper: given `h : x ∈ S.obj (op ⦋d⦌)`, the Yoneda map `Δ[d] ⟶ S` corresponding to `⟨x, h⟩`. -/
private def subcomplexSimplexHom {X : SSet.{u}} (S : SSet.Subcomplex X) {d : ℕ}
    {x : X.obj (op ⦋d⦌)} (hx : x ∈ S.obj (op ⦋d⦌)) :
    (Δ[d] : SSet.{u}) ⟶ (S : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨x, hx⟩

private lemma subcomplexSimplexHom_comp_ι {n d : ℕ} (S : SSet.Subcomplex (Δ[n] : SSet.{u}))
    (f : SimplexCategory.mk d ⟶ SimplexCategory.mk n)
    (hf : SSet.stdSimplex.objEquiv.symm f ∈ S.obj (op ⦋d⦌)) :
    subcomplexSimplexHom S hf ≫ S.ι = SSet.stdSimplex.map f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change S.ι.app (op ⦋d⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (⟨SSet.stdSimplex.objEquiv.symm f, hf⟩ : (S : SSet.{u}).obj (op ⦋d⦌)))) =
    SSet.yonedaEquiv (SSet.stdSimplex.map f)
  rw [Equiv.apply_symm_apply]
  apply SSet.stdSimplex.ext; intro i; rfl

/-- Explicit left inverse `Φ_S : Q_S ⟶ Q_!(S)` to the canonical map `Q_!(S) ⟶ Q_S`. -/
private def rightMappingCubeSubcomplexRetract {n : ℕ}
    (S : SSet.Subcomplex (Δ[n] : SSet.{u})) :
    (rightMappingCubeSubcomplex S : SSet.{u}) ⟶ rightMappingCubeLeft.{u}.obj (S : SSet.{u}) where
  app U := TypeCat.ofHom fun x ↦
    ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋(supportVertices x.1.down).card - 1⦌).inv ≫
      rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S x.2)).app U
      (ULift.up (coreSimplex x.1.down))
  naturality U V α := by
    apply ConcreteCategory.hom_ext; intro x
    have hsub := supportVertices_map_subset α.unop x.1.down
    let d := (supportVertices x.1.down).card - 1
    let d' := (supportVertices (x.1.down.map α.unop)).card - 1
    let ι : SimplexCategory.mk d' ⟶ SimplexCategory.mk d :=
      SimplexCategory.mkHom
        { toFun := fun i ↦ (supportOrderIso x.1.down).symm
            ⟨(supportOrderIso (x.1.down.map α.unop) i).1,
              hsub (supportOrderIso (x.1.down.map α.unop) i).2⟩
          monotone' := fun _ _ hab ↦
            (supportOrderIso x.1.down).symm.monotone
              ((supportOrderIso (x.1.down.map α.unop)).monotone hab) }
    have hfac : ι ≫ supportIncl x.1.down = supportIncl (x.1.down.map α.unop) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact congrArg Subtype.val ((supportOrderIso x.1.down).apply_symm_apply
        ⟨(supportOrderIso (x.1.down.map α.unop) i).1,
          hsub (supportOrderIso (x.1.down.map α.unop) i).2⟩)
    have hy_fac : SSet.stdSimplex.map ι ≫ subcomplexSimplexHom S x.2 =
        subcomplexSimplexHom S ((rightMappingCubeSubcomplex S).map α x.2) := by
      have h1 : subcomplexSimplexHom S x.2 ≫ S.ι =
          SSet.stdSimplex.map (supportIncl x.1.down) :=
        subcomplexSimplexHom_comp_ι S (supportIncl x.1.down) x.2
      have h2 : subcomplexSimplexHom S ((rightMappingCubeSubcomplex S).map α x.2) ≫ S.ι =
          SSet.stdSimplex.map (supportIncl (x.1.down.map α.unop)) :=
        subcomplexSimplexHom_comp_ι S (supportIncl (x.1.down.map α.unop))
          ((rightMappingCubeSubcomplex S).map α x.2)
      rw [← cancel_mono S.ι, Category.assoc, h1, h2, ← Functor.map_comp, hfac]
    have hcore_push : (coreSimplex (x.1.down.map α.unop)).push ι =
        (coreSimplex x.1.down).map α.unop := by
      apply push_injective_of_strictMono (supportIncl_strictMono x.1.down)
      rw [RightMappingCubeSimplexData.push_comp, hfac, coreSimplex_push,
        RightMappingCubeSimplexData.push_map, coreSimplex_push]
    have hnat_iso : rightMappingCubeCosimplicial.{u}.map ι ≫
        (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d⦌).inv =
        (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d'⦌).inv ≫
          rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map ι) :=
      rightMappingCubeLeftStdSimplexIso.{u}.inv.naturality ι
    have hmap : ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d'⦌).inv ≫
        rightMappingCubeLeft.{u}.map
          (subcomplexSimplexHom S ((rightMappingCubeSubcomplex S).map α x.2))).app V
        (ULift.up (coreSimplex (x.1.down.map α.unop))) =
        ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d⦌).inv ≫
          rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S x.2)).app V
          (ULift.up ((coreSimplex x.1.down).map α.unop)) := by
      rw [← hy_fac, Functor.map_comp, ← Category.assoc, ← hnat_iso, Category.assoc]
      change ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d⦌).inv ≫
          rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S x.2)).app V
        (ULift.up ((coreSimplex (x.1.down.map α.unop)).push ι)) = _
      rw [hcore_push]
    refine hmap.trans ?_
    exact natTrans_nat_eq
      ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋d⦌).inv ≫
        rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S x.2)) α
      (ULift.up (coreSimplex x.1.down))

/-- For every subcomplex `S : SSet.Subcomplex Δ[n]`, `Q_!(S.ι) : Q_!(S) ⟶ Q_!(Δ[n])` is a
monomorphism. -/
theorem rightMappingCubeLeft_map_subcomplex_mono {n : ℕ}
    (S : SSet.Subcomplex (Δ[n] : SSet.{u})) :
    Mono (rightMappingCubeLeft.{u}.map S.ι) := by
  classical
  let hcolim := isColimitOfPreserves rightMappingCubeLeft.{u}
    (denseAtUliftYoneda (S : SSet.{u}))
  have hmem_of_hom : ∀ (X : CostructuredArrow uliftYoneda.{u} (S : SSet.{u}))
      (U : SimplexCategoryᵒᵖ) (s : (rightMappingCubeObj.{u} X.left.len).obj U),
      let f : X.left ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (X.hom ≫ S.ι))
      (rightMappingCubeCosimplicial.{u}.map f).app U s ∈
        (rightMappingCubeSubcomplex S).obj U := by
    intro X U s f
    have hf_map : SSet.stdSimplex.map f = X.hom ≫ S.ι := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext; intro i
      change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (X.hom ≫ S.ι))).toOrderHom i = _
      rfl
    let t := s.down.push f
    have hsupp := supportVertices_push f s.down
    have hex : ∀ i : Fin ((supportVertices t).card - 1 + 1),
        (Finset.univ.filter fun j : Fin (X.left.len + 1) ↦
          f.toOrderHom j = (supportOrderIso t i).1).Nonempty := by
      intro i
      have hmem : (supportOrderIso t i).1 ∈ (supportVertices s.down).image f.toOrderHom :=
        hsupp ▸ (supportOrderIso t i).2
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let sec : SimplexCategory.mk ((supportVertices t).card - 1) ⟶ X.left :=
      SimplexCategory.mkHom
        { toFun := fun i ↦ (Finset.univ.filter fun j : Fin (X.left.len + 1) ↦
            f.toOrderHom j = (supportOrderIso t i).1).min' (hex i)
          monotone' := fun i₁ i₂ hle ↦ by
            by_cases heq : i₁ = i₂
            · subst heq; exact le_refl _
            · have hlt : i₁ < i₂ := lt_of_le_of_ne hle heq
              have h1 : f.toOrderHom ((Finset.univ.filter fun j ↦
                  f.toOrderHom j = (supportOrderIso t i₁).1).min' (hex i₁)) =
                  (supportOrderIso t i₁).1 :=
                (Finset.mem_filter.mp (Finset.min'_mem _ (hex i₁))).2
              have h2 : f.toOrderHom ((Finset.univ.filter fun j ↦
                  f.toOrderHom j = (supportOrderIso t i₂).1).min' (hex i₂)) =
                  (supportOrderIso t i₂).1 :=
                (Finset.mem_filter.mp (Finset.min'_mem _ (hex i₂))).2
              by_contra hnot
              have hgt := lt_of_not_ge hnot
              have hle_f := f.toOrderHom.monotone (le_of_lt hgt)
              rw [h1, h2] at hle_f
              exact not_lt_of_ge hle_f ((supportOrderIso t).strictMono hlt) }
    have hsec_f : sec ≫ f = supportIncl t := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (hex i))).2
    have hmap_eq : (SSet.stdSimplex.map sec ≫ X.hom) ≫ S.ι =
        SSet.stdSimplex.map (supportIncl t) := by
      rw [Category.assoc, ← hf_map, ← Functor.map_comp, hsec_f]
    have hyon : SSet.stdSimplex.objEquiv.symm (supportIncl t) =
        S.ι.app _ (SSet.yonedaEquiv (SSet.stdSimplex.map sec ≫ X.hom)) := by
      rw [← SSet.yonedaEquiv_comp, hmap_eq]
      apply SSet.stdSimplex.ext; intro i; rfl
    change SSet.stdSimplex.objEquiv.symm (supportIncl t) ∈
      S.obj (op ⦋(supportVertices t).card - 1⦌)
    rw [hyon]
    exact (SSet.yonedaEquiv (SSet.stdSimplex.map sec ≫ X.hom)).2
  let cocone : Cocone
      ((CostructuredArrow.proj uliftYoneda.{u} (S : SSet.{u}) ⋙ uliftYoneda.{u}) ⋙
        rightMappingCubeLeft.{u}) :=
    { pt := (rightMappingCubeSubcomplex S : SSet.{u})
      ι :=
        { app := fun X ↦
            (rightMappingCubeSubcomplex S).lift
              (rightMappingCubeLeft.{u}.map X.hom ≫ rightMappingCubeLeft.{u}.map S.ι ≫
                (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom)
              (by
                rintro U _ ⟨z, rfl⟩
                let f : X.left ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (X.hom ≫ S.ι))
                have hf_map : SSet.stdSimplex.map f = X.hom ≫ S.ι := by
                  apply SSet.yonedaEquiv.injective
                  apply SSet.stdSimplex.ext; intro i; rfl
                have hnat : rightMappingCubeLeft.{u}.map X.hom ≫ rightMappingCubeLeft.{u}.map S.ι ≫
                    (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom =
                    (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).hom ≫
                      rightMappingCubeCosimplicial.{u}.map f := by
                  rw [← Category.assoc, ← Functor.map_comp, ← hf_map]
                  exact rightMappingCubeLeftStdSimplexIso.{u}.hom.naturality f
                have happ := natTrans_app_eq hnat U z
                rw [happ]
                exact hmem_of_hom X U
                  ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).hom.app U z))
          naturality := fun X Y g ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id, ← cancel_mono (rightMappingCubeSubcomplex S).ι,
              Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι]
            change rightMappingCubeLeft.{u}.map (uliftYoneda.{u}.map g.left) ≫
              rightMappingCubeLeft.{u}.map Y.hom ≫ _ = _
            rw [← Functor.map_comp_assoc, g.w] } }
  let r : rightMappingCubeLeft.{u}.obj (S : SSet.{u}) ⟶
      (rightMappingCubeSubcomplex S : SSet.{u}) :=
    hcolim.desc cocone
  have hr_ι : r ≫ (rightMappingCubeSubcomplex S).ι =
      rightMappingCubeLeft.{u}.map S.ι ≫ (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom := by
    apply hcolim.hom_ext; intro X
    rw [← Category.assoc, hcolim.fac cocone X]
    dsimp only [cocone]
    rw [SSet.Subcomplex.lift_ι]
    rfl
  have hr_retract : r ≫ rightMappingCubeSubcomplexRetract S =
      𝟙 (rightMappingCubeLeft.{u}.obj (S : SSet.{u})) := by
    apply hcolim.hom_ext; intro X
    rw [← Category.assoc, hcolim.fac cocone X]
    rw [← cancel_epi (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    let f : X.left ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (X.hom ≫ S.ι))
    have hf_map : SSet.stdSimplex.map f = X.hom ≫ S.ι := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext; intro i; rfl
    -- Epi-mono factorization `f = e_f ≫ m_f`
    let A : Finset (Fin (n + 1)) := Finset.univ.image f.toOrderHom
    have hA_pos : 0 < A.card := Finset.card_pos.mpr
      ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    let q := A.card - 1
    let eA : Fin (q + 1) ≃o A := A.orderIsoOfFin (Nat.sub_add_cancel hA_pos).symm
    let m_f : SimplexCategory.mk q ⟶ ⦋n⦌ :=
      SimplexCategory.mkHom { toFun := fun i ↦ (eA i).1, monotone' := fun _ _ h ↦ eA.monotone h }
    have hm_strict : StrictMono m_f.toOrderHom := fun _ _ h ↦ eA.strictMono h
    let e_f : X.left ⟶ SimplexCategory.mk q :=
      SimplexCategory.mkHom
        { toFun := fun j ↦ eA.symm ⟨f.toOrderHom j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          monotone' := fun _ _ h ↦ eA.symm.monotone (f.toOrderHom.monotone h) }
    have hem : e_f ≫ m_f = f := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
      change (eA (eA.symm ⟨f.toOrderHom j, _⟩)).1 = f.toOrderHom j
      rw [eA.apply_symm_apply]
    have hex_f : ∀ i : Fin (q + 1),
        (Finset.univ.filter fun j : Fin (X.left.len + 1) ↦ f.toOrderHom j = (eA i).1).Nonempty := by
      intro i
      rcases Finset.mem_image.mp (eA i).2 with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let sec_f : SimplexCategory.mk q ⟶ X.left :=
      SimplexCategory.mkHom
        { toFun := fun i ↦ (Finset.univ.filter fun j : Fin (X.left.len + 1) ↦
            f.toOrderHom j = (eA i).1).min' (hex_f i)
          monotone' := fun i₁ i₂ hle ↦ by
            by_cases heq : i₁ = i₂
            · subst heq; exact le_refl _
            · have hlt := lt_of_le_of_ne hle heq
              have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ (hex_f i₁))).2
              have h2 := (Finset.mem_filter.mp (Finset.min'_mem _ (hex_f i₂))).2
              by_contra hnot
              have hle_f := f.toOrderHom.monotone (le_of_lt (lt_of_not_ge hnot))
              rw [h1, h2] at hle_f
              exact not_lt_of_ge hle_f (eA.strictMono hlt) }
    have hsec_m : sec_f ≫ f = m_f := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (hex_f i))).2
    let x' : (Δ[q] : SSet.{u}) ⟶ (S : SSet.{u}) := SSet.stdSimplex.map sec_f ≫ X.hom
    have hx'_ι : x' ≫ S.ι = SSet.stdSimplex.map m_f := by
      dsimp only [x']; rw [Category.assoc, ← hf_map, ← Functor.map_comp, hsec_m]
    have hx_fac : SSet.stdSimplex.map e_f ≫ x' = X.hom := by
      rw [← cancel_mono S.ι, Category.assoc, hx'_ι, ← Functor.map_comp, hem, hf_map]
    let s' := s.down.push e_f
    have ht_eq : s.down.push f = s'.push m_f := by
      dsimp only [s']; rw [RightMappingCubeSimplexData.push_comp, hem]
    have hsupp_eq : supportVertices (s'.push m_f) = (supportVertices s').image m_f.toOrderHom :=
      supportVertices_push m_f s'
    have hcard_eq : (supportVertices (s'.push m_f)).card = (supportVertices s').card := by
      rw [hsupp_eq, Finset.card_image_of_injective _ hm_strict.injective]
    let iso_d : SimplexCategory.mk ((supportVertices (s'.push m_f)).card - 1) ⟶
        SimplexCategory.mk ((supportVertices s').card - 1) :=
      SimplexCategory.mkHom
        { toFun := Fin.cast (by rw [hcard_eq])
          monotone' := fun _ _ h ↦ h }
    have hsupp_incl : iso_d ≫ supportIncl s' ≫ m_f = supportIncl (s'.push m_f) := by
      have hmono1 : StrictMono (iso_d ≫ supportIncl s' ≫ m_f).toOrderHom := by
        intro a b hab
        apply hm_strict
        apply supportIncl_strictMono s'
        exact hab
      have hmono2 : StrictMono (supportIncl (s'.push m_f)).toOrderHom :=
        supportIncl_strictMono (s'.push m_f)
      have hrange : Set.range (iso_d ≫ supportIncl s' ≫ m_f).toOrderHom =
          Set.range (supportIncl (s'.push m_f)).toOrderHom := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          have hmem : (iso_d ≫ supportIncl s' ≫ m_f).toOrderHom a ∈
              supportVertices (s'.push m_f) := by
            exact Finset.mem_of_subset hsupp_eq.superset
              (Finset.mem_image_of_mem _ (supportOrderIso s' (iso_d.toOrderHom a)).2)
          exact ⟨(supportOrderIso (s'.push m_f)).symm ⟨_, hmem⟩, by
            change (supportOrderIso (s'.push m_f)
              ((supportOrderIso (s'.push m_f)).symm ⟨_, hmem⟩)).1 = _
            rw [(supportOrderIso (s'.push m_f)).apply_symm_apply]⟩
        · rintro ⟨a, rfl⟩
          have hmem : (supportOrderIso (s'.push m_f) a).1 ∈
              (supportVertices s').image m_f.toOrderHom :=
            hsupp_eq ▸ (supportOrderIso (s'.push m_f) a).2
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hj_eq⟩
          let b : Fin ((supportVertices s').card - 1 + 1) := (supportOrderIso s').symm ⟨j, hj⟩
          let a' : Fin ((supportVertices (s'.push m_f)).card - 1 + 1) :=
            Fin.cast (by rw [hcard_eq]) b
          refine ⟨a', ?_⟩
          have ha' : iso_d.toOrderHom a' = b := by
            apply Fin.ext; rfl
          change m_f.toOrderHom ((supportOrderIso s' (iso_d.toOrderHom a')).1) =
            (supportOrderIso (s'.push m_f) a).1
          rw [ha', ← hj_eq]
          change m_f.toOrderHom ((supportOrderIso s' ((supportOrderIso s').symm ⟨j, hj⟩)).1) = _
          rw [(supportOrderIso s').apply_symm_apply]
      apply SimplexCategory.Hom.ext; apply OrderHom.ext
      exact (StrictMono.range_inj_of_wellFoundedLT hmono1 hmono2).mp hrange
    have hcore_eq : (coreSimplex (s'.push m_f)).push iso_d = coreSimplex s' := by
      apply push_injective_of_strictMono (supportIncl_strictMono s')
      apply push_injective_of_strictMono hm_strict
      rw [RightMappingCubeSimplexData.push_comp, RightMappingCubeSimplexData.push_comp,
        hsupp_incl, coreSimplex_push, coreSimplex_push]
    -- Identify `cocone.ι.app X` on `(iso_X).inv s`
    have hm_f : SSet.stdSimplex.objEquiv.symm (supportIncl (s'.push m_f)) ∈
        S.obj (op ⦋(supportVertices (s'.push m_f)).card - 1⦌) := by
      have h := hmem_of_hom X U s
      have h' : SSet.stdSimplex.objEquiv.symm (supportIncl (s.down.push f)) ∈
          S.obj (op ⦋(supportVertices (s.down.push f)).card - 1⦌) := h
      exact ht_eq ▸ h'
    have hval : (cocone.ι.app X).app U
        ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv.app U s) =
        ⟨ULift.up (s'.push m_f), hm_f⟩ := by
      apply Subtype.ext
      change (cocone.ι.app X ≫ (rightMappingCubeSubcomplex S).ι).app U
          ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv.app U s) =
        ULift.up (s'.push m_f)
      have hci : cocone.ι.app X ≫ (rightMappingCubeSubcomplex S).ι =
          rightMappingCubeLeft.{u}.map X.hom ≫ rightMappingCubeLeft.{u}.map S.ι ≫
            (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom :=
        by dsimp only [cocone]; rw [SSet.Subcomplex.lift_ι]
      rw [hci]
      have hnat : (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
          rightMappingCubeLeft.{u}.map X.hom ≫ rightMappingCubeLeft.{u}.map S.ι ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom =
          rightMappingCubeCosimplicial.{u}.map f := by
        calc _ = (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
              ((SSet.stdSimplex ⋙ rightMappingCubeLeft.{u}).map f ≫
                (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom) := by
              rw [← Category.assoc (rightMappingCubeLeft.{u}.map X.hom), ← Functor.map_comp,
                ← hf_map]; rfl
          _ = (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
              (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).hom ≫
              rightMappingCubeCosimplicial.{u}.map f := by
              exact congrArg ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫ ·)
                (rightMappingCubeLeftStdSimplexIso.{u}.hom.naturality f)
          _ = _ := by
              rw [← Category.assoc, (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv_hom_id,
                Category.id_comp]
      have hnat_app := natTrans_app_eq hnat U s
      exact hnat_app.trans (congrArg ULift.up ht_eq)
    -- Evaluate LHS = RHS
    have hLHS : ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
        cocone.ι.app X ≫ rightMappingCubeSubcomplexRetract S).app U s =
        ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋(supportVertices (s'.push m_f)).card - 1⦌).inv ≫
          rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S hm_f)).app U
          (ULift.up (coreSimplex (s'.push m_f))) := by
      change (rightMappingCubeSubcomplexRetract S).app U
        ((cocone.ι.app X).app U ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv.app U s)) = _
      rw [hval]
      rfl
    rw [hLHS]
    have hy_eq : subcomplexSimplexHom S hm_f =
        SSet.stdSimplex.map (iso_d ≫ supportIncl s') ≫ x' := by
      rw [← cancel_mono S.ι, subcomplexSimplexHom_comp_ι, Category.assoc, hx'_ι,
        ← Functor.map_comp, Category.assoc, hsupp_incl]
    have hnat_iso_d : (rightMappingCubeLeftStdSimplexIso.{u}.app
          ⦋(supportVertices (s'.push m_f)).card - 1⦌).inv ≫
        rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map iso_d) =
        rightMappingCubeCosimplicial.{u}.map iso_d ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋(supportVertices s').card - 1⦌).inv :=
      (rightMappingCubeLeftStdSimplexIso.{u}.inv.naturality iso_d).symm
    have hnat_supp : (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋(supportVertices s').card - 1⦌).inv ≫
        rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map (supportIncl s')) =
        rightMappingCubeCosimplicial.{u}.map (supportIncl s') ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv :=
      (rightMappingCubeLeftStdSimplexIso.{u}.inv.naturality (supportIncl s')).symm
    have hnat_ef : (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
        rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map e_f) =
        rightMappingCubeCosimplicial.{u}.map e_f ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv :=
      (rightMappingCubeLeftStdSimplexIso.{u}.inv.naturality e_f).symm
    have hmor : (rightMappingCubeLeftStdSimplexIso.{u}.app
          ⦋(supportVertices (s'.push m_f)).card - 1⦌).inv ≫
        rightMappingCubeLeft.{u}.map (subcomplexSimplexHom S hm_f) =
        rightMappingCubeCosimplicial.{u}.map iso_d ≫
          rightMappingCubeCosimplicial.{u}.map (supportIncl s') ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
          rightMappingCubeLeft.{u}.map x' := by
      rw [hy_eq, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      calc _ = ((rightMappingCubeLeftStdSimplexIso.{u}.app
              ⦋(supportVertices (s'.push m_f)).card - 1⦌).inv ≫
            rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map iso_d)) ≫
            rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map (supportIncl s')) ≫
            rightMappingCubeLeft.{u}.map x' := by simp only [Category.assoc]
        _ = rightMappingCubeCosimplicial.{u}.map iso_d ≫
            ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋(supportVertices s').card - 1⦌).inv ≫
              rightMappingCubeLeft.{u}.map (SSet.stdSimplex.map (supportIncl s'))) ≫
            rightMappingCubeLeft.{u}.map x' := by rw [hnat_iso_d]; simp only [Category.assoc]
        _ = _ := by rw [hnat_supp]; simp only [Category.assoc]
    rw [hmor]
    have hstep1 : (rightMappingCubeCosimplicial.{u}.map iso_d ≫
        rightMappingCubeCosimplicial.{u}.map (supportIncl s') ≫
        (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
        rightMappingCubeLeft.{u}.map x').app U (ULift.up (coreSimplex (s'.push m_f))) =
        ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
          rightMappingCubeLeft.{u}.map x').app U (ULift.up s') := by
      change ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
          rightMappingCubeLeft.{u}.map x').app U
        (ULift.up (((coreSimplex (s'.push m_f)).push iso_d).push (supportIncl s'))) = _
      rw [hcore_eq, coreSimplex_push]
    refine hstep1.trans ?_
    change ((rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
        rightMappingCubeLeft.{u}.map x').app U (ULift.up s') =
      ((rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
        rightMappingCubeLeft.{u}.map X.hom).app U s
    have hmor2 : (rightMappingCubeLeftStdSimplexIso.{u}.app X.left).inv ≫
        rightMappingCubeLeft.{u}.map X.hom =
        rightMappingCubeCosimplicial.{u}.map e_f ≫
          (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋q⦌).inv ≫
          rightMappingCubeLeft.{u}.map x' := by
      conv_lhs => rw [← hx_fac]
      rw [Functor.map_comp, ← Category.assoc, hnat_ef, Category.assoc]
    rw [hmor2]
    rfl
  have : Mono r := mono_of_mono_fac hr_retract
  have : Mono (rightMappingCubeLeft.{u}.map S.ι ≫
      (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom) := by
    rw [← hr_ι]
    exact mono_comp r (rightMappingCubeSubcomplex S).ι
  exact mono_of_mono (rightMappingCubeLeft.{u}.map S.ι)
    (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom

end QLeftMonomorphisms

/-! ## Section 4: Finite subcomplex induction for `pre (π_! S)` -/

section FiniteSubcomplexInduction

open scoped Classical

private lemma isBicategoricalEquivalence_of_iso
    {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory _ _
  let : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory _ _
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private lemma pre_comp_app {A B C K : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.pre (f ≫ g)).app K =
      (MonoidalClosed.pre g).app K ≫ (MonoidalClosed.pre f).app K := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp ((MonoidalClosed.pre (f ≫ g)).app K),
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev,
    MonoidalClosed.uncurry_pre_app,
    ← Category.id_comp ((MonoidalClosed.pre g).app K),
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

private lemma pre_id_app {A K : SSet.{u}} :
    (MonoidalClosed.pre (𝟙 A)).app K = 𝟙 ((ihom A).obj K) := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp ((MonoidalClosed.pre (𝟙 A)).app K),
    MonoidalClosed.uncurry_pre_app, MonoidalCategory.id_whiskerRight, Category.id_comp]

private def preIsoOfIso {A B K : SSet.{u}} (e : A ≅ B) :
    (ihom B).obj K ≅ (ihom A).obj K where
  hom := (MonoidalClosed.pre e.hom).app K
  inv := (MonoidalClosed.pre e.inv).app K
  hom_inv_id := by rw [← pre_comp_app, e.inv_hom_id, pre_id_app]
  inv_hom_id := by rw [← pre_comp_app, e.hom_inv_id, pre_id_app]

private lemma isPullback_pre_of_isPushout
    {A B C D K : SSet.{u}} {f₁ : A ⟶ B} {f₂ : A ⟶ C} {g₁ : B ⟶ D} {g₂ : C ⟶ D}
    (hpo : IsPushout f₁ f₂ g₁ g₂) :
    IsPullback ((MonoidalClosed.pre g₁).app K) ((MonoidalClosed.pre g₂).app K)
      ((MonoidalClosed.pre f₁).app K) ((MonoidalClosed.pre f₂).app K) := by
  have hsq : ((MonoidalClosed.pre g₁).app K) ≫ ((MonoidalClosed.pre f₁).app K) =
      ((MonoidalClosed.pre g₂).app K) ≫ ((MonoidalClosed.pre f₂).app K) := by
    rw [← pre_comp_app, ← pre_comp_app, hpo.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
  have hpoT : IsPushout (f₁ ▷ s.pt) (f₂ ▷ s.pt) (g₁ ▷ s.pt) (g₂ ▷ s.pt) :=
    hpo.map (MonoidalCategory.tensorRight s.pt)
  have hdesc_eq : (f₁ ▷ s.pt) ≫ MonoidalClosed.uncurry s.fst =
      (f₂ ▷ s.pt) ≫ MonoidalClosed.uncurry s.snd := by
    have h1 : (f₁ ▷ s.pt) ≫ MonoidalClosed.uncurry s.fst =
        MonoidalClosed.uncurry (s.fst ≫ (MonoidalClosed.pre f₁).app K) := by
      rw [MonoidalClosed.uncurry_pre_app]
    have h2 : (f₂ ▷ s.pt) ≫ MonoidalClosed.uncurry s.snd =
        MonoidalClosed.uncurry (s.snd ≫ (MonoidalClosed.pre f₂).app K) := by
      rw [MonoidalClosed.uncurry_pre_app]
    rw [h1, h2, s.condition]
  let u : D ⊗ s.pt ⟶ K := hpoT.desc (MonoidalClosed.uncurry s.fst)
    (MonoidalClosed.uncurry s.snd) hdesc_eq
  refine ⟨MonoidalClosed.curry u, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    dsimp only [PullbackCone.mk_fst]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    exact hpoT.inl_desc _ _ _
  · apply MonoidalClosed.uncurry_injective
    dsimp only [PullbackCone.mk_snd]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    exact hpoT.inr_desc _ _ _
  · intro m hm1 hm2
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply hpoT.hom_ext
    · rw [hpoT.inl_desc]
      have h := congrArg MonoidalClosed.uncurry hm1
      dsimp only [PullbackCone.mk_fst] at h
      rw [MonoidalClosed.uncurry_pre_app] at h
      exact h
    · rw [hpoT.inr_desc]
      have h := congrArg MonoidalClosed.uncurry hm2
      dsimp only [PullbackCone.mk_snd] at h
      rw [MonoidalClosed.uncurry_pre_app] at h
      exact h

private lemma isBicategoricalEquivalence_pre_projLeft_of_iso
    {A B K : SSet.{u}} [SSet.KanComplex K] (e : A ≅ B)
    (hA : IsBicategoricalEquivalence
      (ObjectProperty.homMk ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app A)).app K) :
        (⟨(ihom A).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj A)).obj K, inferInstance⟩)) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app B)).app K) :
        (⟨(ihom B).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj B)).obj K, inferInstance⟩) := by
  let e₁ : (⟨(ihom B).obj K, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom A).obj K, inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory (preIsoOfIso e)
  let e₂ : (⟨(ihom (rightMappingCubeLeft.{u}.obj B)).obj K, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom (rightMappingCubeLeft.{u}.obj A)).obj K, inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory (preIsoOfIso (rightMappingCubeLeft.{u}.mapIso e))
  have hsq :
      (ObjectProperty.homMk ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app B)).app K) :
        (⟨(ihom B).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj B)).obj K, inferInstance⟩) ≫ e₂.hom =
      e₁.hom ≫ (ObjectProperty.homMk
        ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app A)).app K) :
        (⟨(ihom A).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj A)).obj K, inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app B)).app K ≫
        (MonoidalClosed.pre (rightMappingCubeLeft.{u}.map e.hom)).app K =
      (MonoidalClosed.pre e.hom).app K ≫
        (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app A)).app K
    rw [← pre_comp_app, ← pre_comp_app, rightMappingCubeProjLeft.{u}.naturality e.hom,
      Functor.id_map]
  have hcomp : IsBicategoricalEquivalence (e₁.hom ≫
      (ObjectProperty.homMk ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app A)).app K) :
        (⟨(ihom A).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj A)).obj K, inferInstance⟩)) :=
    IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso e₁) hA
  rw [← hsq] at hcomp
  exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_iso e₂) hcomp

private lemma isBicategoricalEquivalence_pre_projLeft_stdSimplex
    (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[n] : SSet.{u}))).app K) :
        (⟨(ihom (Δ[n] : SSet.{u})).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj (Δ[n] : SSet.{u}))).obj K, inferInstance⟩) := by
  let e : (⟨(ihom (rightMappingCubeObj.{u} n)).obj K, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom (rightMappingCubeLeft.{u}.obj (Δ[n] : SSet.{u}))).obj K, inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory
      (preIsoOfIso (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌))
  have hfac :
      (ObjectProperty.homMk ((MonoidalClosed.pre (rightMappingCubeProj.{u}.app ⦋n⦌)).app K) :
        (⟨(ihom (Δ[n] : SSet.{u})).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeObj.{u} n)).obj K, inferInstance⟩) ≫ e.hom =
      ObjectProperty.homMk
        ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[n] : SSet.{u}))).app K) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (MonoidalClosed.pre (rightMappingCubeProj.{u}.app ⦋n⦌)).app K ≫
        (MonoidalClosed.pre (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom).app K =
      (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[n] : SSet.{u}))).app K
    rw [← pre_comp_app, ← rightMappingCubeProjLeft_stdSimplex.{u} ⦋n⦌, ← Category.assoc,
      show (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom ≫
          rightMappingCubeLeftStdSimplexIso.{u}.inv.app ⦋n⦌ = 𝟙 _ from
        (rightMappingCubeLeftStdSimplexIso.{u}.app ⦋n⦌).hom_inv_id, Category.id_comp]
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp
    (rightMappingCubeProj_pre_isBicategoricalEquivalence n K)
    (isBicategoricalEquivalence_of_iso e)

private lemma isBicategoricalEquivalence_pre_projLeft_bot
    (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        ((MonoidalClosed.pre
          (rightMappingCubeProjLeft.{u}.app
            ((⊥ : SSet.Subcomplex (Δ[n] : SSet.{u})) : SSet.{u}))).app K) :
        (⟨(ihom ((⊥ : SSet.Subcomplex (Δ[n] : SSet.{u})) : SSet.{u})).obj K, inferInstance⟩ :
          SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj
          ((⊥ : SSet.Subcomplex (Δ[n] : SSet.{u})) : SSet.{u}))).obj K, inferInstance⟩) := by
  let B : SSet.{u} := (⊥ : SSet.Subcomplex (Δ[n] : SSet.{u}))
  have hB_init : IsInitial B := IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
               naturality := fun _ _ _ ↦ by
                 apply ConcreteCategory.hom_ext; intro x; exact False.elim x.2 })
    (fun Y m ↦ by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      exact False.elim x.2)
  have hQB_init : IsInitial (rightMappingCubeLeft.{u}.obj B) :=
    IsInitial.ofUniqueHom
      (fun Y ↦ (rightMappingCubeAdjunction.{u}.homEquiv B Y).symm (hB_init.to _))
      (fun Y m ↦ (rightMappingCubeAdjunction.{u}.homEquiv B Y).injective (by
        rw [Equiv.apply_symm_apply]
        exact hB_init.hom_ext _ _))
  let eB : rightMappingCubeLeft.{u}.obj B ≅ B :=
    { hom := rightMappingCubeProjLeft.{u}.app B
      inv := hB_init.to _
      hom_inv_id := hQB_init.hom_ext _ _
      inv_hom_id := hB_init.hom_ext _ _ }
  let eQ : (⟨(ihom B).obj K, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨(ihom (rightMappingCubeLeft.{u}.obj B)).obj K, inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory (preIsoOfIso eB)
  exact isBicategoricalEquivalence_of_iso eQ

private def faceIncl {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    SimplexCategory.mk (A.card - 1) ⟶ ⦋n⦌ :=
  have hcard : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (Finset.card_pos.mpr hA)
  SimplexCategory.mkHom
    { toFun := fun i ↦ (A.orderIsoOfFin hcard.symm i).1
      monotone' := fun _ _ h ↦ (A.orderIsoOfFin hcard.symm).monotone h }

private lemma faceIncl_strictMono {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    StrictMono (faceIncl A hA).toOrderHom := by
  intro i j hij
  have hcard : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (Finset.card_pos.mpr hA)
  exact (A.orderIsoOfFin hcard.symm).strictMono hij

private lemma faceIncl_image {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    Finset.univ.image (faceIncl A hA).toOrderHom = A := by
  have hcard : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (Finset.card_pos.mpr hA)
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (A.orderIsoOfFin hcard.symm i).2
  · intro hv
    refine ⟨(A.orderIsoOfFin hcard.symm).symm ⟨v, hv⟩, ?_⟩
    change (A.orderIsoOfFin hcard.symm ((A.orderIsoOfFin hcard.symm).symm ⟨v, hv⟩)).1 = v
    simp

private def simplexImage {n k : ℕ} (x : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.image (SSet.stdSimplex.objEquiv x).toOrderHom

private lemma simplexImage_nonempty {n k : ℕ} (x : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)) :
    (simplexImage x).Nonempty :=
  ⟨(SSet.stdSimplex.objEquiv x).toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

private lemma simplexImage_map_subset {n k l : ℕ} (g : ⦋l⦌ ⟶ ⦋k⦌)
    (x : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)) :
    simplexImage ((Δ[n] : SSet.{u}).map g.op x) ⊆ simplexImage x := by
  intro v hv
  simp only [simplexImage, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨i, rfl⟩
  refine ⟨g.toOrderHom i, ?_⟩
  rfl

private lemma simplexImage_objEquiv_symm {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) :
    simplexImage (SSet.stdSimplex.objEquiv.symm f : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)) =
      Finset.univ.image f.toOrderHom := by
  simp only [simplexImage, Equiv.apply_symm_apply]

private def faceSet {n : ℕ} (S : SSet.Subcomplex (Δ[n] : SSet.{u})) :
    Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter fun A ↦
    ∃ hA : A.Nonempty,
      (SSet.stdSimplex.objEquiv.symm (faceIncl A hA) :
        (Δ[n] : SSet.{u}).obj (op ⦋A.card - 1⦌)) ∈ S.obj (op ⦋A.card - 1⦌)

private lemma factor_through_faceIncl {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌)
    {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    (hsub : Finset.univ.image f.toOrderHom ⊆ A) :
    ∃ e : ⦋k⦌ ⟶ ⦋A.card - 1⦌, e ≫ faceIncl A hA = f := by
  have hcard : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (Finset.card_pos.mpr hA)
  let iso := A.orderIsoOfFin hcard.symm
  let e : ⦋k⦌ ⟶ ⦋A.card - 1⦌ := SimplexCategory.mkHom
    { toFun := fun i ↦
        iso.symm ⟨f.toOrderHom i, hsub (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      monotone' := fun i j hij ↦ iso.symm.monotone (f.toOrderHom.monotone hij) }
  refine ⟨e, ?_⟩
  ext i
  exact congrArg Fin.val (by
    change (iso (iso.symm ⟨f.toOrderHom i, _⟩)).1 = f.toOrderHom i
    simp)

private lemma factor_through_faceIncl_split {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) :
    ∃ (e : ⦋k⦌ ⟶ ⦋(Finset.univ.image f.toOrderHom).card - 1⦌)
      (s : ⦋(Finset.univ.image f.toOrderHom).card - 1⦌ ⟶ ⦋k⦌),
      e ≫ faceIncl (Finset.univ.image f.toOrderHom)
        ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ = f ∧
      s ≫ e = 𝟙 _ := by
  let A := Finset.univ.image f.toOrderHom
  have hA : A.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  obtain ⟨e, he⟩ := factor_through_faceIncl f hA (Finset.Subset.refl A)
  have hsurj : Function.Surjective e.toOrderHom := by
    intro j
    have hv : (faceIncl A hA).toOrderHom j ∈ A := by
      have h := Finset.mem_image_of_mem (faceIncl A hA).toOrderHom (Finset.mem_univ j)
      rw [faceIncl_image A hA] at h
      exact h
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi⟩
    refine ⟨i, (faceIncl_strictMono A hA).injective ?_⟩
    have hfe : (faceIncl A hA).toOrderHom (e.toOrderHom i) = f.toOrderHom i :=
      congrArg (fun m : ⦋k⦌ ⟶ ⦋n⦌ ↦ m.toOrderHom i) he
    exact hfe.trans hi
  let fib : Fin ((A.card - 1) + 1) → Finset (Fin (k + 1)) :=
    fun j ↦ Finset.univ.filter (fun i ↦ e.toOrderHom i = j)
  have hfib_ne : ∀ j, (fib j).Nonempty := fun j ↦ by
    obtain ⟨i, hi⟩ := hsurj j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let s : ⦋A.card - 1⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom
    { toFun := fun j ↦ (fib j).min' (hfib_ne j)
      monotone' := fun j₁ j₂ hj ↦ by
        by_contra hlt
        push Not at hlt
        have h1 : e.toOrderHom ((fib j₁).min' (hfib_ne j₁)) = j₁ :=
          (Finset.mem_filter.mp (Finset.min'_mem (fib j₁) (hfib_ne j₁))).2
        have h2 : e.toOrderHom ((fib j₂).min' (hfib_ne j₂)) = j₂ :=
          (Finset.mem_filter.mp (Finset.min'_mem (fib j₂) (hfib_ne j₂))).2
        have hle : j₂ ≤ j₁ := by
          rw [← h1, ← h2]
          exact e.toOrderHom.monotone hlt.le
        have heq : j₁ = j₂ := le_antisymm hj hle
        subst heq
        exact lt_irrefl _ hlt }
  refine ⟨e, s, he, ?_⟩
  ext j
  exact congrArg Fin.val (Finset.mem_filter.mp (Finset.min'_mem (fib j) (hfib_ne j))).2

private lemma mem_subcomplex_iff_image_mem_faceSet {n k : ℕ}
    (S : SSet.Subcomplex (Δ[n] : SSet.{u})) (x : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)) :
    x ∈ S.obj (op ⦋k⦌) ↔ simplexImage x ∈ faceSet S := by
  let f : ⦋k⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv x
  obtain ⟨e, s, he, hse⟩ := factor_through_faceIncl_split f
  have hA : (simplexImage x).Nonempty := simplexImage_nonempty x
  constructor
  · intro hxS
    simp only [faceSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hA, ?_⟩
    have hmap := S.map s.op hxS
    have heq : (Δ[n] : SSet.{u}).map s.op x =
        SSet.stdSimplex.objEquiv.symm (faceIncl (simplexImage x) hA) := by
      apply SSet.stdSimplex.objEquiv.injective
      change s ≫ f = SSet.stdSimplex.objEquiv.{u}
        (SSet.stdSimplex.objEquiv.{u}.symm (faceIncl (simplexImage x) hA))
      rw [Equiv.apply_symm_apply]
      have h1 : s ≫ (e ≫ faceIncl (Finset.univ.image f.toOrderHom)
          ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩) =
          faceIncl (simplexImage x) hA := by
        rw [← Category.assoc, hse, Category.id_comp]
        rfl
      simpa [he] using h1
    rwa [← heq]
  · intro hmem
    simp only [faceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨_, hface⟩
    have hmap := S.map e.op hface
    have heq : (Δ[n] : SSet.{u}).map e.op
        (SSet.stdSimplex.objEquiv.symm (faceIncl (simplexImage x) hA)) = x := by
      apply SSet.stdSimplex.objEquiv.injective
      change e ≫ faceIncl (simplexImage x) hA = f
      exact he
    rwa [← heq]

private lemma faceSet_downward_closed {n : ℕ} (S : SSet.Subcomplex (Δ[n] : SSet.{u}))
    {A B : Finset (Fin (n + 1))} (hB : B.Nonempty) (hBA : B ⊆ A) (hA : A ∈ faceSet S) :
    B ∈ faceSet S := by
  simp only [faceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  rcases hA with ⟨hAne, hAface⟩
  refine ⟨hB, ?_⟩
  have hsub : Finset.univ.image (faceIncl B hB).toOrderHom ⊆ A := by
    rw [faceIncl_image B hB]; exact hBA
  obtain ⟨e, he⟩ := factor_through_faceIncl (faceIncl B hB) hAne hsub
  have hmap := S.map e.op hAface
  have heq : (Δ[n] : SSet.{u}).map e.op
      (SSet.stdSimplex.objEquiv.symm (faceIncl A hAne)) =
      SSet.stdSimplex.objEquiv.symm (faceIncl B hB) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change e ≫ faceIncl A hAne = faceIncl B hB
    exact he
  rwa [← heq]

/-- For every finite subcomplex `S ⊆ Δ[n]` and every Kan complex `K`, precomposition with
`rightMappingCubeProjLeft.app S : Q_!(S) ⟶ S` is a bicategorical equivalence on mapping spaces
into `K`. -/
theorem rightMappingCubeProjLeft_subcomplex_pre_isBicategoricalEquivalence
    (K : SSet.{u}) [SSet.KanComplex K] :
    ∀ (N : ℕ) (n : ℕ) (S : SSet.Subcomplex (Δ[n] : SSet.{u})),
      (faceSet S).card = N →
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (S : SSet.{u}))).app K) :
          (⟨(ihom (S : SSet.{u})).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom (rightMappingCubeLeft.{u}.obj (S : SSet.{u}))).obj K, inferInstance⟩) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n S hN
    rcases eq_or_ne N 0 with rfl | hN0
    · have hSbot : S = ⊥ := by
        apply le_antisymm _ bot_le
        intro U x hx
        cases U with | op U =>
        cases U with | mk k =>
        have hmem : simplexImage x ∈ faceSet S := (mem_subcomplex_iff_image_mem_faceSet S x).mp hx
        have hemp : faceSet S = ∅ := Finset.card_eq_zero.mp hN
        rw [hemp] at hmem
        exact False.elim (Finset.notMem_empty _ hmem)
      subst hSbot
      exact isBicategoricalEquivalence_pre_projLeft_bot n K
    · have hne : (faceSet S).Nonempty :=
        Finset.card_pos.mp (by rw [hN]; exact Nat.pos_of_ne_zero hN0)
      obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image (faceSet S) Finset.card hne
      have hA_ne : A.Nonempty := (Finset.mem_filter.mp hA_mem).2.1
      let d : ℕ := A.card - 1
      let fA : ⦋d⦌ ⟶ ⦋n⦌ := faceIncl A hA_ne
      let S' : SSet.Subcomplex (Δ[n] : SSet.{u}) :=
        { obj := fun U ↦ {x ∈ S.obj U | simplexImage x ≠ A}
          map := fun {U V} g x hx ↦ by
            cases U with | op U =>
            cases V with | op V =>
            cases U with | mk k =>
            cases V with | mk l =>
            refine ⟨S.map g hx.1, fun heq ↦ hx.2 ?_⟩
            have hsub : simplexImage ((Δ[n] : SSet.{u}).map g x) ⊆ simplexImage x :=
              simplexImage_map_subset g.unop x
            rw [heq] at hsub
            have hmemx : simplexImage x ∈ faceSet S :=
              (mem_subcomplex_iff_image_mem_faceSet S x).mp hx.1
            have hle : (simplexImage x).card ≤ A.card := hA_max _ hmemx
            exact (Finset.eq_of_subset_of_card_le hsub hle).symm }
      let T : SSet.Subcomplex (Δ[n] : SSet.{u}) :=
        SSet.Subcomplex.range (SSet.stdSimplex.map fA)
      have hT_mem_iff : ∀ {k : ℕ} (x : (Δ[n] : SSet.{u}).obj (op ⦋k⦌)),
          x ∈ T.obj (op ⦋k⦌) ↔ simplexImage x ⊆ A := by
        intro k x
        constructor
        · rintro ⟨y, rfl⟩
          intro v hv
          simp only [simplexImage, Finset.mem_image, Finset.mem_univ, true_and] at hv
          rcases hv with ⟨i, rfl⟩
          rw [← faceIncl_image A hA_ne]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · intro hsub
          obtain ⟨e, he⟩ := factor_through_faceIncl (SSet.stdSimplex.objEquiv x) hA_ne hsub
          refine ⟨SSet.stdSimplex.objEquiv.symm e, ?_⟩
          apply SSet.stdSimplex.objEquiv.injective
          change e ≫ fA = SSet.stdSimplex.objEquiv x
          exact he
      have hsup : S' ⊔ T = S := by
        apply le_antisymm
        · refine sup_le (fun _ _ hx ↦ hx.1) (fun U x hx ↦ ?_)
          cases U with | op U =>
          cases U with | mk k =>
          rw [mem_subcomplex_iff_image_mem_faceSet]
          exact faceSet_downward_closed S (simplexImage_nonempty x) ((hT_mem_iff x).mp hx) hA_mem
        · intro U x hx
          cases U with | op U =>
          cases U with | mk k =>
          by_cases hAeq : simplexImage x = A
          · exact Or.inr ((hT_mem_iff x).mpr hAeq.le)
          · exact Or.inl ⟨hx, hAeq⟩
      have hfA_mono : Mono (SSet.stdSimplex.map fA : (Δ[d] : SSet.{u}) ⟶ Δ[n]) := by
        rw [NatTrans.mono_iff_mono_app]
        intro U
        rw [mono_iff_injective]
        intro x y hxy
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        exact congrArg Fin.val ((faceIncl_strictMono A hA_ne).injective
          (congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom i) hxy))
      let eT : (Δ[d] : SSet.{u}) ≅ (T : SSet.{u}) :=
        asIso (SSet.Subcomplex.toRange (SSet.stdSimplex.map fA))
      have heT_ι : eT.hom ≫ T.ι = SSet.stdSimplex.map fA :=
        SSet.Subcomplex.toRange_ι (SSet.stdSimplex.map fA)
      have hbd_iff : ∀ {k : ℕ} (y : (Δ[d] : SSet.{u}).obj (op ⦋k⦌)),
          y ∈ (SSet.boundary.{u} d).obj (op ⦋k⦌) ↔
            ((SSet.stdSimplex.map fA).app (op ⦋k⦌) y) ∈ (S' ⊓ T).obj (op ⦋k⦌) := by
        intro k y
        rw [SSet.mem_boundary_iff_notMem_range]
        have hT_y : (SSet.stdSimplex.map fA).app (op ⦋k⦌) y ∈ T.obj (op ⦋k⦌) := ⟨y, rfl⟩
        have hS_y : (SSet.stdSimplex.map fA).app (op ⦋k⦌) y ∈ S.obj (op ⦋k⦌) := by
          rw [← hsup]; exact Or.inr hT_y
        have himg_eq : simplexImage ((SSet.stdSimplex.map fA).app (op ⦋k⦌) y) =
            (simplexImage y).image fA.toOrderHom := by
          ext v
          simp only [simplexImage, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨(SSet.stdSimplex.objEquiv y).toOrderHom i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨⟨hS_y, fun heq ↦ hj ?_⟩, hT_y⟩
          have hv : fA.toOrderHom j ∈ A := by
            rw [← faceIncl_image A hA_ne]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          rw [← heq, himg_eq, Finset.mem_image] at hv
          rcases hv with ⟨j', hj', hfj⟩
          have hjj' : j' = j := (faceIncl_strictMono A hA_ne).injective hfj
          subst hjj'
          simp only [simplexImage, Finset.mem_image, Finset.mem_univ, true_and] at hj'
          rcases hj' with ⟨i, hi⟩
          exact ⟨i, hi⟩
        · intro hmem
          have hneA : simplexImage ((SSet.stdSimplex.map fA).app (op ⦋k⦌) y) ≠ A := hmem.1.2
          by_contra hall
          push Not at hall
          apply hneA
          rw [himg_eq, ← faceIncl_image A hA_ne]
          congr 1
          ext j
          simp only [simplexImage, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact hall j
      let eB_hom :
          (SSet.boundary.{u} d : SSet.{u}) ⟶ ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}) :=
        SSet.Subcomplex.lift ((SSet.boundary.{u} d).ι ≫ SSet.stdSimplex.map fA) (by
          rintro U _ ⟨y, rfl⟩
          cases U with | op U =>
          cases U with | mk k =>
          exact (hbd_iff y.1).mp y.2)
      let eB_inv :
          ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}) ⟶ (SSet.boundary.{u} d : SSet.{u}) :=
        SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE inf_le_right ≫ eT.inv) (by
          rintro U _ ⟨z, rfl⟩
          cases U with | op U =>
          cases U with | mk k =>
          let y := (SSet.Subcomplex.homOfLE inf_le_right ≫ eT.inv).app (op ⦋k⦌) z
          have hfy : (SSet.stdSimplex.map fA).app (op ⦋k⦌) y = z.1 := by
            have h1 : (SSet.Subcomplex.homOfLE inf_le_right ≫ eT.inv ≫ eT.hom ≫ T.ι).app
                (op ⦋k⦌) z = z.1 := by
              rw [eT.inv_hom_id_assoc, SSet.Subcomplex.homOfLE_ι]
              rfl
            rw [heT_ι] at h1
            exact h1
          exact (hbd_iff y).mpr (by rw [hfy]; exact z.2))
      let eB : (SSet.boundary.{u} d : SSet.{u}) ≅ ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}) :=
        { hom := eB_hom
          inv := eB_inv
          hom_inv_id := by
            rw [← cancel_mono (SSet.boundary.{u} d).ι, Category.id_comp, Category.assoc,
              SSet.Subcomplex.lift_ι, ← cancel_mono (SSet.stdSimplex.map fA), Category.assoc,
              ← heT_ι, Category.assoc, eT.inv_hom_id_assoc,
              SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.lift_ι, heT_ι]
          inv_hom_id := by
            rw [← cancel_mono (S' ⊓ T).ι, Category.id_comp, Category.assoc,
              SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
              Category.assoc, ← heT_ι, ← Category.assoc eT.inv, eT.inv_hom_id, Category.id_comp,
              SSet.Subcomplex.homOfLE_ι] }
      have heB_sq : eB.hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
          (SSet.boundary.{u} d).ι ≫ eT.hom := by
        rw [← cancel_mono T.ι, Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.lift_ι,
          Category.assoc, heT_ι]
      have hS'_card : (faceSet S').card < N := by
        have hfeq : faceSet S' = (faceSet S).erase A := by
          ext B
          simp only [faceSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hB, hBS, hneA⟩
            rw [simplexImage_objEquiv_symm, faceIncl_image B hB] at hneA
            exact ⟨hneA, hB, hBS⟩
          · rintro ⟨hneA, hB, hBS⟩
            refine ⟨hB, hBS, ?_⟩
            rw [simplexImage_objEquiv_symm, faceIncl_image B hB]
            exact hneA
        rw [hfeq, Finset.card_erase_of_mem hA_mem, hN]
        exact Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.zero_lt_one
      have hbd_card : (faceSet (SSet.boundary.{u} d)).card < N := by
        have hle : (faceSet (SSet.boundary.{u} d)).card ≤ ((faceSet S).erase A).card := by
          refine Finset.card_le_card_of_injOn (fun B ↦ B.image fA.toOrderHom) ?_ ?_
          · intro B hB
            simp only [Finset.mem_coe, faceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hB
            rcases hB with ⟨hBne, hBmem⟩
            rw [SSet.mem_boundary_iff_notMem_range] at hBmem
            rcases hBmem with ⟨j, hj⟩
            have hneA : B.image fA.toOrderHom ≠ A := by
              intro heq
              have hv : fA.toOrderHom j ∈ B.image fA.toOrderHom := by
                rw [heq, ← faceIncl_image A hA_ne]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              rw [Finset.mem_image] at hv
              rcases hv with ⟨j', hj', hfj⟩
              have hjj' : j' = j := (faceIncl_strictMono A hA_ne).injective hfj
              subst hjj'
              rw [← faceIncl_image B hBne] at hj'
              simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj'
              rcases hj' with ⟨i, hi⟩
              exact hj ⟨i, hi⟩
            have hsubA : B.image fA.toOrderHom ⊆ A := by
              intro v hv
              rw [Finset.mem_image] at hv
              rcases hv with ⟨j', _, rfl⟩
              rw [← faceIncl_image A hA_ne]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
            exact Finset.mem_erase.mpr ⟨hneA,
              faceSet_downward_closed S (hBne.image _) hsubA hA_mem⟩
          · intro B₁ _ B₂ _ heq
            ext j
            have h := Finset.ext_iff.mp heq (fA.toOrderHom j)
            simp only [Finset.mem_image] at h
            constructor
            · intro hj1
              obtain ⟨j', hj', hfj⟩ := h.mp ⟨j, hj1, rfl⟩
              rwa [← (faceIncl_strictMono A hA_ne).injective hfj]
            · intro hj2
              obtain ⟨j', hj', hfj⟩ := h.mpr ⟨j, hj2, rfl⟩
              rwa [← (faceIncl_strictMono A hA_ne).injective hfj]
        rw [Finset.card_erase_of_mem hA_mem, hN] at hle
        exact lt_of_le_of_lt hle (Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.zero_lt_one)
      have hbicart : Lattice.BicartSq (S' ⊓ T) S' T S := ⟨hsup, rfl⟩
      have hpo : IsPushout (SSet.Subcomplex.homOfLE inf_le_left)
          (SSet.Subcomplex.homOfLE inf_le_right)
          (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left))
          (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right)) :=
        SSet.Subcomplex.BicartSq.isPushout hbicart
      have hpoQ : IsPushout
          (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE inf_le_left))
          (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE inf_le_right))
          (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left)))
          (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right))) :=
        hpo.map rightMappingCubeLeft.{u}
      have hpb := isPullback_pre_of_isPushout (K := K) hpo
      have hpbQ := isPullback_pre_of_isPushout (K := K) hpoQ
      have hp : SSet.anodyneExtensions.rlp
          ((MonoidalClosed.pre (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T))).app K) :=
        pre_mono_mem_anodyneExtensions_rlp
      have hQmono : Mono
          (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T))) := by
        have h := congrArg (rightMappingCubeLeft.{u}.map ·) heB_sq
        rw [Functor.map_comp, Functor.map_comp] at h
        have : Mono (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} d).ι) :=
          rightMappingCubeLeft_map_subcomplex_mono (SSet.boundary.{u} d)
        have : Mono (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} d).ι ≫
            rightMappingCubeLeft.{u}.map eT.hom) := mono_comp _ _
        rw [← h] at this
        have hfac : rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T)) =
            rightMappingCubeLeft.{u}.map eB.inv ≫
              (rightMappingCubeLeft.{u}.map eB.hom ≫
                rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T))) := by
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eB.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
        rw [hfac]
        have : IsIso (rightMappingCubeLeft.{u}.map eB.inv) :=
          (rightMappingCubeLeft.{u}.mapIso eB.symm).isIso_hom
        exact mono_comp _ _
      have hq : SSet.anodyneExtensions.rlp
          ((MonoidalClosed.pre
            (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T)))).app K) :=
        pre_mono_mem_anodyneExtensions_rlp
      have hfA := ih (faceSet S').card hS'_card n S' rfl
      have hfB := isBicategoricalEquivalence_pre_projLeft_of_iso eT
        (isBicategoricalEquivalence_pre_projLeft_stdSimplex d K)
      have hfC := isBicategoricalEquivalence_pre_projLeft_of_iso eB
        (ih (faceSet (SSet.boundary.{u} d)).card hbd_card d (SSet.boundary.{u} d) rfl)
      have hfg : (MonoidalClosed.pre (SSet.Subcomplex.homOfLE inf_le_left)).app K ≫
            (MonoidalClosed.pre
              (rightMappingCubeProjLeft.{u}.app ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}))).app K =
          (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (S' : SSet.{u}))).app K ≫
            (MonoidalClosed.pre
              (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE inf_le_left))).app K := by
        rw [← pre_comp_app, ← pre_comp_app,
          show rightMappingCubeProjLeft.{u}.app ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}) ≫
              SSet.Subcomplex.homOfLE (inf_le_left : S' ⊓ T ≤ S') =
            rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_left : S' ⊓ T ≤ S')) ≫
              rightMappingCubeProjLeft.{u}.app (S' : SSet.{u}) from
            (rightMappingCubeProjLeft.{u}.naturality
              (SSet.Subcomplex.homOfLE (inf_le_left : S' ⊓ T ≤ S'))).symm]
      have hfp : (MonoidalClosed.pre (SSet.Subcomplex.homOfLE inf_le_right)).app K ≫
            (MonoidalClosed.pre
              (rightMappingCubeProjLeft.{u}.app ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}))).app K =
          (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (T : SSet.{u}))).app K ≫
            (MonoidalClosed.pre
              (rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE inf_le_right))).app K := by
        rw [← pre_comp_app, ← pre_comp_app,
          show rightMappingCubeProjLeft.{u}.app ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}) ≫
              SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T) =
            rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T)) ≫
              rightMappingCubeProjLeft.{u}.app (T : SSet.{u}) from
            (rightMappingCubeProjLeft.{u}.naturality
              (SSet.Subcomplex.homOfLE (inf_le_right : S' ⊓ T ≤ T))).symm]
      have hcog := isBicategoricalEquivalence_pullback_of_kanFibrations hpb hpbQ hp hq
        ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (S' : SSet.{u}))).app K)
        ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (T : SSet.{u}))).app K)
        ((MonoidalClosed.pre
          (rightMappingCubeProjLeft.{u}.app ((S' ⊓ T : SSet.Subcomplex _) : SSet.{u}))).app K)
        hfg hfp hfA hfB hfC
      have hlift_eq :
          hpbQ.lift
            ((MonoidalClosed.pre (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left))).app K ≫
              (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (S' : SSet.{u}))).app K)
            ((MonoidalClosed.pre (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right))).app K ≫
              (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (T : SSet.{u}))).app K)
            (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb.w, Category.assoc, hfp,
              ← Category.assoc]) =
          (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (S : SSet.{u}))).app K := by
        apply hpbQ.hom_ext
        · rw [hpbQ.lift_fst, ← pre_comp_app, ← pre_comp_app,
            show rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left)) ≫
                rightMappingCubeProjLeft.{u}.app (S : SSet.{u}) =
              rightMappingCubeProjLeft.{u}.app (S' : SSet.{u}) ≫
                SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left) from
              rightMappingCubeProjLeft.{u}.naturality (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_left))]
        · rw [hpbQ.lift_snd, ← pre_comp_app, ← pre_comp_app,
            show rightMappingCubeLeft.{u}.map (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right)) ≫
                rightMappingCubeProjLeft.{u}.app (S : SSet.{u}) =
              rightMappingCubeProjLeft.{u}.app (T : SSet.{u}) ≫
                SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right) from
              rightMappingCubeProjLeft.{u}.naturality (SSet.Subcomplex.homOfLE (hsup ▸ le_sup_right))]
      convert hcog using 1
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hlift_eq.symm

/-- For every `m : ℕ` and every Kan complex `K`, precomposition with
`rightMappingCubeProjLeft.app (∂Δ[m]) : Q_!(∂Δ[m]) ⟶ ∂Δ[m]` is a bicategorical equivalence on
mapping spaces into `K`. -/
theorem rightMappingCubeProjLeft_boundary_pre_isBicategoricalEquivalence
    (m : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        ((MonoidalClosed.pre
          (rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}))).app K) :
        (⟨(ihom (SSet.boundary.{u} m : SSet.{u})).obj K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom (rightMappingCubeLeft.{u}.obj (SSet.boundary.{u} m : SSet.{u}))).obj K,
          inferInstance⟩) :=
  rightMappingCubeProjLeft_subcomplex_pre_isBicategoricalEquivalence K _ m (SSet.boundary.{u} m) rfl

end FiniteSubcomplexInduction

/-! ## Section 5: `IsBicategoricalEquivalence (rightMappingCubeProjRightQCatMap C X Y)` and
unconditional `coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence` -/

section ProjRightBicategoricalEquivalence

private def rightMappingCubeLeftTensor (A B : SSet.{u}) :
    rightMappingCubeLeft.{u}.obj (A ⊗ B) ⟶ rightMappingCubeLeft.{u}.obj A ⊗ B :=
  CartesianMonoidalCategory.lift
    (rightMappingCubeLeft.{u}.map (CartesianMonoidalCategory.fst A B))
    (rightMappingCubeLeft.{u}.map (CartesianMonoidalCategory.snd A B) ≫
      rightMappingCubeProjLeft.{u}.app B)

private lemma rightMappingCubeLeftTensor_natural {A A' B B' : SSet.{u}}
    (f : A ⟶ A') (g : B ⟶ B') :
    rightMappingCubeLeft.{u}.map (f ⊗ₘ g) ≫ rightMappingCubeLeftTensor A' B' =
      rightMappingCubeLeftTensor A B ≫ (rightMappingCubeLeft.{u}.map f ⊗ₘ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [rightMappingCubeLeftTensor, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst,
      ← Functor.map_comp]
  · simp only [rightMappingCubeLeftTensor, Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc (rightMappingCubeLeft.{u}.map (f ⊗ₘ g)), ← Functor.map_comp,
      CartesianMonoidalCategory.tensorHom_snd, Functor.map_comp, Category.assoc,
      rightMappingCubeProjLeft.{u}.naturality g, Functor.id_map]

private lemma rightMappingCubeLeftTensor_comp_proj (A B : SSet.{u}) :
    rightMappingCubeLeftTensor A B ≫ (rightMappingCubeProjLeft.{u}.app A ▷ B) =
      rightMappingCubeProjLeft.{u}.app (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [rightMappingCubeLeftTensor, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    exact rightMappingCubeProjLeft.{u}.naturality (CartesianMonoidalCategory.fst A B)
  · simp only [rightMappingCubeLeftTensor, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
    exact rightMappingCubeProjLeft.{u}.naturality (CartesianMonoidalCategory.snd A B)

private lemma adjunction_symm_projRight {A K : SSet.{u}} (f : A ⟶ K) :
    (rightMappingCubeAdjunction.{u}.homEquiv A K).symm
        (f ≫ rightMappingCubeProjRight.{u}.app K) =
      rightMappingCubeProjLeft.{u}.app A ≫ f := by
  rw [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
  change rightMappingCubeLeft.{u}.map f ≫
      (rightMappingCubeAdjunction.{u}.homEquiv K K).symm (rightMappingCubeProjRight.{u}.app K) = _
  have hcomp : (rightMappingCubeAdjunction.{u}.homEquiv K K).symm
      (rightMappingCubeProjRight.{u}.app K) = rightMappingCubeProjLeft.{u}.app K := by
    rw [rightMappingCubeProjRight]
    exact (rightMappingCubeAdjunction.{u}.homEquiv K K).symm_apply_apply _
  rw [hcomp, rightMappingCubeProjLeft.{u}.naturality f, Functor.id_map]

open SSet.modelCategoryQuillen in
private lemma kanComplex_stdSimplex0 : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (isFibrant_iff (Δ[0] : SSet.{u})).2
  change Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

/-- For any Kan complex `K` whose image `Q^*(K)` is also a Kan complex, the natural comparison
map `rightMappingCubeProjRight.app K : K ⟶ Q^*(K)` is a bicategorical equivalence. -/
theorem rightMappingCubeProjRight_isBicategoricalEquivalence
    (K : SSet.{u}) [SSet.KanComplex K] [SSet.KanComplex (rightMappingCubeRight.{u}.obj K)] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (rightMappingCubeProjRight.{u}.app K) :
        (⟨K, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨rightMappingCubeRight.{u}.obj K, inferInstance⟩) := by
  apply isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan
  intro m fX g₀ hcompat
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
  let g₀' : rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ⟶ K :=
    (rightMappingCubeAdjunction.{u}.homEquiv (Δ[m] : SSet.{u}) K).symm g₀
  have hg₀'_compat : rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι ≫ g₀' =
      rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}) ≫ fX := by
    change fX ≫ rightMappingCubeProjRight.{u}.app K = (SSet.boundary.{u} m).ι ≫ g₀ at hcompat
    rw [← Adjunction.homEquiv_naturality_left_symm, ← hcompat, adjunction_symm_projRight]
  -- Form the fiber pullbacks F₁ and F₂ over fX and π_!(∂Δ[m]) ≫ fX
  let pt₁ : (Δ[0] : SSet.{u}) ⟶ (ihom (SSet.boundary.{u} m : SSet.{u})).obj K :=
    MonoidalClosed.curry (CartesianMonoidalCategory.fst _ _ ≫ fX)
  let pt₂ : (Δ[0] : SSet.{u}) ⟶
      (ihom (rightMappingCubeLeft.{u}.obj (SSet.boundary.{u} m : SSet.{u}))).obj K :=
    pt₁ ≫ (MonoidalClosed.pre
      (rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}))).app K
  let p₁ : (ihom (Δ[m] : SSet.{u})).obj K ⟶ (ihom (SSet.boundary.{u} m : SSet.{u})).obj K :=
    (MonoidalClosed.pre (SSet.boundary.{u} m).ι).app K
  let p₂ : (ihom (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}))).obj K ⟶
      (ihom (rightMappingCubeLeft.{u}.obj (SSet.boundary.{u} m : SSet.{u}))).obj K :=
    (MonoidalClosed.pre (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι)).app K
  let F₁ : SSet.{u} := pullback pt₁ p₁
  let F₂ : SSet.{u} := pullback pt₂ p₂
  have hpb₁ : IsPullback (pullback.fst pt₁ p₁) (pullback.snd pt₁ p₁) pt₁ p₁ :=
    IsPullback.of_hasPullback pt₁ p₁
  have hpb₂ : IsPullback (pullback.fst pt₂ p₂) (pullback.snd pt₂ p₂) pt₂ p₂ :=
    IsPullback.of_hasPullback pt₂ p₂
  have hp₁ : SSet.anodyneExtensions.rlp p₁ := pre_mono_mem_anodyneExtensions_rlp
  have : Mono (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι) :=
    rightMappingCubeLeft_map_subcomplex_mono (SSet.boundary.{u} m)
  have hp₂ : SSet.anodyneExtensions.rlp p₂ := pre_mono_mem_anodyneExtensions_rlp
  have : SSet.KanComplex F₁ :=
    kanComplex_of_anodyneExtensions_rlp (anodyneExtensions_rlp_of_isPullback hpb₁ hp₁)
  have : SSet.KanComplex F₂ :=
    kanComplex_of_anodyneExtensions_rlp (anodyneExtensions_rlp_of_isPullback hpb₂ hp₂)
  have hfp : p₁ ≫ (MonoidalClosed.pre
        (rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}))).app K =
      (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}))).app K ≫ p₂ := by
    dsimp only [p₁, p₂]
    rw [← pre_comp_app, ← pre_comp_app,
      show rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}) ≫ (SSet.boundary.{u} m).ι =
          rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι ≫
            rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}) from
        (rightMappingCubeProjLeft.{u}.naturality (SSet.boundary.{u} m).ι).symm]
  have hfg : pt₁ ≫ (MonoidalClosed.pre
        (rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}))).app K =
      𝟙 (Δ[0] : SSet.{u}) ≫ pt₂ := by
    rw [Category.id_comp]
  have hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk (𝟙 (Δ[0] : SSet.{u})) :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(Δ[0] : SSet.{u}), inferInstance⟩) :=
    isBicategoricalEquivalence_of_iso (Iso.refl _)
  have hfB := isBicategoricalEquivalence_pre_projLeft_stdSimplex m K
  have hfC := rightMappingCubeProjLeft_boundary_pre_isBicategoricalEquivalence m K
  have hF_equiv := isBicategoricalEquivalence_pullback_of_kanFibrations
    hpb₁ hpb₂ hp₁ hp₂
    (𝟙 (Δ[0] : SSet.{u}))
    ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}))).app K)
    ((MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}))).app K)
    hfg hfp hfA hfB hfC
  let phi : F₁ ⟶ F₂ := hpb₂.lift
    (pullback.fst pt₁ p₁ ≫ 𝟙 (Δ[0] : SSet.{u}))
    (pullback.snd pt₁ p₁ ≫
      (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}))).app K)
    (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb₁.w, Category.assoc, hfp,
      ← Category.assoc])
  have hphi_snd : phi ≫ pullback.snd pt₂ p₂ =
      pullback.snd pt₁ p₁ ≫
        (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}))).app K :=
    hpb₂.lift_snd _ _ _
  -- Lift the 0-simplex g₀' of F₂ across the bicategorical equivalence phi : F₁ ⟶ F₂
  let g₀_pt : (Δ[0] : SSet.{u}) ⟶ (ihom (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}))).obj K :=
    MonoidalClosed.curry (CartesianMonoidalCategory.fst _ _ ≫ g₀')
  have hg₀_pt_cond : 𝟙 (Δ[0] : SSet.{u}) ≫ pt₂ = g₀_pt ≫ p₂ := by
    rw [Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    dsimp only [pt₂, pt₁, g₀_pt, p₂]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, Category.assoc, hg₀'_compat]
  let y₀ : (Δ[0] : SSet.{u}) ⟶ F₂ := hpb₂.lift (𝟙 (Δ[0] : SSet.{u})) g₀_pt hg₀_pt_cond
  have hy₀_snd : y₀ ≫ pullback.snd pt₂ p₂ = g₀_pt := hpb₂.lift_snd _ _ _
  have hbd0_empty : ∀ {U : SimplexCategoryᵒᵖ},
      (SSet.boundary.{u} 0 : SSet.{u}).obj U → False := by
    intro U ⟨z, hz⟩
    rw [SSet.boundary_zero] at hz
    exact hz
  let f0 : (SSet.boundary.{u} 0 : SSet.{u}) ⟶ F₁ :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ False.elim (hbd0_empty z)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro z; exact False.elim (hbd0_empty z) }
  have hcompat0 : f0 ≫ phi = (SSet.boundary.{u} 0).ι ≫ y₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact False.elim (hbd0_empty z)
  obtain ⟨x₀, H_raw, _, hH0, hH1, _⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence
      (ObjectProperty.homMk phi : (⟨F₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F₂, inferInstance⟩)
      hF_equiv 0 f0 y₀ hcompat0
  -- Extract lX : Δ[m] ⟶ K from x₀ : Δ[0] ⟶ F₁
  let v0_m : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}))
  let lX : (Δ[m] : SSet.{u}) ⟶ K :=
    v0_m ≫ MonoidalClosed.uncurry (x₀ ≫ pullback.snd pt₁ p₁)
  have hlX_bd : (SSet.boundary.{u} m).ι ≫ lX = fX := by
    dsimp only [lX]
    have hv0_nat : (SSet.boundary.{u} m).ι ≫ v0_m =
        CartesianMonoidalCategory.lift (𝟙 (SSet.boundary.{u} m : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} m : SSet.{u})) ≫
          ((SSet.boundary.{u} m).ι ▷ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [v0_m]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hv0_nat, Category.assoc]
    have h1 : ((SSet.boundary.{u} m).ι ▷ (Δ[0] : SSet.{u})) ≫
          MonoidalClosed.uncurry (x₀ ≫ pullback.snd pt₁ p₁) =
        MonoidalClosed.uncurry (x₀ ≫ pullback.snd pt₁ p₁ ≫ p₁) := by
      rw [← Category.assoc x₀, MonoidalClosed.uncurry_pre_app]
    rw [h1, ← hpb₁.w, ← Category.assoc]
    have hterm : x₀ ≫ pullback.fst pt₁ p₁ = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.id_comp, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  -- Extract the edge H : Δ[1] ⟶ F₂ from H_raw : Δ[0] ⟶ (ihom Δ[1]).obj F₂
  let e1 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
  let H : (Δ[1] : SSet.{u}) ⟶ F₂ := e1 ≫ MonoidalClosed.uncurry H_raw
  have hH_at0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ H = x₀ ≫ phi := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro u
    have h := uncurry_comp_eval₀ H_raw U u
    rw [hH0] at h
    refine (congrArg ((MonoidalClosed.uncurry H_raw).app U) (Prod.ext ?_ ?_)).trans h
    · apply SSet.stdSimplex.ext; intro i; rfl
    · apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)
  have hH_at1 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ H = y₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro u
    have h := uncurry_comp_eval₁ H_raw U u
    rw [hH1] at h
    refine (congrArg ((MonoidalClosed.uncurry H_raw).app U) (Prod.ext ?_ ?_)).trans h
    · apply SSet.stdSimplex.ext; intro i; rfl
    · apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)
  -- Uncurry H ≫ snd to uH : Q_!(Δ[m]) ⊗ Δ[1] ⟶ K, precompose with rightMappingCubeLeftTensor,
  -- transpose via rightMappingCubeAdjunction, swap, and curry to K_hom : Δ[m] ⟶ (ihom Δ[1]).obj (Q^*(K))
  let uH : rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ K :=
    MonoidalClosed.uncurry (H ≫ pullback.snd pt₂ p₂)
  let h_prod : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ rightMappingCubeRight.{u}.obj K :=
    (rightMappingCubeAdjunction.{u}.homEquiv ((Δ[m] : SSet.{u}) ⊗ Δ[1]) K)
      (rightMappingCubeLeftTensor (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ uH)
  let K_hom : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (rightMappingCubeRight.{u}.obj K) :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[m] : SSet.{u})).hom ≫ h_prod)
  refine ⟨lX, K_hom, hlX_bd, ?_, ?_, ?_⟩
  · -- K_hom ≫ internalHomEdgeEval₀ = lX ≫ rightMappingCubeProjRight.app K
    apply (rightMappingCubeAdjunction.{u}.homEquiv (Δ[m] : SSet.{u}) K).symm.injective
    change (rightMappingCubeAdjunction.{u}.homEquiv (Δ[m] : SSet.{u}) K).symm _ =
      (rightMappingCubeAdjunction.{u}.homEquiv (Δ[m] : SSet.{u}) K).symm
        (lX ≫ rightMappingCubeProjRight.{u}.app K)
    rw [adjunction_symm_projRight]
    let ι₀ : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    have hK0_eq : K_hom ≫ internalHomEdgeEval₀ (rightMappingCubeRight.{u}.obj K) = ι₀ ≫ h_prod := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have h := (uncurry_comp_eval₀ K_hom U x).symm
      refine h.trans ?_
      have hu : MonoidalClosed.uncurry K_hom =
          (β_ (Δ[1] : SSet.{u}) (Δ[m] : SSet.{u})).hom ≫ h_prod :=
        MonoidalClosed.uncurry_curry _
      rw [hu]
      rfl
    rw [hK0_eq, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    have hι₀_fac : rightMappingCubeLeft.{u}.map ι₀ ≫
          rightMappingCubeLeftTensor (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u}) =
        CartesianMonoidalCategory.lift (𝟙 (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u})))
          (SSet.stdSimplex.isTerminalObj₀.from _ ) ≫
          (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ◁
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [rightMappingCubeLeftTensor, ι₀, ← Functor.map_comp]
      · simp only [rightMappingCubeLeftTensor, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc (rightMappingCubeLeft.{u}.map ι₀), ← Functor.map_comp]
        simp only [ι₀, CartesianMonoidalCategory.lift_snd, Functor.map_comp, Category.assoc,
          rightMappingCubeProjLeft.{u}.naturality, Functor.id_map]
        rw [← Category.assoc (rightMappingCubeLeft.{u}.map _)]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hι₀_fac, Category.assoc]
    have huH0 : (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ◁
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ uH =
        MonoidalClosed.uncurry (x₀ ≫ phi ≫ pullback.snd pt₂ p₂) := by
      dsimp only [uH]
      rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hH_at0, Category.assoc]
    rw [huH0, hphi_snd, ← Category.assoc, ← Category.assoc]
    have hpre : MonoidalClosed.uncurry (x₀ ≫ pullback.snd pt₁ p₁ ≫
          (MonoidalClosed.pre (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}))).app K) =
        (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}) ▷ (Δ[0] : SSet.{u})) ≫
          MonoidalClosed.uncurry (x₀ ≫ pullback.snd pt₁ p₁) := by
      rw [← Category.assoc x₀, MonoidalClosed.uncurry_pre_app]
    rw [Category.assoc x₀, hpre, ← Category.assoc]
    have hv_eq : CartesianMonoidalCategory.lift
          (𝟙 (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u})))
          (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          (rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}) ▷ (Δ[0] : SSet.{u})) =
        rightMappingCubeProjLeft.{u}.app (Δ[m] : SSet.{u}) ≫ v0_m := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [v0_m]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hv_eq, Category.assoc]
  · -- K_hom ≫ internalHomEdgeEval₁ = g₀
    apply (rightMappingCubeAdjunction.{u}.homEquiv (Δ[m] : SSet.{u}) K).symm.injective
    let ι₁ : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    have hK1_eq : K_hom ≫ internalHomEdgeEval₁ (rightMappingCubeRight.{u}.obj K) = ι₁ ≫ h_prod := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have h := (uncurry_comp_eval₁ K_hom U x).symm
      refine h.trans ?_
      have hu : MonoidalClosed.uncurry K_hom =
          (β_ (Δ[1] : SSet.{u}) (Δ[m] : SSet.{u})).hom ≫ h_prod :=
        MonoidalClosed.uncurry_curry _
      rw [hu]
      rfl
    rw [hK1_eq, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    have hι₁_fac : rightMappingCubeLeft.{u}.map ι₁ ≫
          rightMappingCubeLeftTensor (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u}) =
        CartesianMonoidalCategory.lift (𝟙 (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u})))
          (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ◁
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [rightMappingCubeLeftTensor, ι₁, ← Functor.map_comp]
      · simp only [rightMappingCubeLeftTensor, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        rw [← Category.assoc (rightMappingCubeLeft.{u}.map ι₁), ← Functor.map_comp]
        simp only [ι₁, CartesianMonoidalCategory.lift_snd, Functor.map_comp, Category.assoc,
          rightMappingCubeProjLeft.{u}.naturality, Functor.id_map]
        rw [← Category.assoc (rightMappingCubeLeft.{u}.map _)]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hι₁_fac, Category.assoc]
    have huH1 : (rightMappingCubeLeft.{u}.obj (Δ[m] : SSet.{u}) ◁
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ uH =
        MonoidalClosed.uncurry (y₀ ≫ pullback.snd pt₂ p₂) := by
      dsimp only [uH]
      rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hH_at1]
    rw [huH1, hy₀_snd, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · -- ∂Δ[m].ι ≫ K_hom = constantInternalHomFamily (fX ≫ rightMappingCubeProjRight.app K)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change _ = MonoidalClosed.uncurry
      (constantInternalHomFamily (fX ≫ rightMappingCubeProjRight.{u}.app K))
    have hconst_uncurry :
        MonoidalClosed.uncurry
          (constantInternalHomFamily (fX ≫ rightMappingCubeProjRight.{u}.app K)) =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (SSet.boundary.{u} m : SSet.{u}) ≫
          fX ≫ rightMappingCubeProjRight.{u}.app K := by
      unfold constantInternalHomFamily
      exact MonoidalClosed.uncurry_curry _
    rw [hconst_uncurry]
    rw [← cancel_epi (β_ (SSet.boundary.{u} m : SSet.{u}) (Δ[1] : SSet.{u})).hom]
    have hbraid_nat : (β_ (SSet.boundary.{u} m : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) ≫
          (β_ (Δ[1] : SSet.{u}) (Δ[m] : SSet.{u})).hom =
        ((SSet.boundary.{u} m).ι ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    have hbraid_snd : (β_ (SSet.boundary.{u} m : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (SSet.boundary.{u} m : SSet.{u}) =
        CartesianMonoidalCategory.fst (SSet.boundary.{u} m : SSet.{u}) (Δ[1] : SSet.{u}) := by
      simp
    simp only [← Category.assoc] at hbraid_nat ⊢
    rw [hbraid_nat, hbraid_snd]
    apply (rightMappingCubeAdjunction.{u}.homEquiv
      ((SSet.boundary.{u} m : SSet.{u}) ⊗ Δ[1]) K).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      adjunction_symm_projRight]
    have hten_nat : rightMappingCubeLeft.{u}.map ((SSet.boundary.{u} m).ι ▷ (Δ[1] : SSet.{u})) ≫
          rightMappingCubeLeftTensor (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u}) =
        rightMappingCubeLeftTensor (SSet.boundary.{u} m : SSet.{u}) (Δ[1] : SSet.{u}) ≫
          (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι ▷ (Δ[1] : SSet.{u})) := by
      have h := rightMappingCubeLeftTensor_natural (SSet.boundary.{u} m).ι (𝟙 (Δ[1] : SSet.{u}))
      rwa [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h
    rw [← Category.assoc, hten_nat, Category.assoc]
    have huH_bd : (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι ▷ (Δ[1] : SSet.{u})) ≫ uH =
        CartesianMonoidalCategory.fst _ _ ≫
          rightMappingCubeProjLeft.{u}.app (SSet.boundary.{u} m : SSet.{u}) ≫ fX := by
      dsimp only [uH]
      have h1 : (rightMappingCubeLeft.{u}.map (SSet.boundary.{u} m).ι ▷ (Δ[1] : SSet.{u})) ≫
            MonoidalClosed.uncurry (H ≫ pullback.snd pt₂ p₂) =
          MonoidalClosed.uncurry (H ≫ pullback.snd pt₂ p₂ ≫ p₂) := by
        rw [← Category.assoc H, MonoidalClosed.uncurry_pre_app]
      rw [h1, ← hpb₂.w, ← Category.assoc]
      dsimp only [pt₂, pt₁]
      rw [← Category.assoc (H ≫ _), MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rw [huH_bd, ← Category.assoc, rightMappingCubeLeftTensor, CartesianMonoidalCategory.lift_fst,
      ← Category.assoc, rightMappingCubeProjLeft.{u}.naturality, Functor.id_map, Category.assoc]

/-- For every fibrant `SSet`-enriched category `C` and objects `X, Y : C`, the comparison map
`rightMappingCubeProjRightQCatMap C X Y` is a bicategorical equivalence. -/
theorem rightMappingCubeProjRightQCatMap_isBicategoricalEquivalence
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]
    (X Y : C) :
    IsBicategoricalEquivalence (rightMappingCubeProjRightQCatMap C X Y) := by
  let : SSet.KanComplex (rightMappingCubeRight.{u}.obj (X ⟶[SSet.{u}] Y)) :=
    rightMappingSpaceQRight_kanComplex C (X := X) (Y := Y)
  exact rightMappingCubeProjRight_isBicategoricalEquivalence (X ⟶[SSet.{u}] Y)

/-- Unconditional bicategorical equivalence between the enriched hom Kan complex `X ⟶[SSet] Y`
and the right mapping space of the homotopy coherent nerve `N^{hc}(C)`. -/
theorem coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]
    (X Y : C) :
    IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y) :=
  coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_projRight C X Y
    (rightMappingCubeProjRightQCatMap_isBicategoricalEquivalence C X Y)

end ProjRightBicategoricalEquivalence

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
