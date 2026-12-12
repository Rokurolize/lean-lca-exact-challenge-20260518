/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCommaExtensions
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import LeanLCAExactChallenge.Infinity.QCatEnrichedWhiskering
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyEquivalence

/-! # General quasicategory reflective/coreflective adjoint existence (Lurie HTT 5.2.7.8)

This file establishes general reflective and coreflective adjoint existence in `SSet.QCat`:

1. **Section 1 (Pushout-product lifting for left and right fibrations)**: shows that every
   `LeftFibration` lifts against `(unionProd Λ[1, 0] ∂Δ[n]).ι` (via Mathlib's
   `SSet.prodStdSimplex.pairingCore (0 : Fin 1) n`) and dually every `RightFibration` lifts
   against `(unionProd Λ[1, 1] ∂Δ[n]).ι`.
2. **Section 2 (Trivial fibrations and initial-object boundary extensions)**: proves that any
   `LeftFibration` which is a bicategorical equivalence is a retract of
   `counitMappingCylinderProj` and hence lies in `(monomorphisms SSet).rlp`, proves the fiberwise
   equivalence criterion for `LeftFibration`s, and derives boundary extensions from initial
   objects in `(underSlice C x)_D` via `hasAllSpecialLeftHornFillers_direct`.
3. **Section 3 (Reflective and coreflective adjoint existence)**: constructs the reflection
   homotopy `H : Δ[1] ⊗ C ⟶ C` by skeletal induction using the `pairingCore` cells, detects
   pointwise equivalences in functor quasicategories via `InternalHomPointwiseEquivalence`, and
   exports `isRightAdjoint_fullSubQCatIncl_of_reflections`,
   `isLeftAdjoint_fullSubQCatIncl_of_coreflections`, `isLeftAdjoint_of_pointwiseUniversalComma`,
   and `isRightAdjoint_of_pointwiseUniversalCocomma`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

/-! ## Section 1: Pushout-product lifting for left and right fibrations -/

section PushoutProductLifting

/-- Every `LeftFibration` lifts against the pushout-product inclusion
`(unionProd Λ[1, 0] ∂Δ[n]).ι : unionProd Λ[1, 0] ∂Δ[n] ⟶ Δ[1] ⊗ Δ[n]`. -/
theorem leftFibration_hasLiftingProperty_unionProd_horn10_boundary
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (n : ℕ) :
    HasLiftingProperty
      (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[n]).ι p :=
  leftAnodyneExtensions_hasLiftingProperty (leftAnodyneExtensions_unionProd_ι (0 : Fin 1) n)

private def boundaryOpIso (n : ℕ) :
    ((SSet.boundary.{u} n).op : SSet.{u}) ≅ SSet.boundary n where
  hom := SSet.Subcomplex.lift
    ((SSet.boundary n).op.ι ≫ (SSet.stdSimplex.opIso (SimplexCategory.mk n)).hom) (by
      intro d _ hy
      rcases hy with ⟨x, _, rfl⟩
      change ((SSet.stdSimplex.opIso (SimplexCategory.mk n)).hom.app d x.val) ∈
        (SSet.boundary n).obj d
      have hpre := congrArg (fun (S : (Δ[n] : SSet.{u}).Subcomplex) ↦
        ((SSet.stdSimplex.opIso (SimplexCategory.mk n)).hom.app d x.val) ∈ S.obj d)
        (SSet.op_boundary.{u} n)
      dsimp only at hpre
      rw [← hpre]
      change ((SSet.stdSimplex.opIso (SimplexCategory.mk n)).inv.app d
        ((SSet.stdSimplex.opIso (SimplexCategory.mk n)).hom.app d x.val)) ∈
          (SSet.boundary n).op.obj d
      simp)
  inv := SSet.Subcomplex.lift
    ((SSet.boundary n).ι ≫ (SSet.stdSimplex.opIso (SimplexCategory.mk n)).inv) (by
      intro d _ hy
      rcases hy with ⟨x, _, rfl⟩
      change ((SSet.stdSimplex.opIso (SimplexCategory.mk n)).inv.app d x.val) ∈
        (SSet.boundary n).op.obj d
      have hpre := congrArg (fun (S : (Δ[n] : SSet.{u}).Subcomplex) ↦ x.val ∈ S.obj d)
        (SSet.op_boundary.{u} n)
      exact hpre.mpr x.property)
  hom_inv_id := by
    apply (cancel_mono (SSet.boundary n).op.ι).1
    erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
    simp
  inv_hom_id := by
    apply (cancel_mono (SSet.boundary n).ι).1
    erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
    simp

private def prodOpIso (X Y : SSet.{u}) :
    (X ⊗ Y).op ≅ X.op ⊗ Y.op where
  hom := CartesianMonoidalCategory.lift
    (SSet.opFunctor.map (CartesianMonoidalCategory.fst X Y))
    (SSet.opFunctor.map (CartesianMonoidalCategory.snd X Y))
  inv :=
    { app := fun U ↦ TypeCat.ofHom (fun z ↦ (z.1, z.2))
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext U z
    rfl
  inv_hom_id := by
    ext U z
    · rfl
    · rfl

private def unionProdHorn11OpArrowIso (n : ℕ) :
    Arrow.mk (SSet.opFunctor.map
      (SSet.Subcomplex.unionProd.{u} Λ[1, (1 : Fin 2)] ∂Δ[n]).ι) ≅
    Arrow.mk (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[n]).ι := by
  let eProd : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).op ≅ (Δ[1] : SSet.{u}) ⊗ Δ[n] :=
    prodOpIso (Δ[1] : SSet.{u}) Δ[n] ≪≫
      ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)) ⊗ᵢ
        (SSet.stdSimplex.opIso (SimplexCategory.mk n)))
  let A : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    SSet.Subcomplex.unionProd Λ[1, (1 : Fin 2)] ∂Δ[n]
  let B : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    SSet.Subcomplex.unionProd Λ[1, (0 : Fin 2)] ∂Δ[n]
  have hmem_fwd : ∀ (U : SimplexCategoryᵒᵖ) (x : (A.op : SSet.{u}).obj U),
      eProd.hom.app U (A.op.ι.app U x) ∈ B.obj U := by
    intro U x
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    have hx' : x2 ∈ (SSet.boundary n).obj (SimplexCategory.rev.op.obj U) ∨
        x1 ∈ (SSet.horn 1 (1 : Fin 2)).obj (SimplexCategory.rev.op.obj U) :=
      (SSet.Subcomplex.mem_unionProd_iff _ _ _).mp hx
    rw [SSet.Subcomplex.mem_unionProd_iff]
    rcases hx' with hx2 | hx1
    · left
      exact ((boundaryOpIso n).hom.app U ⟨x2, hx2⟩).property
    · right
      have hsub : ((SSet.stdSimplex.opIso ⦋1⦌).hom.app U x1) ∈ (SSet.horn 1 (1 : Fin 2).rev).obj U :=
        ((hornOpIso 1 (1 : Fin 2)).hom.app U ⟨x1, hx1⟩).property
      have hrev : (1 : Fin 2).rev = (0 : Fin 2) := by decide
      exact hrev ▸ hsub
  have hmem_bwd : ∀ (U : SimplexCategoryᵒᵖ) (x : (B : SSet.{u}).obj U),
      eProd.inv.app U (B.ι.app U x) ∈ A.op.obj U := by
    intro U x
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    have hx' : x2 ∈ (SSet.boundary n).obj U ∨ x1 ∈ (SSet.horn 1 (0 : Fin 2)).obj U :=
      (SSet.Subcomplex.mem_unionProd_iff _ _ _).mp hx
    change (eProd.inv.app U (x1, x2)) ∈ A.obj (SimplexCategory.rev.op.obj U)
    rw [SSet.Subcomplex.mem_unionProd_iff]
    rcases hx' with hx2 | hx1
    · left
      exact ((boundaryOpIso n).inv.app U ⟨x2, hx2⟩).property
    · right
      have hrev : (1 : Fin 2).rev = (0 : Fin 2) := by decide
      have hx1' : x1 ∈ (SSet.horn 1 (1 : Fin 2).rev).obj U := by rw [hrev]; exact hx1
      exact ((hornOpIso 1 (1 : Fin 2)).inv.app U ⟨x1, hx1'⟩).property
  let eDom : (A.op : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift (A.op.ι ≫ eProd.hom) (by
        rintro U _ ⟨x, rfl⟩
        exact hmem_fwd U x)
      inv := SSet.Subcomplex.lift (B.ι ≫ eProd.inv) (by
        rintro U _ ⟨x, rfl⟩
        exact hmem_bwd U x)
      hom_inv_id := by
        apply (cancel_mono A.op.ι).1
        erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
        simp
      inv_hom_id := by
        apply (cancel_mono B.ι).1
        erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
        simp }
  refine Arrow.isoMk eDom eProd ?_
  rfl

/-- Dual: every `RightFibration` lifts against the pushout-product inclusion
`(unionProd Λ[1, 1] ∂Δ[n]).ι : unionProd Λ[1, 1] ∂Δ[n] ⟶ Δ[1] ⊗ Δ[n]`. -/
theorem rightFibration_hasLiftingProperty_unionProd_horn11_boundary
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (n : ℕ) :
    HasLiftingProperty
      (SSet.Subcomplex.unionProd.{u} Λ[1, (1 : Fin 2)] ∂Δ[n]).ι p := by
  rw [← hasLiftingProperty_op_iff]
  rw [HasLiftingProperty.iff_of_arrow_iso_left (unionProdHorn11OpArrowIso n)]
  exact leftFibration_hasLiftingProperty_unionProd_horn10_boundary (SSet.opFunctor.map p) n

end PushoutProductLifting

/-! ## Section 2: Trivial fibrations from left fibrations that are bicategorical equivalences -/

section LeftFibrationTrivial

private def endpointFiberObjectChoice_of_equiv
    {X Y : SSet.QCat.{u}} {F : X ⟶ Y} (hf : IsBicategoricalEquivalence F) :
    EndpointFiberObjectChoice F := by
  let e := hf.choose
  have he : e.hom = F := hf.choose_spec
  let ε := internalHomEdgeOfTwoIso e.counit
  have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e.counit
  refine
    { preimage := fun y ↦ e.inv.hom.app (op ⦋0⦌) y
      counitEdge := fun y ↦
        SSet.Edge.castEndpoints
          (by
            change F.hom.app (op ⦋0⦌) (e.inv.hom.app (op ⦋0⦌) y) = (e.inv ≫ e.hom).hom.app (op ⦋0⦌) y
            rw [he]; rfl)
          (by rfl)
          (internalHomEdgeApp ε y)
      counitEdge_isEquivalence := fun y ↦
        (internalHomEdgeApp_isEquivalence ε hε y).castEndpoints _ _ }

private def counitMappingCylinderSec {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    X.obj ⟶ counitMappingCylinder F :=
  let constF : X.obj ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom) (by
      rintro U _ ⟨a, rfl⟩ i
      change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj
            (((ihom (Δ[1] : SSet.{u})).obj Y.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app U a)))))
      let x₀ : X.obj _⦋0⦌ := X.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op a
      let v₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
      have hs : SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj
            (((ihom (Δ[1] : SSet.{u})).obj Y.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app U a))) =
          (SSet.Edge.id v₀).edge := by
        have hnat : ((ihom (Δ[1] : SSet.{u})).obj Y.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app U a) =
            (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app (op ⦋0⦌) x₀ :=
          (ConcreteCategory.congr_hom
            ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).naturality
              (SimplexCategory.const ⦋0⦌ U.unop i).op) a).symm
        rw [hnat]
        have hunit : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y.obj)).symm
            ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app (op ⦋0⦌) x₀) =
            (SSet.unitHomEquiv X.obj).symm x₀ ≫
              constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom :=
          unitHomEquiv_symm_natural _ _
        unfold internalHomVertexMap
        rw [hunit]
        unfold constantInternalHomFamily MonoidalClosed.uncurry'
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        have hbase : SSet.yonedaEquiv
            ((ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj) =
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ := by
          let c : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          let tUnit : IsTerminal (𝟙_ SSet.{u}) :=
            SemiCartesianMonoidalCategory.isTerminalTensorUnit
          have hfac : (ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj =
              c ≫ tUnit.from (Δ[0] : SSet.{u}) ≫ (SSet.unitHomEquiv X.obj).symm x₀ := by
            have hsnd : (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
                SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj =
                SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) ≫
                  (SSet.unitHomEquiv X.obj).symm x₀ := by
              apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p; rfl
            rw [hsnd, ← Category.assoc, ← Category.assoc (f := c)]
            congr 1
          rw [hfac]
          have h0 : tUnit.from (Δ[0] : SSet.{u}) ≫ (SSet.unitHomEquiv X.obj).symm x₀ =
              SSet.yonedaEquiv.symm x₀ := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact Equiv.apply_symm_apply (SSet.unitHomEquiv X.obj) x₀
          rw [h0, SSet.yonedaEquiv_comp]
          have hnat1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x₀)
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
          have hid0 : (SSet.yonedaEquiv.symm x₀).app (op ⦋0⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x₀ :=
            Equiv.apply_symm_apply SSet.yonedaEquiv x₀
          rw [hid0] at hnat1
          exact hnat1.symm
        change F.hom.app (op ⦋1⦌) (SSet.yonedaEquiv
            ((ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj)) = _
        rw [hbase]
        have hσ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 :=
          Subsingleton.elim _ _
        exact (ConcreteCategory.congr_hom
          (F.hom.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) x₀).trans (by
          rw [hσ])
      rw [hs]
      have hid : SSet.Edge.mk' (SSet.Edge.id v₀).edge =
          SSet.Edge.castEndpoints (SSet.Edge.id v₀).src_eq (SSet.Edge.id v₀).tgt_eq
            (SSet.Edge.id v₀) := by
        apply SSet.Edge.ext
        simp only [SSet.Edge.mk'_edge, SSet.Edge.castEndpoints_edge]
      rw [hid]
      exact (edgeIsEquivalence_id v₀).castEndpoints _ _)
  have hconstF0 : constF ≫ equivEdgeEval₀ Y.obj = F.hom := by
    dsimp only [equivEdgeEval₀, constF]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    change (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom)).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, a) =
      F.hom.app U a
    rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl
  pullback.lift (𝟙 X.obj) constF (by rw [Category.id_comp, hconstF0])

private lemma counitMappingCylinderSec_fst {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderSec F ≫ counitMappingCylinderFst F = 𝟙 X.obj :=
  by
    dsimp only [counitMappingCylinderSec, counitMappingCylinderFst]
    exact pullback.lift_fst _ _ _

private lemma counitMappingCylinderSec_proj {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderSec F ≫ counitMappingCylinderProj F = F.hom := by
  dsimp only [counitMappingCylinderSec, counitMappingCylinderProj, counitMappingCylinderEdge]
  rw [← Category.assoc, pullback.lift_snd]
  dsimp only [equivEdgeEval₁]
  rw [← Category.assoc, SSet.Subcomplex.lift_ι]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  change (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom)).app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, a) =
    F.hom.app U a
  rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry]
  rfl

private lemma horn10_ι_eq_const' :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι =
      CartesianMonoidalCategory.toUnit (Λ[1, (0 : Fin 2)] : SSet.{u}) ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
  ext U x
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  have hx := (SSet.mem_horn_iff_notMem_range x.1 0).1 x.2
  rcases hx with ⟨j, hjne, hjnot⟩
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hne : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ≠ 1 := fun heq ↦ hjnot ⟨i, heq⟩
  have hval : (SSet.stdSimplex.objEquiv x.1).toOrderHom i = 0 := by
    have hlt : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val < 2 :=
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).isLt
    have hne' : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val ≠ 1 := fun hv ↦
      hne (Fin.ext hv)
    apply Fin.ext
    change ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val = 0
    omega
  exact congrArg Fin.val hval

/-- Any `LeftFibration` `p : E ⟶ B` between quasicategories admits a retraction
`r : counitMappingCylinder p ⟶ E` over `B` of the canonical section `counitMappingCylinderSec p`. -/
theorem leftFibration_retract_counitMappingCylinderProj
    {E B : SSet.QCat.{u}} (p : E ⟶ B) [LeftFibration p.hom] :
    ∃ r : counitMappingCylinder p ⟶ E.obj,
      counitMappingCylinderSec p ≫ r = 𝟙 E.obj ∧
      r ≫ p.hom = counitMappingCylinderProj p := by
  let M := counitMappingCylinder p
  let s : E.obj ⟶ M := counitMappingCylinderSec p
  have : Mono s := mono_of_mono_fac (counitMappingCylinderSec_fst p)
  let H : (Δ[1] : SSet.{u}) ⊗ M ⟶ B.obj :=
    MonoidalClosed.uncurry (counitMappingCylinderEdge p ≫ (equivalenceEdgeInternalHom B.obj).ι)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (SSet.horn.{u} 1 (0 : Fin 2)).ι s
  have hAnod : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq
      (horn_ι_mem_leftAnodyneExtensions (by decide : (0 : Fin 2) < Fin.last 1))
  have : HasLiftingProperty sq.ι p.hom := leftAnodyneExtensions_hasLiftingProperty hAnod
  let top1 : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ M ⟶ E.obj :=
    CartesianMonoidalCategory.snd _ M ≫ counitMappingCylinderFst p
  let top2 : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj :=
    CartesianMonoidalCategory.snd _ E.obj
  have htop_compat :
      ((Λ[1, (0 : Fin 2)] : SSet.{u}) ◁ s) ≫ top1 =
      ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ E.obj) ≫ top2 := by
    dsimp only [top1, top2]
    ext U z
    change (counitMappingCylinderSec p ≫ counitMappingCylinderFst p).app U z.2 = z.2
    rw [counitMappingCylinderSec_fst]
    rfl
  let top : sq.pt ⟶ E.obj := sq.isPushout.desc top2 top1 htop_compat.symm
  have hcomm : top ≫ p.hom = sq.ι ≫ H := by
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
      dsimp only [top2, H, s]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E.obj ≫ p.hom =
        ((Δ[1] : SSet.{u}) ◁ counitMappingCylinderSec p) ≫
          MonoidalClosed.uncurry (counitMappingCylinderEdge p ≫ (equivalenceEdgeInternalHom B.obj).ι)
      rw [← MonoidalClosed.uncurry_natural_left]
      have hsec_edge : counitMappingCylinderSec p ≫ counitMappingCylinderEdge p ≫
          (equivalenceEdgeInternalHom B.obj).ι =
          constantInternalHomFamily (A := (Δ[1] : SSet.{u})) p.hom := by
        dsimp only [counitMappingCylinderSec, counitMappingCylinderEdge]
        rw [← Category.assoc, pullback.lift_snd, SSet.Subcomplex.lift_ι]
      rw [hsec_edge, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
      dsimp only [top1, H]
      rw [Category.assoc, counitMappingCylinder_condition]
      rw [horn10_ι_eq_const']
      ext U z
      rfl
  let csq : CommSq top sq.ι p.hom H := ⟨hcomm⟩
  let L : (Δ[1] : SSet.{u}) ⊗ M ⟶ E.obj := csq.lift
  let v1 : 𝟙_ SSet.{u} ⟶ (Δ[1] : SSet.{u}) :=
    (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1
  let r : M ⟶ E.obj := (λ_ M).inv ≫ (v1 ▷ M) ≫ L
  refine ⟨r, ?_, ?_⟩
  · calc
      s ≫ r = s ≫ (λ_ M).inv ≫ (v1 ▷ M) ≫ L := rfl
      _ = (λ_ E.obj).inv ≫ (v1 ▷ E.obj) ≫ ((Δ[1] : SSet.{u}) ◁ s) ≫ L := by
        ext U z; rfl
      _ = (λ_ E.obj).inv ≫ (v1 ▷ E.obj) ≫ sq.inl ≫ sq.ι ≫ L := by
        rw [sq.inl_ι_assoc]; rfl
      _ = (λ_ E.obj).inv ≫ (v1 ▷ E.obj) ≫ top2 := by
        rw [csq.fac_left, sq.isPushout.inl_desc]
      _ = 𝟙 E.obj := by
        ext U z; rfl
  · calc
      r ≫ p.hom = (λ_ M).inv ≫ (v1 ▷ M) ≫ L ≫ p.hom := by simp only [r, Category.assoc]
      _ = (λ_ M).inv ≫ (v1 ▷ M) ≫ H := by rw [csq.fac_right]
      _ = counitMappingCylinderProj p := by
        dsimp only [H, counitMappingCylinderProj, equivEdgeEval₁, internalHomEdgeEval₁,
          internalHomEvaluationAtVertex, v1]
        ext U z
        rfl

/-- Every `LeftFibration` between quasicategories that is a bicategorical equivalence has the
right lifting property against all monomorphisms. -/
theorem leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence
    {E B : SSet.QCat.{u}} (p : E ⟶ B) [LeftFibration p.hom]
    (hp : IsBicategoricalEquivalence p) :
    (monomorphisms SSet.{u}).rlp p.hom := by
  let choices := endpointFiberObjectChoice_of_equiv hp
  have hProj : (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj p) :=
    counitMappingCylinderProj_monoRLP_of_posBoundaryLifts p choices
      (counitMappingCylinderProj_hasLiftingProperty_of_isBicategoricalEquivalence p hp)
  obtain ⟨r, hsr, hrp⟩ := leftFibration_retract_counitMappingCylinderProj p
  have hret : RetractArrow p.hom (counitMappingCylinderProj p) :=
    { i := Arrow.homMk (counitMappingCylinderSec p) (𝟙 B.obj)
        (by simpa using counitMappingCylinderSec_proj p)
      r := Arrow.homMk r (𝟙 B.obj) (by simpa using hrp)
      retract := by
        apply Arrow.hom_ext
        · exact hsr
        · exact Category.id_comp _ }
  exact (monomorphisms SSet.{u}).rlp_isStableUnderRetracts.of_retract hret hProj

end LeftFibrationTrivial

/-! ## Section 2b: Join-boundary isomorphism `Δ[0] ⋆ ∂Δ[n+1] ≅ Λ[n+2, 0]`, `underSliceMap`
trivial fibrations, and boundary extensions from initial objects -/

section PointJoinBoundaryAndInitial

/-- Normalized representable join isomorphism `Δ[0] ⋆ˢ Δ[n] ≅ Δ[n + 1]`. -/
def pointJoinStdSimplexIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≅ Δ[n + 1] :=
  simplicialJoinStdSimplexIsoNat 0 n ≪≫
    SSet.stdSimplex.mapIso (eqToIso (by congr 1; omega))

private lemma pointJoinStdSimplexIso_naturality_rightCoface (n : ℕ) (j : Fin (n + 2)) :
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ j) ≫
        (pointJoinStdSimplexIso.{u} (n + 1)).hom =
      (pointJoinStdSimplexIso.{u} n).hom ≫ SSet.stdSimplex.δ j.succ := by
  dsimp only [pointJoinStdSimplexIso, Iso.trans_hom, Functor.mapIso_hom]
  change simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
    (simplicialJoinStdSimplexIsoNat 0 (n + 1)).hom ≫ _ = _
  rw [← Category.assoc, simplicialJoinStdSimplexIsoNat_naturality_rightCoface 0 n j,
    Category.assoc, Category.assoc]
  congr 1
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  ext i
  have heq : ∀ (a b : SimplexCategory) (h : a = b) (x : Fin (a.len + 1)),
      ((eqToHom h).toOrderHom x).val = x.val := by
    rintro a _ rfl x; rfl
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.δ, SimplexCategory.mkHom, eqToIso.hom, SimplexCategory.Hom.toOrderHom_mk]
  rw [heq]
  have hlen : (⦋0 + n + 1⦌ : SimplexCategory) = ⦋n + 1⦌ := by congr 1; omega
  change (Fin.succAbove ⟨0 + 1 + j.val, _⟩ i).val =
    (Fin.succAbove j.succ ((eqToHom hlen).toOrderHom i)).val
  have hi : ((eqToHom hlen).toOrderHom i).val = i.val :=
    heq _ _ _ i
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hi] at h1 h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hi] at h1 h2; omega
  · simp

/-- The canonical map `Δ[0] ⋆ ∂Δ[n + 1] ⟶ Δ[n + 2]`. -/
def pointJoinBoundaryAmbientMap (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u}) ⟶ Δ[n + 2] :=
  simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.boundary (n + 1)).ι ≫
    (pointJoinStdSimplexIso (n + 1)).hom

private def pointJoinBoundaryCocone (n : ℕ) :
    Cocone (((boundaryMulticoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
        SSet.Subcomplex.toSSetFunctor).multispan ⋙
      singletonAugmentation.{u} ⋙
      augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})) ⋙
      forgetAugmentation.{u}) :=
  forgetAugmentation.{u}.mapCocone
    ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).mapCocone
      (singletonAugmentationBoundaryCocone.{u} (n + 1)))

private def pointJoinBoundaryIsColimit (n : ℕ) :
    IsColimit (pointJoinBoundaryCocone.{u} n) := by
  letI : PreservesColimitsOfSize.{0, 0}
      (augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))) :=
    preservesColimitsOfSize_shrink _
  letI : PreservesColimitsOfSize.{0, 0} forgetAugmentation.{u} :=
    preservesColimitsOfSize_shrink _
  exact isColimitOfPreserves forgetAugmentation.{u}
    (isColimitOfPreserves (augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})))
      (singletonAugmentationBoundaryIsColimit.{u} (n + 1)))

private lemma faceSingletonCompl_join_std (n : ℕ) (j : Fin (n + 2)) :
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.face {j}ᶜ).ι ≫
      (pointJoinStdSimplexIso (n + 1)).hom =
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.faceSingletonComplIso j).inv ≫
      (pointJoinStdSimplexIso n).hom ≫
      SSet.stdSimplex.δ j.succ := by
  have hface : (SSet.stdSimplex.face {j}ᶜ).ι =
      (SSet.stdSimplex.faceSingletonComplIso j).inv ≫ SSet.stdSimplex.δ j := by
    symm
    rw [Iso.inv_comp_eq]
    exact SSet.stdSimplex.faceSingletonComplIso_hom_ι j
  rw [hface]
  have hcomp : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
        ((SSet.stdSimplex.faceSingletonComplIso j).inv ≫ SSet.stdSimplex.δ j) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.faceSingletonComplIso j).inv ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ j) := by
    simpa only [Category.comp_id] using
      (simplicialJoinMap_comp_general (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
        (SSet.stdSimplex.faceSingletonComplIso j).inv (SSet.stdSimplex.δ j)).symm
  rw [hcomp, Category.assoc]
  congr 1
  exact pointJoinStdSimplexIso_naturality_rightCoface n j

private lemma simplicialJoinMap_id_id (X Y : SSet.{u}) :
    simplicialJoinMap (𝟙 X) (𝟙 Y) = 𝟙 (simplicialJoin X Y) := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)
  dsimp only [simplicialJoinMap, simplicialJoin]
  change forgetAugmentation.{u}.map
    (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map (𝟙 X)) (emptyAugmentation.{u}.map (𝟙 Y))) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    dayConvolutionMap_id (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)]
  exact CategoryTheory.Functor.map_id _ _

private lemma augmentedDayTensorLeft_forget_map {Y Y' : SSet.{u}} (g : Y ⟶ Y') :
    forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (singletonAugmentation.{u}.map g)) =
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g := by
  dsimp only [augmentedDayTensorLeft, simplicialJoinMap]
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma pointJoinBoundaryCocone_right_ambient (n : ℕ) (j : Fin (n + 2)) :
    (pointJoinBoundaryCocone.{u} n).ι.app (.right j) ≫ pointJoinBoundaryAmbientMap n =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.face {j}ᶜ).ι ≫
        (pointJoinStdSimplexIso (n + 1)).hom := by
  dsimp only [pointJoinBoundaryAmbientMap, pointJoinBoundaryCocone,
    singletonAugmentationBoundaryCocone, Functor.mapCocone_ι_app]
  rw [← Category.assoc]
  congr 1
  rw [augmentedDayTensorLeft_forget_map, simplicialJoinMap_comp_general, Category.comp_id]
  congr 1

private lemma pointJoinLeftInclusion_naturality {Y Y' : SSet.{u}} (g : Y ⟶ Y') :
    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) Y ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g =
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) Y' := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  dsimp only [simplicialJoinLeftInclusion, simplicialJoinMap]
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Y
  let G' := emptyAugmentation.{u}.obj Y'
  let _ := augmentedDayConvolution F G
  let _ := augmentedDayConvolution F G'
  let _ : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y)
  let _ : Unique (G'.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y')
  have hmap := CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app
    (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)
    (AugmentedSimplexCategory.inclusion.op.obj U) (Opposite.op WithInitial.star)
  have hnat := congrArg (fun φ :
      ((emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})).obj (AugmentedSimplexCategory.inclusion.op.obj U) ⊗
        G.obj (Opposite.op WithInitial.star)) ⟶
      (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G').obj
        (AugmentedSimplexCategory.inclusion.op.obj U ⊗ Opposite.op WithInitial.star) ↦
    ConcreteCategory.hom φ (_root_.id (x, (default : G.obj (Opposite.op WithInitial.star))))) hmap
  change ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)).app
        (AugmentedSimplexCategory.inclusion.op.obj U ⊗ Opposite.op WithInitial.star))
      (_root_.id (x, default)) = _
  dsimp only [F, G]
  refine hnat.trans ?_
  change (CategoryTheory.MonoidalCategory.DayConvolution.unit F G').app
      (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star)
      (_root_.id (((emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))).app
        (AugmentedSimplexCategory.inclusion.op.obj U) x), _)) = _
  congr 1

/-- The canonical isomorphism `Δ[0] ⋆ ∂Δ[n + 1] ≅ Λ[n + 2, 0]`. -/
def pointJoinBoundaryIsoHorn (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u}) ≅
      (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) := by
  let hColimB := pointJoinBoundaryIsColimit.{u} n
  let hColimH := (SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).isColimit'
  have hδ_mem : ∀ (j : Fin (n + 2)) (U : SimplexCategoryᵒᵖ) (y : (Δ[n + 1] : SSet.{u}).obj U),
      (SSet.stdSimplex.δ j.succ).app U y ∈
        (SSet.horn (n + 2) (0 : Fin (n + 3))).obj U := by
    intro j U y
    apply (SSet.mem_horn_iff_notMem_range _ 0).2
    refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
    rintro ⟨k, hk⟩
    exact Fin.succAbove_ne j.succ ((SSet.stdSimplex.objEquiv y).toOrderHom k) hk
  let toHorn : simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u}) ⟶
      (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) :=
    SSet.Subcomplex.lift (pointJoinBoundaryAmbientMap n) (by
      intro U x hx
      rcases hx with ⟨y, rfl⟩
      let _ : PreservesColimitsOfSize.{0, 0} ((evaluation SimplexCategoryᵒᵖ (Type u)).obj U) :=
        preservesColimitsOfSize_shrink _
      have hcolim_app := isColimitOfPreserves
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj U) hColimB
      obtain ⟨pt, z, rfl⟩ := Types.jointly_surjective_of_isColimit hcolim_app y
      cases pt with
      | right j =>
        have hval := congrArg (fun φ ↦ φ.app U z) (pointJoinBoundaryCocone_right_ambient n j)
        change ((pointJoinBoundaryCocone.{u} n).ι.app (.right j) ≫
            pointJoinBoundaryAmbientMap n).app U z ∈
          (SSet.horn (n + 2) (0 : Fin (n + 3))).obj U
        rw [hval, faceSingletonCompl_join_std]
        exact hδ_mem j U _
      | left a =>
        have hw := (pointJoinBoundaryCocone.{u} n).w (WalkingMultispan.Hom.fst a)
        have hcomp_w := congrArg (· ≫ pointJoinBoundaryAmbientMap n) hw
        rw [Category.assoc, pointJoinBoundaryCocone_right_ambient] at hcomp_w
        have hval := congrArg (fun φ ↦ φ.app U z) hcomp_w.symm
        change ((pointJoinBoundaryCocone.{u} n).ι.app (.left a) ≫
            pointJoinBoundaryAmbientMap n).app U z ∈ _
        rw [hval]
        change ((simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.face {a.1.1}ᶜ).ι ≫
            (pointJoinStdSimplexIso (n + 1)).hom).app U _) ∈ _
        rw [faceSingletonCompl_join_std]
        exact hδ_mem a.1.1 U _)
  let rightLeg (k : Fin (n + 2)) :
      (SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3))) : SSet.{u}) ⟶
        simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u}) :=
    (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
      (pointJoinStdSimplexIso n).inv ≫
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
        (SSet.stdSimplex.faceSingletonComplIso k).hom ≫
      (pointJoinBoundaryCocone.{u} n).ι.app (.right k)
  have hrightLeg_toHorn : ∀ k : Fin (n + 2),
      rightLeg k ≫ toHorn ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
        (SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3)))).ι := by
    intro k
    rw [SSet.Subcomplex.lift_ι]
    dsimp only [rightLeg]
    rw [Category.assoc, Category.assoc, Category.assoc,
      pointJoinBoundaryCocone_right_ambient, faceSingletonCompl_join_std]
    rw [← Category.assoc (simplicialJoinMap _ _), simplicialJoinMap_comp_general,
      Category.comp_id, Iso.hom_inv_id]
    have hid : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[n] : SSet.{u})) = 𝟙 _ :=
      simplicialJoinMap_id_id _ _
    rw [hid, Category.id_comp, Iso.inv_hom_id_assoc]
    symm
    rw [Iso.eq_inv_comp]
    exact (SSet.stdSimplex.faceSingletonComplIso_hom_ι k.succ).symm
  let fromHorn : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u}) :=
    hColimH.desc
      { pt := simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (n + 1) : SSet.{u})
        ι :=
          { app := fun
              | .right j =>
                let k : Fin (n + 2) := j.1.pred j.2
                have hk : k.succ = j.1 := Fin.succ_pred j.1 j.2
                SSet.Subcomplex.toSSetFunctor.map (eqToHom
                  (show SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 3))) =
                    SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3))) by rw [hk])) ≫
                  rightLeg k
              | .left a =>
                let k : Fin (n + 2) := a.1.1.1.pred a.1.1.2
                have hk : k.succ = a.1.1.1 := Fin.succ_pred a.1.1.1 a.1.1.2
                ((SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).multispanIndex.toLinearOrder.map
                    SSet.Subcomplex.toSSetFunctor).multispan.map (WalkingMultispan.Hom.fst a) ≫
                  SSet.Subcomplex.toSSetFunctor.map (eqToHom
                    (show SSet.stdSimplex.face ({a.1.1.1}ᶜ : Finset (Fin (n + 3))) =
                      SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3))) by rw [hk])) ≫
                  rightLeg k
            naturality := by
              intro X Y f
              rcases f with _ | a | a
              · simp
              · dsimp only [Functor.const_obj_map, Category.comp_id]; rfl
              ·
                dsimp only [Functor.const_obj_map, Category.comp_id]
                let k1 : Fin (n + 2) := a.1.1.1.pred a.1.1.2
                let k2 : Fin (n + 2) := a.1.2.1.pred a.1.2.2
                have hk1 : k1.succ = a.1.1.1 := Fin.succ_pred a.1.1.1 a.1.1.2
                have hk2 : k2.succ = a.1.2.1 := Fin.succ_pred a.1.2.1 a.1.2.2
                have hlt : k1 < k2 := by
                  have h12 : a.1.1.1 < a.1.2.1 := a.2
                  rw [← hk1, ← hk2] at h12
                  exact Fin.succ_lt_succ_iff.mp h12
                let aB : (Limits.MultispanShape.ofLinearOrder (Fin (n + 2))).L :=
                  ⟨(k1, k2), hlt⟩
                cases n with
                | zero =>
                  have hlt_val : k1.val < k2.val := hlt
                  have hk1_0 : k1 = 0 := Fin.ext (by change k1.val = 0; have := k2.isLt; omega)
                  have hk2_1 : k2 = 1 := Fin.ext (by change k2.val = 1; have := k2.isLt; omega)
                  let v0 : (SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin 3)) : SSet.{u}) ⟶
                      (Δ[0] : SSet.{u}) :=
                    SSet.stdSimplex.isTerminalObj₀.from _
                  have hleg_eq : ∀ (j : ({(0 : Fin 3)}ᶜ : Set (Fin 3)))
                      (hinc : SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin 3)) ≤
                        SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin 3))),
                      let k : Fin 2 := j.1.pred j.2
                      have hk : k.succ = j.1 := Fin.succ_pred j.1 j.2
                      SSet.Subcomplex.homOfLE hinc ≫
                        SSet.Subcomplex.toSSetFunctor.map (eqToHom
                          (show SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin 3)) =
                            SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin 3)) by rw [hk])) ≫
                        rightLeg k =
                      v0 ≫ simplicialJoinLeftInclusion (Δ[0] : SSet.{u})
                        (SSet.boundary 1 : SSet.{u}) := by
                    intro j hinc k hk
                    have hv : SSet.Subcomplex.homOfLE hinc ≫
                        SSet.Subcomplex.toSSetFunctor.map (eqToHom
                          (show SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin 3)) =
                            SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin 3)) by rw [hk])) ≫
                        (SSet.stdSimplex.faceSingletonComplIso k.succ).inv =
                      v0 ≫ SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
                      apply (cancel_mono (SSet.stdSimplex.δ k.succ)).1
                      rw [Category.assoc, Category.assoc,
                        show (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
                            SSet.stdSimplex.δ k.succ = (SSet.stdSimplex.face {k.succ}ᶜ).ι from by
                          rw [Iso.inv_comp_eq]; exact SSet.stdSimplex.faceSingletonComplIso_hom_ι _]
                      ext U x
                      apply SSet.stdSimplex.objEquiv.injective
                      ext i
                      have hx : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ∈
                          ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin 3)) :=
                        (SSet.stdSimplex.mem_face_iff _ _).mp x.2 i
                      have h1 : a.1.1.1 = 1 := by rw [← hk1, hk1_0]; rfl
                      have h2 : a.1.2.1 = 2 := by rw [← hk2, hk2_1]; rfl
                      have hval0 : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val = 0 := by
                        have hlt3 : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val < 3 :=
                          ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).isLt
                        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
                          not_or] at hx
                        have hne1 : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val ≠ 1 :=
                          fun h ↦ hx.1 (Fin.ext (by rw [h, h1]; rfl))
                        have hne2 : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val ≠ 2 :=
                          fun h ↦ hx.2 (Fin.ext (by rw [h, h2]; rfl))
                        omega
                      change ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val = _
                      rw [hval0]
                      have hδ0 : ∀ (k' : Fin 2),
                          ((SSet.stdSimplex.objEquiv (((v0 ≫
                            SSet.stdSimplex.map (standardJoinLeftOperator 0 0)) ≫
                            SSet.stdSimplex.δ k'.succ).app U x)).toOrderHom i).val = 0 := by
                        intro k'
                        fin_cases k' <;> rfl
                      exact (hδ0 k).symm
                    dsimp only [rightLeg]
                    simp only [← Category.assoc]
                    rw [Category.assoc (SSet.Subcomplex.homOfLE hinc), hv]
                    have hleft0 : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
                        (pointJoinStdSimplexIso 0).hom =
                        SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
                      dsimp only [pointJoinStdSimplexIso]
                      simpa using simplicialJoinLeftInclusion_stdSimplex 0 0
                    rw [Category.assoc, Category.assoc, Category.assoc, ← hleft0,
                      Category.assoc, Iso.hom_inv_id_assoc,
                      ← Category.assoc (simplicialJoinLeftInclusion _ _),
                      pointJoinLeftInclusion_naturality]
                    dsimp only [pointJoinBoundaryCocone, singletonAugmentationBoundaryCocone,
                      Functor.mapCocone_ι_app]
                    rw [augmentedDayTensorLeft_forget_map]
                    exact congrArg (v0 ≫ ·) (pointJoinLeftInclusion_naturality _)
                  have hface_le0 : ∀ {s t : Finset (Fin 3)}, s ⊆ t →
                      SSet.stdSimplex.face s ≤ SSet.stdSimplex.face t := by
                    intro s t hst U x hx
                    rw [SSet.stdSimplex.mem_face_iff] at hx ⊢
                    exact fun i ↦ hst (hx i)
                  have hinc2 : SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin 3)) ≤
                      SSet.stdSimplex.face ({a.1.2.1}ᶜ : Finset (Fin 3)) :=
                    hface_le0 (by intro t ht; simp_all)
                  have hinc1 : SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin 3)) ≤
                      SSet.stdSimplex.face ({a.1.1.1}ᶜ : Finset (Fin 3)) :=
                    hface_le0 (by intro t ht; simp_all)
                  exact (hleg_eq a.1.2 hinc2).trans (hleg_eq a.1.1 hinc1).symm
                | succ m =>
                  have h12 : a.1.1.1 < a.1.2.1 := a.2
                  let ePairH := SSet.stdSimplex.facePairComplIso.{u} a.1.1.1 a.1.2.1 h12
                  let ePairB := SSet.stdSimplex.facePairComplIso.{u} k1 k2 hlt
                  have hfac : ∀ (j : ({(0 : Fin (m + 4))}ᶜ : Set (Fin (m + 4))))
                      (hincH : SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin (m + 4))) ≤
                        SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin (m + 4))))
                      (hincB : SSet.stdSimplex.face ({k1, k2}ᶜ : Finset (Fin (m + 3))) ≤
                        SSet.stdSimplex.face ({j.1.pred j.2}ᶜ : Finset (Fin (m + 3)))),
                      let k : Fin (m + 3) := j.1.pred j.2
                      have hk : k.succ = j.1 := Fin.succ_pred j.1 j.2
                      SSet.Subcomplex.homOfLE hincH ≫
                        SSet.Subcomplex.toSSetFunctor.map (eqToHom
                          (show SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin (m + 4))) =
                            SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (m + 4))) by rw [hk])) ≫
                        (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
                        (pointJoinStdSimplexIso (m + 1)).inv ≫
                        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.stdSimplex.faceSingletonComplIso k).hom =
                      ePairH.inv ≫ (pointJoinStdSimplexIso m).inv ≫
                        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) ePairB.hom ≫
                        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.Subcomplex.homOfLE hincB) := by
                    intro j hincH hincB k hk
                    have : Mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (SSet.stdSimplex.face {k}ᶜ).ι ≫
                        (pointJoinStdSimplexIso (m + 2)).hom) := by
                      rw [faceSingletonCompl_join_std]
                      have : IsIso (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.stdSimplex.faceSingletonComplIso k).inv) :=
                        ordinaryJoinBifunctor_map_isIso _ _
                      infer_instance
                    apply (cancel_mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                      (SSet.stdSimplex.face {k}ᶜ).ι ≫
                      (pointJoinStdSimplexIso (m + 2)).hom)).1
                    have hlhs : (SSet.Subcomplex.homOfLE hincH ≫
                        SSet.Subcomplex.toSSetFunctor.map (eqToHom
                          (show SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin (m + 4))) =
                            SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (m + 4))) by rw [hk])) ≫
                        (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
                        (pointJoinStdSimplexIso (m + 1)).inv ≫
                        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.stdSimplex.faceSingletonComplIso k).hom) ≫
                        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.stdSimplex.face {k}ᶜ).ι ≫
                        (pointJoinStdSimplexIso (m + 2)).hom =
                        (SSet.stdSimplex.face ({a.1.1.1, a.1.2.1}ᶜ : Finset (Fin (m + 4)))).ι := by
                      have hcancel : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                            (SSet.stdSimplex.faceSingletonComplIso k).hom ≫
                          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                            (SSet.stdSimplex.faceSingletonComplIso k).inv ≫
                          (pointJoinStdSimplexIso (m + 1)).hom ≫ SSet.stdSimplex.δ k.succ =
                          (pointJoinStdSimplexIso (m + 1)).hom ≫ SSet.stdSimplex.δ k.succ := by
                        rw [← Category.assoc, simplicialJoinMap_comp_general, Category.comp_id,
                          Iso.hom_inv_id, simplicialJoinMap_id_id, Category.id_comp]
                      rw [faceSingletonCompl_join_std]
                      simp only [Category.assoc]
                      rw [hcancel, Iso.inv_hom_id_assoc]
                      rw [show (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
                          SSet.stdSimplex.δ k.succ = (SSet.stdSimplex.face {k.succ}ᶜ).ι from by
                        rw [Iso.inv_comp_eq]; exact SSet.stdSimplex.faceSingletonComplIso_hom_ι _]
                      rfl
                    rw [hlhs]
                    rw [Category.assoc, Category.assoc, Category.assoc,
                      ← Category.assoc (simplicialJoinMap _ (SSet.Subcomplex.homOfLE hincB)),
                      simplicialJoinMap_comp_general, Category.comp_id,
                      SSet.Subcomplex.homOfLE_ι hincB]
                    rw [← Category.assoc (simplicialJoinMap _ ePairB.hom),
                      simplicialJoinMap_comp_general, Category.comp_id,
                      SSet.stdSimplex.facePairComplIso_hom_ι' k1 k2 hlt]
                    have hcomp_δ : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                          (SSet.stdSimplex.δ (k2.pred (Fin.ne_zero_of_lt hlt)) ≫
                            SSet.stdSimplex.δ k1) ≫
                        (pointJoinStdSimplexIso (m + 2)).hom =
                      (pointJoinStdSimplexIso m).hom ≫
                        SSet.stdSimplex.δ (a.1.2.1.pred (Fin.ne_zero_of_lt h12)) ≫
                        SSet.stdSimplex.δ a.1.1.1 := by
                      have hsplit : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                            (SSet.stdSimplex.δ (k2.pred (Fin.ne_zero_of_lt hlt)) ≫
                              SSet.stdSimplex.δ k1) =
                          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                            (SSet.stdSimplex.δ (k2.pred (Fin.ne_zero_of_lt hlt))) ≫
                          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ k1) := by
                        simpa only [Category.comp_id] using
                          (simplicialJoinMap_comp_general (𝟙 (Δ[0] : SSet.{u}))
                            (𝟙 (Δ[0] : SSet.{u}))
                            (SSet.stdSimplex.δ (k2.pred (Fin.ne_zero_of_lt hlt)))
                            (SSet.stdSimplex.δ k1)).symm
                      rw [hsplit, Category.assoc,
                        pointJoinStdSimplexIso_naturality_rightCoface (m + 1) k1,
                        ← Category.assoc,
                        pointJoinStdSimplexIso_naturality_rightCoface m
                          (k2.pred (Fin.ne_zero_of_lt hlt)),
                        Category.assoc]
                      congr 2
                      · congr 1
                        apply Fin.ext
                        simp [← hk2]
                      · rw [hk1]
                    rw [hcomp_δ, Iso.inv_hom_id_assoc]
                    rw [← SSet.stdSimplex.facePairComplIso_hom_ι' a.1.1.1 a.1.2.1 h12,
                      Iso.inv_hom_id_assoc]
                  have hface_le : ∀ {N : ℕ} {s t : Finset (Fin (N + 1))}, s ⊆ t →
                      SSet.stdSimplex.face s ≤ SSet.stdSimplex.face t := by
                    intro N s t hst U x hx
                    rw [SSet.stdSimplex.mem_face_iff] at hx ⊢
                    exact fun i ↦ hst (hx i)
                  have h1 := congrArg (· ≫ (pointJoinBoundaryCocone.{u} (m + 1)).ι.app (.right k1))
                    (hfac a.1.1 (hface_le (by intro t ht; simp_all))
                      (hface_le (by intro t ht; simp only [Finset.mem_compl, Finset.mem_insert,
                        Finset.mem_singleton, not_or] at ht ⊢; exact ht.1)))
                  have h2 := congrArg (· ≫ (pointJoinBoundaryCocone.{u} (m + 1)).ι.app (.right k2))
                    (hfac a.1.2 (hface_le (by intro t ht; simp_all))
                      (hface_le (by intro t ht; simp only [Finset.mem_compl, Finset.mem_insert,
                        Finset.mem_singleton, not_or] at ht ⊢; exact ht.2)))
                  have hw1 := (pointJoinBoundaryCocone.{u} (m + 1)).w (WalkingMultispan.Hom.fst aB)
                  have hw2 := (pointJoinBoundaryCocone.{u} (m + 1)).w (WalkingMultispan.Hom.snd aB)
                  dsimp only [pointJoinBoundaryCocone, singletonAugmentationBoundaryCocone,
                    Functor.mapCocone_ι_app, Functor.comp_map] at hw1 hw2
                  rw [augmentedDayTensorLeft_forget_map] at hw1 hw2
                  have hw : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (((boundaryMulticoequalizerDiagram.{u} (m + 2)).multispanIndex.toLinearOrder.map
                          SSet.Subcomplex.toSSetFunctor).multispan.map (WalkingMultispan.Hom.fst aB)) ≫
                        (pointJoinBoundaryCocone.{u} (m + 1)).ι.app (.right k1) =
                      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (((boundaryMulticoequalizerDiagram.{u} (m + 2)).multispanIndex.toLinearOrder.map
                          SSet.Subcomplex.toSSetFunctor).multispan.map (WalkingMultispan.Hom.snd aB)) ≫
                        (pointJoinBoundaryCocone.{u} (m + 1)).ι.app (.right k2) :=
                    hw1.trans hw2.symm
                  dsimp only [rightLeg]
                  have hres := h2.trans ((congrArg (ePairH.inv ≫
                    (pointJoinStdSimplexIso m).inv ≫
                    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) ePairB.hom ≫ ·) hw.symm).trans h1.symm)
                  simp only [Category.assoc] at hres ⊢
                  exact hres } }
  refine
    { hom := toHorn
      inv := fromHorn
      hom_inv_id := by
        have hpt_right : ∀ k : Fin (n + 2),
            (pointJoinBoundaryCocone.{u} n).ι.app (.right k) ≫ toHorn ≫ fromHorn =
              (pointJoinBoundaryCocone.{u} n).ι.app (.right k) ≫ 𝟙 _ := by
          intro k
          have hleg_toHorn : (pointJoinBoundaryCocone.{u} n).ι.app (.right k) ≫ toHorn =
              simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                (SSet.stdSimplex.faceSingletonComplIso k).inv ≫
              (pointJoinStdSimplexIso n).hom ≫
              (SSet.stdSimplex.faceSingletonComplIso k.succ).hom ≫
              ((SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).multicofork.toLinearOrder.map
                SSet.Subcomplex.toSSetFunctor).ι.app (.right ⟨k.succ, Fin.succ_ne_zero k⟩) := by
            apply (cancel_mono (SSet.horn (n + 2) (0 : Fin (n + 3))).ι).1
            rw [Category.assoc, SSet.Subcomplex.lift_ι, pointJoinBoundaryCocone_right_ambient,
              faceSingletonCompl_join_std]
            simp only [Category.assoc]
            congr 2
          rw [← Category.assoc, hleg_toHorn, Category.assoc, Category.assoc, Category.assoc,
            hColimH.fac]
          dsimp only [rightLeg]
          have hcast : ∀ (k' : Fin (n + 2)) (hk' : k'.succ = k.succ),
              SSet.Subcomplex.toSSetFunctor.map (eqToHom
                (show SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3))) =
                  SSet.stdSimplex.face ({k'.succ}ᶜ : Finset (Fin (n + 3))) by rw [hk'])) ≫
              (SSet.stdSimplex.faceSingletonComplIso k'.succ).inv ≫
              (pointJoinStdSimplexIso n).inv ≫
              simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                (SSet.stdSimplex.faceSingletonComplIso k').hom ≫
              (pointJoinBoundaryCocone.{u} n).ι.app (.right k') =
              (SSet.stdSimplex.faceSingletonComplIso k.succ).inv ≫
              (pointJoinStdSimplexIso n).inv ≫
              simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                (SSet.stdSimplex.faceSingletonComplIso k).hom ≫
              (pointJoinBoundaryCocone.{u} n).ι.app (.right k) := by
            intro k' hk'
            obtain rfl : k' = k := Fin.succ_injective _ hk'
            exact Category.id_comp _
          change simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
              (SSet.stdSimplex.faceSingletonComplIso k).inv ≫
            (pointJoinStdSimplexIso n).hom ≫
            (SSet.stdSimplex.faceSingletonComplIso k.succ).hom ≫ _ = _
          rw [hcast ((k.succ).pred (Fin.succ_ne_zero k)) (Fin.succ_pred _ _),
            Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc (simplicialJoinMap _ _), simplicialJoinMap_comp_general,
            Category.comp_id, Iso.inv_hom_id, simplicialJoinMap_id_id, Category.id_comp,
            Category.comp_id]
        apply hColimB.hom_ext
        intro pt
        cases pt with
        | right k => exact hpt_right k
        | left a =>
          rw [← (pointJoinBoundaryCocone.{u} n).w (WalkingMultispan.Hom.fst a),
            Category.assoc, Category.assoc]
          exact congrArg (_ ≫ ·) (hpt_right a.1.1)
      inv_hom_id := by
        have hpt_horn : ∀ j : ({(0 : Fin (n + 3))}ᶜ : Set (Fin (n + 3))),
            ((SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).multicofork.toLinearOrder.map
              SSet.Subcomplex.toSSetFunctor).ι.app (.right j) ≫
              (fromHorn ≫ toHorn) ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
            ((SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).multicofork.toLinearOrder.map
              SSet.Subcomplex.toSSetFunctor).ι.app (.right j) ≫
              𝟙 _ ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι := by
          rintro ⟨j, hj⟩
          obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
          rw [← Category.assoc, ← Category.assoc, hColimH.fac, Category.assoc, Category.assoc]
          have hcast : ∀ (k' : Fin (n + 2)) (hk' : k'.succ = k.succ),
              SSet.Subcomplex.toSSetFunctor.map (eqToHom
                (show SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3))) =
                  SSet.stdSimplex.face ({k'.succ}ᶜ : Finset (Fin (n + 3))) by rw [hk'])) ≫
              rightLeg k' ≫ toHorn ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
              (SSet.stdSimplex.face ({k.succ}ᶜ : Finset (Fin (n + 3)))).ι := by
            intro k' hk'
            obtain rfl : k' = k := Fin.succ_injective _ hk'
            rw [hrightLeg_toHorn]
            exact Category.id_comp _
          exact (hcast ((k.succ).pred (Fin.succ_ne_zero k)) (Fin.succ_pred _ _)).trans
            (by simp only [Category.id_comp]; rfl)
        apply (cancel_mono (SSet.horn (n + 2) (0 : Fin (n + 3))).ι).1
        apply hColimH.hom_ext
        intro pt
        cases pt with
        | right j => exact hpt_horn j
        | left a =>
          rw [← ((SSet.horn.multicoequalizerDiagram.{u} (0 : Fin (n + 3))).multicofork.toLinearOrder.map
            SSet.Subcomplex.toSSetFunctor).w (WalkingMultispan.Hom.fst a),
            Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (_ ≫ ·) (hpt_horn a.1.1) }

@[reassoc (attr := simp)]
theorem pointJoinBoundaryIsoHorn_hom_ι (n : ℕ) :
    (pointJoinBoundaryIsoHorn.{u} n).hom ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
      pointJoinBoundaryAmbientMap n :=
  by
    dsimp only [pointJoinBoundaryIsoHorn]
    exact SSet.Subcomplex.lift_ι _ _

private lemma forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val'
    {X K Q : SSet.{u}} (ψ : simplicialJoin X K ⟶ Q) (a : X ⟶ Q)
    (h : simplicialJoinLeftInclusion X K ≫ ψ = a) :
    forgetAugmentation.{u}.map (fixedBaseDayConvolutionMapOfJoin ψ a h).1 = ψ :=
  forgetAugmentation_augmentedJoinMapOfUnderlying X K Q ψ

private lemma simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase'
    {X K Q : SSet.{u}} {a : X ⟶ Q}
    (ψ : FixedBaseDayConvolutionMapOver
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) K
      (emptyAugmentation.{u}.map a)) :
    simplicialJoinLeftInclusion X K ≫ forgetAugmentation.{u}.map ψ.1 = a := by
  let F := emptyAugmentation.{u}.obj X
  let E := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj Q
  let _ := augmentedDayConvolution F E
  let ℓFE := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F E)
  let ℓG := augmentedDayInternalHomStructure F G
  ext j x
  rcases j with ⟨j⟩
  have hstar := ConcreteCategory.congr_hom
    (congrFun (congrArg Subtype.val ψ.2) (Opposite.op (WithInitial.of j))) x
  have hlhs :
      ConcreteCategory.hom
          (((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom ((forgetAugmentation.{u}.map ψ.1).app (Opposite.op j))
          (ConcreteCategory.hom ((simplicialJoinLeftInclusion X K).app (Opposite.op j)) x) := by
    have h1 :
        ((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j)) =
          ConcreteCategory.hom
            ((ℓFE.coev_app.app (Opposite.op WithInitial.star) ≫
              (ℓFE.map ψ.1 ℓG).app (Opposite.op WithInitial.star)) ≫
                ℓG.π (Opposite.op WithInitial.star) (Opposite.op (WithInitial.of j)))
            (emptyAugmentationStarPoint K) := rfl
    rw [h1, Category.assoc, ℓFE.map_app_comp_π, ← Category.assoc, ℓFE.coev_app_π]
    let unitMap :=
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F E).app
        (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star)
    let targetMap := ψ.1.app
      (Opposite.op (WithInitial.of j) ⊗ Opposite.op WithInitial.star)
    have hcurry := ConcreteCategory.congr_hom
      (MonoidalClosed.curry_natural_right unitMap targetMap)
      (emptyAugmentationStarPoint K)
    change ConcreteCategory.hom
      (ConcreteCategory.hom
        (MonoidalClosed.curry unitMap ≫
          (ihom ((F, E).1.obj
            (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star).1)).map
              targetMap)
        (emptyAugmentationStarPoint K)) x = _
    rw [← hcurry]
    let _ : Unique (E.obj (Opposite.op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
    have hp : emptyAugmentationStarPoint K =
        (default : E.obj (Opposite.op WithInitial.star)) := Subsingleton.elim _ _
    exact congrArg
      (fun p ↦ ConcreteCategory.hom
        (ConcreteCategory.hom (MonoidalClosed.curry (unitMap ≫ targetMap)) p) x) hp
  have hrhs :
      ConcreteCategory.hom
          ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
            (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom (a.app (Opposite.op j)) x :=
    dayInternalHomStarOfMap_emptyAugmentation_apply a j x
  exact (hlhs.symm.trans hstar).trans hrhs

private lemma underSlice_transpose_precomp {Q : SSet.{u}} (z : Q _⦋0⦌)
    {K K' : SSet.{u}} (u : K ⟶ K') (f : K' ⟶ underSlice Q z) :
    forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj Q) K
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z))) (u ≫ f)).1 =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) u ≫
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv
            (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
            (emptyAugmentation.{u}.obj Q) K'
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z))) f).1 := by
  have h := congrArg forgetAugmentation.{u}.map
    (relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q)
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z)) u f)
  rw [Functor.map_comp, augmentedDayTensorLeft_forget_map] at h
  exact h

private lemma underSlice_transpose_comp_underSliceMap {E B : SSet.{u}} (p : E ⟶ B)
    (x : E _⦋0⦌) {K : SSet.{u}} (f : K ⟶ underSlice E x) :
    forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj B) K
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
          (f ≫ underSliceMap p x)).1 =
      forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv
            (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
            (emptyAugmentation.{u}.obj E) K
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) f).1 ≫ p := by
  rw [underSlice_transpose_precomp]
  have hR : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B) (underSlice E x)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
        (underSliceMap p x)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone E x).1 ≫ p := by
    unfold underSliceMap
    rw [Equiv.apply_symm_apply]
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  rw [hR, ← Category.assoc]
  congr 1
  have h1 := underSlice_transpose_precomp x f (𝟙 (underSlice E x))
  rw [Category.comp_id] at h1
  exact h1.symm

/-- For any `LeftFibration` `p : E ⟶ B` and vertex `x : E _⦋0⦌`, the induced map on
under-slices `underSliceMap p x : underSlice E x ⟶ underSlice B (p.app (op ⦋0⦌) x)` has the
right lifting property against all monomorphisms. -/
theorem underSliceMap_mem_monomorphisms_rlp_of_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (x : E _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (underSliceMap p x) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro n
  cases n with
  | zero =>
    constructor
    intro f g sq
    let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
    let aE := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
    let aB := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))
    let ψB : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B :=
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
          (Δ[0] : SSet.{u}) aB) g).1
    let bot : (Δ[1] : SSet.{u}) ⟶ B := (pointJoinStdSimplexIso 0).inv ≫ ψB
    let top : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ E :=
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm x
    have hLeft0 : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (pointJoinStdSimplexIso 0).hom =
        SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
      dsimp only [pointJoinStdSimplexIso]
      simpa using simplicialJoinLeftInclusion_stdSimplex 0 0
    have hhorn_eq : (SSet.horn.{u} 1 (0 : Fin 2)).ι =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫
          SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
      ext U y
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      have hx := (SSet.mem_horn_iff_notMem_range y.1 0).1 y.2
      rcases hx with ⟨j, hjne, hjnot⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have hne : (SSet.stdSimplex.objEquiv y.1).toOrderHom i ≠ 1 := fun heq ↦ hjnot ⟨i, heq⟩
      have hval : ((SSet.stdSimplex.objEquiv y.1).toOrderHom i).val = 0 := by
        have hlt : ((SSet.stdSimplex.objEquiv y.1).toOrderHom i).val < 2 :=
          ((SSet.stdSimplex.objEquiv y.1).toOrderHom i).isLt
        have hne' : ((SSet.stdSimplex.objEquiv y.1).toOrderHom i).val ≠ 1 := fun hv ↦
          hne (Fin.ext hv)
        omega
      exact hval.trans (by rfl)
    have hsq : CommSq top (SSet.horn.{u} 1 (0 : Fin 2)).ι p bot := by
      constructor
      dsimp only [top, bot]
      rw [hhorn_eq, Category.assoc, ← hLeft0, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      rw [simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase']
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have : HasLiftingProperty (SSet.horn.{u} 1 (0 : Fin 2)).ι p :=
      LeftFibration.hasLiftingProperty p (by decide : (0 : Fin 2) < Fin.last 1)
    let lift1 : (Δ[1] : SSet.{u}) ⟶ E := hsq.lift
    let ψE : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ E :=
      (pointJoinStdSimplexIso 0).hom ≫ lift1
    have hψE_left : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ ψE =
        SSet.yonedaEquiv.symm x := by
      dsimp only [ψE]
      rw [← Category.assoc, hLeft0]
      let hpt : (Δ[0] : SSet.{u}) ⟶ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
        SSet.Subcomplex.lift (SSet.stdSimplex.map (standardJoinLeftOperator 0 0)) (by
          rintro U _ ⟨y, rfl⟩
          apply (SSet.mem_horn_iff_notMem_range _ 0).2
          refine ⟨1, by decide, ?_⟩
          rintro ⟨i, hi⟩
          have h0 : (SSet.stdSimplex.objEquiv
              ((SSet.stdSimplex.map (standardJoinLeftOperator 0 0)).app U y)).toOrderHom i =
              (0 : Fin 2) := by
            change (standardJoinLeftOperator 0 0).toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom i) = 0
            have hzero : (SSet.stdSimplex.objEquiv y).toOrderHom i = (0 : Fin 1) :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp
                ((SSet.stdSimplex.objEquiv y).toOrderHom i).isLt))
            rw [hzero]
            rfl
          change (SSet.stdSimplex.objEquiv
              ((SSet.stdSimplex.map (standardJoinLeftOperator 0 0)).app U y)).toOrderHom i =
              (1 : Fin 2) at hi
          rw [h0] at hi
          exact absurd (congrArg Fin.val hi) (by decide))
      have hpt_ι : hpt ≫ (SSet.horn.{u} 1 (0 : Fin 2)).ι =
          SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := SSet.Subcomplex.lift_ι _ _
      rw [← hpt_ι, Category.assoc, hsq.fac_left]
      dsimp only [top]
      rw [← Category.assoc]
      have hid : hpt ≫ SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid, Category.id_comp]
    let l : (Δ[0] : SSet.{u}) ⟶ underSlice E x :=
      (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E)
        (Δ[0] : SSet.{u}) aE).symm
        (fixedBaseDayConvolutionMapOfJoin ψE (SSet.yonedaEquiv.symm x) hψE_left)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
    · apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
        (Δ[0] : SSet.{u}) aB).injective
      apply Subtype.ext
      apply augmentedMapToEmptyAugmentation_ext
      rw [underSlice_transpose_comp_underSliceMap]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
      dsimp only [ψE]
      rw [Category.assoc, hsq.fac_right]
      dsimp only [bot]
      rw [Iso.hom_inv_id_assoc]
  | succ k =>
    constructor
    intro f g sq
    let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
    let aE := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
    let aB := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))
    let ψE_bd : simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (k + 1) : SSet.{u}) ⟶ E :=
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E)
          (SSet.boundary (k + 1) : SSet.{u}) aE) f).1
    let ψB : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ⟶ B :=
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
          (Δ[k + 1] : SSet.{u}) aB) g).1
    let top : (Λ[k + 2, (0 : Fin (k + 3))] : SSet.{u}) ⟶ E :=
      (pointJoinBoundaryIsoHorn k).inv ≫ ψE_bd
    let bot : (Δ[k + 2] : SSet.{u}) ⟶ B :=
      (pointJoinStdSimplexIso (k + 1)).inv ≫ ψB
    have hsq : CommSq top (SSet.horn.{u} (k + 2) (0 : Fin (k + 3))).ι p bot := by
      constructor
      dsimp only [top, bot]
      rw [Category.assoc, Iso.inv_comp_eq]
      rw [← Category.assoc, pointJoinBoundaryIsoHorn_hom_ι]
      dsimp only [pointJoinBoundaryAmbientMap]
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      have hcomm := congrArg (fun φ : (SSet.boundary (k + 1) : SSet.{u}) ⟶
            underSlice B (p.app (op ⦋0⦌) x) ↦
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
              (SSet.boundary (k + 1) : SSet.{u}) aB) φ).1) sq.w
      rw [underSlice_transpose_comp_underSliceMap, underSlice_transpose_precomp] at hcomm
      exact hcomm
    have : HasLiftingProperty (SSet.horn.{u} (k + 2) (0 : Fin (k + 3))).ι p :=
      LeftFibration.hasLiftingProperty p (Nat.zero_lt_succ (k + 1) : (0 : Fin (k + 3)) < Fin.last (k + 2))
    let liftK : (Δ[k + 2] : SSet.{u}) ⟶ E := hsq.lift
    let ψE : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ⟶ E :=
      (pointJoinStdSimplexIso (k + 1)).hom ≫ liftK
    have hψE_bd : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.boundary (k + 1)).ι ≫ ψE =
        ψE_bd := by
      dsimp only [ψE]
      rw [← Category.assoc]
      change pointJoinBoundaryAmbientMap k ≫ liftK = ψE_bd
      rw [← pointJoinBoundaryIsoHorn_hom_ι, Category.assoc, hsq.fac_left]
      dsimp only [top]
      rw [Iso.hom_inv_id_assoc]
    have hψE_left : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ ψE =
        SSet.yonedaEquiv.symm x := by
      rw [← pointJoinLeftInclusion_naturality (SSet.boundary (k + 1)).ι, Category.assoc, hψE_bd]
      exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase' _
    let l : (Δ[k + 1] : SSet.{u}) ⟶ underSlice E x :=
      (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E)
        (Δ[k + 1] : SSet.{u}) aE).symm
        (fixedBaseDayConvolutionMapOfJoin ψE (SSet.yonedaEquiv.symm x) hψE_left)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E)
        (SSet.boundary (k + 1) : SSet.{u}) aE).injective
      apply Subtype.ext
      apply augmentedMapToEmptyAugmentation_ext
      rw [underSlice_transpose_precomp]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
      exact hψE_bd
    · apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
        (Δ[k + 1] : SSet.{u}) aB).injective
      apply Subtype.ext
      apply augmentedMapToEmptyAugmentation_ext
      rw [underSlice_transpose_comp_underSliceMap]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
      dsimp only [ψE]
      rw [Category.assoc, hsq.fac_right]
      dsimp only [bot]
      rw [Iso.hom_inv_id_assoc]

open HomotopicalAlgebra SSet.modelCategoryQuillen in
private lemma kanComplex_stdSimplex0 : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (isFibrant_iff (Δ[0] : SSet.{u})).2
  change Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma yonedaEquiv_const0 {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Q) = x := by
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [h]
  simp

private lemma isPullback_of_square_pullback {C : Type*} [Category C] [HasPullbacks C]
    {U V E B T : C} (f : U ⟶ V) (pU : U ⟶ E) (pV : V ⟶ B) (pE : E ⟶ B) (t : T ⟶ B)
    (hsq : f ≫ pV = pU ≫ pE) :
    let Z := pullback pU (pullback.fst pE t)
    let M := pullback pV t
    let toM : Z ⟶ M :=
      pullback.lift (pullback.fst pU (pullback.fst pE t) ≫ f)
        (pullback.snd pU (pullback.fst pE t) ≫ pullback.snd pE t)
        (by rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    IsPullback (pullback.fst pU (pullback.fst pE t)) toM f (pullback.fst pV t) := by
  intro Z M toM
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.fst pU (pullback.fst pE t)) toM (pullback.lift_fst _ _ _).symm)
    fun s ↦ ?_)
  have hE : (s.fst ≫ pU) ≫ pE = (s.snd ≫ pullback.snd pV t) ≫ t := by
    rw [Category.assoc, ← hsq, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
      Category.assoc]
  let sE : s.pt ⟶ pullback pE t :=
    pullback.lift (s.fst ≫ pU) (s.snd ≫ pullback.snd pV t) hE
  refine ⟨pullback.lift s.fst sE (by rw [pullback.lift_fst]), ?_, ?_, ?_⟩
  · exact pullback.lift_fst _ _ _
  · change pullback.lift s.fst sE _ ≫ toM = s.snd
    apply pullback.hom_ext
    · dsimp only [toM]
      simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst, s.condition]
    · dsimp only [toM]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  · intro m hm1 hm2
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app] at m hm1 hm2 ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hm1
    · rw [pullback.lift_snd]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, ← pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ pU) hm1
      · rw [pullback.lift_snd]
        have h2 := congrArg (· ≫ pullback.snd pV t) hm2
        dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app, toM] at h2
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc] at h2
        exact h2

private lemma isPullback_of_fiber_pullback {C : Type*} [Category C] [HasPullbacks C]
    {U E B T P : C} (pU : U ⟶ E) (pE : E ⟶ B) (t : T ⟶ B) (y : P ⟶ E) (yT : P ⟶ T)
    (hy : y ≫ pE = yT ≫ t) :
    let Eb := pullback pE t
    let Z := pullback pU (pullback.fst pE t)
    let yPt : P ⟶ Eb := pullback.lift y yT hy
    let toZ : pullback pU y ⟶ Z :=
      pullback.lift (pullback.fst pU y) (pullback.snd pU y ≫ yPt) (by
        rw [Category.assoc, pullback.lift_fst, pullback.condition])
    IsPullback (pullback.snd pU y) toZ yPt (pullback.snd pU (pullback.fst pE t)) := by
  intro Eb Z yPt toZ
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.snd pU y) toZ (pullback.lift_snd _ _ _).symm)
    fun s ↦ ?_)
  have hcond : (s.snd ≫ pullback.fst pU (pullback.fst pE t)) ≫ pU = s.fst ≫ y := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition, Category.assoc]
    exact congrArg (s.fst ≫ ·) (pullback.lift_fst y yT hy)
  let l : s.pt ⟶ pullback pU y := pullback.lift (s.snd ≫ pullback.fst pU (pullback.fst pE t)) s.fst hcond
  refine ⟨l, ?_, ?_, ?_⟩
  · exact pullback.lift_snd _ _ _
  · change l ≫ toZ = s.snd
    apply pullback.hom_ext
    · dsimp only [l, toZ]
      simp only [Category.assoc, pullback.lift_fst]
    · dsimp only [l, toZ]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, s.condition]
  · intro m hm1 hm2
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app] at m hm1 hm2 ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h := congrArg (· ≫ pullback.fst pU (pullback.fst pE t)) hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app, toZ] at h
      rw [Category.assoc, pullback.lift_fst] at h
      exact h
    · rw [pullback.lift_snd]; exact hm1

private lemma eqToHom_comp_underSliceProjection {Q : SSet.{u}} {x y : Q _⦋0⦌} (h : x = y) :
    eqToHom (by rw [h] : underSlice Q x = underSlice Q y) ≫ underSliceProjection Q y =
      underSliceProjection Q x := by
  subst h; simp

private lemma underSliceMap_comp_eqToHom_rlp {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    (x : E _⦋0⦌) {b : B _⦋0⦌} (hb : p.app (op ⦋0⦌) x = b) :
    (monomorphisms SSet.{u}).rlp
      (underSliceMap p x ≫ eqToHom (by rw [hb] : underSlice B (p.app (op ⦋0⦌) x) = underSlice B b)) := by
  subst hb
  simpa only [eqToHom_refl, Category.comp_id] using
    underSliceMap_mem_monomorphisms_rlp_of_leftFibration p x

private lemma underSliceMap_comp_eqToHom_eq {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z}
    (hfg : f ≫ g = p) (x : X _⦋0⦌) :
    underSliceMap (f ≫ g) x ≫
        eqToHom (by rw [hfg] : underSlice Z ((f ≫ g).app (op ⦋0⦌) x) =
          underSlice Z (p.app (op ⦋0⦌) x)) =
      underSliceMap p x := by
  subst hfg; simp

private lemma underSliceMap_comp_local {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) =
      underSliceMap (f ≫ g) x := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
    (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm
      ((f ≫ g).app (op ⦋0⦌) x)))).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  dsimp only [F0]
  have hL := underSlice_transpose_comp_underSliceMap g (f.app (op ⦋0⦌) x) (underSliceMap f x)
  have hL2 := underSlice_transpose_comp_underSliceMap f x (𝟙 (underSlice X x))
  rw [Category.id_comp] at hL2
  have hR := underSlice_transpose_comp_underSliceMap (f ≫ g) x (𝟙 (underSlice X x))
  rw [Category.id_comp] at hR
  exact hL.trans ((congrArg (· ≫ g) hL2).trans ((Category.assoc _ f g).trans hR.symm))

private lemma endpointVertex_comp_local {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    endpointVertex X x ≫ f = endpointVertex Y (f.app (op ⦋0⦌) x) := by
  apply SSet.yonedaEquiv.injective
  dsimp only [endpointVertex]
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_const0, yonedaEquiv_const0]

/-- **Fiberwise equivalence criterion for left fibrations**: if `p : E ⟶ B` and `q : E' ⟶ B` are
`LeftFibration`s between quasicategories and `f : E ⟶ E'` satisfies `f.hom ≫ q.hom = p.hom`, then
`f` is a bicategorical equivalence whenever the induced map on fibers over every vertex
`b : B.obj _⦋0⦌` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_fiberwise_leftFibration
    {E E' B : SSet.QCat.{u}} (p : E ⟶ B) (q : E' ⟶ B)
    [LeftFibration p.hom] [LeftFibration q.hom]
    (f : E ⟶ E') (hfq : f.hom ≫ q.hom = p.hom)
    (hfib : ∀ b : B.obj _⦋0⦌,
      haveI : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
      haveI : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b)).flip
      haveI : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b)).flip
      haveI : SSet.KanComplex (pullback p.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b))
      haveI : SSet.KanComplex (pullback q.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p.hom (endpointVertex B.obj b) ≫ f.hom)
            (pullback.snd p.hom (endpointVertex B.obj b))
            (by rw [Category.assoc, hfq, pullback.condition])) :
          (⟨pullback p.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q.hom (endpointVertex B.obj b), inferInstance⟩)) :
    IsBicategoricalEquivalence f := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory E'.obj := E'.property
  have : SSet.Quasicategory B.obj := B.property
  apply leftMappingSpaceRecognition f
  · -- Essential surjectivity on `hoFunctor`
    apply hoFunctorMap_essSurj_of_inEssentialImage
    intro e'
    let b : B.obj _⦋0⦌ := q.hom.app (op ⦋0⦌) e'
    have : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b)).flip
    have : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b)).flip
    have : SSet.KanComplex (pullback p.hom (endpointVertex B.obj b)) :=
      kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b))
    have : SSet.KanComplex (pullback q.hom (endpointVertex B.obj b)) :=
      kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b))
    let fFibHom : pullback p.hom (endpointVertex B.obj b) ⟶
        pullback q.hom (endpointVertex B.obj b) :=
      pullback.lift (pullback.fst p.hom (endpointVertex B.obj b) ≫ f.hom)
        (pullback.snd p.hom (endpointVertex B.obj b))
        (by rw [Category.assoc, hfq, pullback.condition])
    let fFib : (⟨pullback p.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback q.hom (endpointVertex B.obj b), inferInstance⟩ := ObjectProperty.homMk fFibHom
    have hfFib : IsBicategoricalEquivalence fFib := hfib b
    let choices := endpointFiberObjectChoice_of_equiv hfFib
    let yPt : (Δ[0] : SSet.{u}) ⟶ pullback q.hom (endpointVertex B.obj b) :=
      pullback.lift (SSet.yonedaEquiv.symm e') (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (yonedaEquiv_const0 b).symm)
    let yFib : (pullback q.hom (endpointVertex B.obj b)) _⦋0⦌ := SSet.yonedaEquiv yPt
    let uFib := choices.preimage yFib
    let e : E.obj _⦋0⦌ := (pullback.fst p.hom (endpointVertex B.obj b)).app (op ⦋0⦌) uFib
    have hsrc : (pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌)
        (fFib.hom.app (op ⦋0⦌) uFib) = f.hom.app (op ⦋0⦌) e := by
      change (fFibHom ≫ pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌) uFib = _
      rw [pullback.lift_fst]
      rfl
    have htgt : (pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌) yFib = e' := by
      have hfst : yPt ≫ pullback.fst q.hom (endpointVertex B.obj b) = SSet.yonedaEquiv.symm e' :=
        pullback.lift_fst _ _ _
      have h := congrArg SSet.yonedaEquiv hfst
      simpa only [yFib, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
    refine ⟨e, SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((choices.counitEdge yFib).map (pullback.fst q.hom (endpointVertex B.obj b))),
      ((choices.counitEdge_isEquivalence yFib).map _).castEndpoints hsrc.symm htgt.symm⟩
  · -- Equivalence on every `leftMappingSpace`
    intro x y
    let x' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) x
    let y' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) y
    let b₀ : B.obj _⦋0⦌ := p.hom.app (op ⦋0⦌) x
    let b₁ : B.obj _⦋0⦌ := p.hom.app (op ⦋0⦌) y
    have hb₀ : q.hom.app (op ⦋0⦌) x' = b₀ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfq (op ⦋0⦌)) x
    have hb₁ : q.hom.app (op ⦋0⦌) y' = b₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfq (op ⦋0⦌)) y
    let Eb := pullback p.hom (endpointVertex B.obj b₁)
    let E'b := pullback q.hom (endpointVertex B.obj b₁)
    have : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b₁)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b₁)).flip
    have : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b₁)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b₁)).flip
    have : SSet.KanComplex Eb :=
      kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b₁))
    have : SSet.KanComplex E'b :=
      kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b₁))
    let fFibHom : Eb ⟶ E'b :=
      pullback.lift (pullback.fst p.hom (endpointVertex B.obj b₁) ≫ f.hom)
        (pullback.snd p.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hfq, pullback.condition])
    have hfFib : IsBicategoricalEquivalence
        (ObjectProperty.homMk fFibHom :
          (⟨Eb, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E'b, inferInstance⟩) := hfib b₁
    -- Build the intermediate pullbacks `Z = pullback (underSliceProjection E x) (Eb ⟶ E)`
    -- and `Z' = pullback (underSliceProjection E' x') (E'b ⟶ E')`.
    let Z := pullback (underSliceProjection E.obj x) (pullback.fst p.hom (endpointVertex B.obj b₁))
    let Z' := pullback (underSliceProjection E'.obj x')
      (pullback.fst q.hom (endpointVertex B.obj b₁))
    have : LeftFibration (pullback.snd (underSliceProjection E.obj x)
        (pullback.fst p.hom (endpointVertex B.obj b₁))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd (underSliceProjection E'.obj x')
        (pullback.fst q.hom (endpointVertex B.obj b₁))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex Z :=
      kanComplex_of_leftFibration (pullback.snd (underSliceProjection E.obj x)
        (pullback.fst p.hom (endpointVertex B.obj b₁)))
    have : SSet.KanComplex Z' :=
      kanComplex_of_leftFibration (pullback.snd (underSliceProjection E'.obj x')
        (pullback.fst q.hom (endpointVertex B.obj b₁)))
    let fZ : Z ⟶ Z' :=
      pullback.lift
        (pullback.fst _ _ ≫ underSliceMap f.hom x)
        (pullback.snd _ _ ≫ fFibHom)
        (by
          rw [Category.assoc, underSliceMap_comp_projection, Category.assoc,
            pullback.lift_fst, ← Category.assoc, pullback.condition, Category.assoc])
    -- Compare `Z` and `Z'` to `leftMappingSpace B.obj b₀ b₁` via pullbacks of `underSliceMap`.
    have hsqB : underSliceMap p.hom x ≫ underSliceProjection B.obj b₀ =
        underSliceProjection E.obj x ≫ p.hom := underSliceMap_comp_projection p.hom x
    have hsqB' : (underSliceMap q.hom x' ≫ eqToHom (by rw [hb₀])) ≫
        underSliceProjection B.obj b₀ = underSliceProjection E'.obj x' ≫ q.hom := by
      rw [Category.assoc, eqToHom_comp_underSliceProjection hb₀, underSliceMap_comp_projection]
    have hpbZ := isPullback_of_square_pullback (underSliceMap p.hom x)
      (underSliceProjection E.obj x) (underSliceProjection B.obj b₀) p.hom
      (endpointVertex B.obj b₁) hsqB
    have hpbZ' := isPullback_of_square_pullback
      (underSliceMap q.hom x' ≫ eqToHom (by rw [hb₀]))
      (underSliceProjection E'.obj x') (underSliceProjection B.obj b₀) q.hom
      (endpointVertex B.obj b₁) hsqB'
    let toMapB : Z ⟶ leftMappingSpace B.obj b₀ b₁ :=
      pullback.lift
        (pullback.fst (underSliceProjection E.obj x) (pullback.fst p.hom (endpointVertex B.obj b₁)) ≫
          underSliceMap p.hom x)
        (pullback.snd (underSliceProjection E.obj x) (pullback.fst p.hom (endpointVertex B.obj b₁)) ≫
          pullback.snd p.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hsqB, ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    let toMapB' : Z' ⟶ leftMappingSpace B.obj b₀ b₁ :=
      pullback.lift
        (pullback.fst (underSliceProjection E'.obj x') (pullback.fst q.hom (endpointVertex B.obj b₁)) ≫
          underSliceMap q.hom x' ≫ eqToHom (by rw [hb₀]))
        (pullback.snd (underSliceProjection E'.obj x') (pullback.fst q.hom (endpointVertex B.obj b₁)) ≫
          pullback.snd q.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hsqB', ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    have htoMapB_rlp : (monomorphisms SSet.{u}).rlp toMapB :=
      (monomorphisms SSet.{u}).rlp_isStableUnderBaseChange.of_isPullback hpbZ
        (underSliceMap_mem_monomorphisms_rlp_of_leftFibration p.hom x)
    have htoMapB'_rlp : (monomorphisms SSet.{u}).rlp toMapB' := by
      exact (monomorphisms SSet.{u}).rlp_isStableUnderBaseChange.of_isPullback hpbZ'
        (underSliceMap_comp_eqToHom_rlp q.hom x' hb₀)
    have htoMapB_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk toMapB :
          (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace B.obj b₀ b₁, inferInstance⟩) :=
      monoRLP_isBicategoricalEquivalence
        (ObjectProperty.homMk toMapB :
          (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace B.obj b₀ b₁, inferInstance⟩)
        htoMapB_rlp
    have htoMapB'_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk toMapB' :
          (⟨Z', inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace B.obj b₀ b₁, inferInstance⟩) :=
      monoRLP_isBicategoricalEquivalence
        (ObjectProperty.homMk toMapB' :
          (⟨Z', inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace B.obj b₀ b₁, inferInstance⟩)
        htoMapB'_rlp
    have hfZ_tri : fZ ≫ toMapB' = toMapB := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, pullback.lift_fst, ← Category.assoc (underSliceMap f.hom x),
          underSliceMap_comp_local]
        congr 1
        exact underSliceMap_comp_eqToHom_eq hfq x
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hfZ_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk fZ :
          (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Z', inferInstance⟩) :=
      IsBicategoricalEquivalence.of_comp_right htoMapB'_eq (by
        have hcomp :
            (ObjectProperty.homMk fZ :
              (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Z', inferInstance⟩) ≫
            (ObjectProperty.homMk toMapB' :
              (⟨Z', inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨leftMappingSpace B.obj b₀ b₁, inferInstance⟩) =
            ObjectProperty.homMk toMapB := by
          ext1; exact hfZ_tri
        rw [hcomp]; exact htoMapB_eq)
    -- Identify `leftMappingSpace E x y` as the fiber of `Z ⟶ Eb` over `y`, and similarly for `Z'`.
    let yPt : (Δ[0] : SSet.{u}) ⟶ Eb :=
      pullback.lift (endpointVertex E.obj y) (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp, endpointVertex_comp_local])
    let y'Pt : (Δ[0] : SSet.{u}) ⟶ E'b :=
      pullback.lift (endpointVertex E'.obj y') (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp, endpointVertex_comp_local, hb₁])
    have hy_comm : yPt ≫ fFibHom = y'Pt := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          pullback.lift_fst, endpointVertex_comp_local]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
    have hpbM := isPullback_of_fiber_pullback (underSliceProjection E.obj x) p.hom
      (endpointVertex B.obj b₁) (endpointVertex E.obj y) (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp, endpointVertex_comp_local])
    have hpbM' := isPullback_of_fiber_pullback (underSliceProjection E'.obj x') q.hom
      (endpointVertex B.obj b₁) (endpointVertex E'.obj y') (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp, endpointVertex_comp_local, hb₁])
    let toZ : leftMappingSpace E.obj x y ⟶ Z :=
      pullback.lift (leftMappingSpaceToUnderSlice E.obj x y)
        (leftMappingSpaceToPoint E.obj x y ≫ yPt) (by
          rw [Category.assoc, pullback.lift_fst, leftMappingSpace_condition])
    let toZ' : leftMappingSpace E'.obj x' y' ⟶ Z' :=
      pullback.lift (leftMappingSpaceToUnderSlice E'.obj x' y')
        (leftMappingSpaceToPoint E'.obj x' y' ≫ y'Pt) (by
          rw [Category.assoc, pullback.lift_fst, leftMappingSpace_condition])
    have hres := isBicategoricalEquivalence_pullback_of_leftFibrations
      hpbM hpbM' (𝟙 (Δ[0] : SSet.{u})) fZ fFibHom
      (hy_comm.trans (Category.id_comp y'Pt).symm)
      (by rw [pullback.lift_snd])
      ⟨{ hom := 𝟙 _, inv := 𝟙 _,
         unit := (Bicategory.leftUnitor (𝟙 _)).symm,
         counit := Bicategory.leftUnitor (𝟙 _) }, rfl⟩
      hfZ_eq hfFib
    have hw_pb :
        (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u})) ≫
          pullback.lift (endpointVertex E'.obj y') (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp, endpointVertex_comp_local, hb₁]) =
        (toZ ≫ fZ) ≫ pullback.snd (underSliceProjection E'.obj x')
          (pullback.fst q.hom (endpointVertex B.obj b₁)) := by
      rw [Category.comp_id, Category.assoc]
      dsimp only [toZ, fZ]
      rw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, hy_comm]
      rfl
    have hmap_eq : hpbM'.lift (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u}))
        (toZ ≫ fZ) hw_pb =
        leftMappingSpaceMap f.hom x y := by
      apply hpbM'.hom_ext
      · rw [hpbM'.lift_fst, Category.comp_id]
        exact (pullback.lift_snd _ _ _).symm
      · rw [hpbM'.lift_snd]
        apply pullback.hom_ext
        · dsimp only [toZ, fZ, leftMappingSpaceMap]
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          rw [pullback.lift_fst]
        · dsimp only [toZ, fZ, leftMappingSpaceMap]
          simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
          rw [hy_comm, pullback.lift_snd_assoc]
    have hqcat_eq :
        (ObjectProperty.homMk
          (hpbM'.lift
            (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u}))
            (toZ ≫ fZ) hw_pb) :
          (⟨leftMappingSpace E.obj x y, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace E'.obj x' y', inferInstance⟩) =
        leftMappingSpaceQCatMap f x y := by
      ext1
      exact hmap_eq
    rw [← hqcat_eq]
    exact hres

/-- The `0`-th vertex of `∂Δ[k + 1]`. -/
def boundaryVertex0 (k : ℕ) : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary (k + 1) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (k + 2))))
    (by
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
      change ¬ Function.Surjective
        (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (k + 2)))).toOrderHom
      intro hsurj
      obtain ⟨i, hi⟩ := hsurj (1 : Fin (k + 2))
      fin_cases i
      change (0 : Fin (k + 2)) = 1 at hi
      have h := congrArg Fin.val hi
      simp at h)

instance boundaryVertex0_mono (k : ℕ) : Mono (boundaryVertex0.{u} k) := by
  have hfac : boundaryVertex0.{u} k ≫ (SSet.boundary (k + 1)).ι =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) := by
    rw [boundaryVertex0, SSet.Subcomplex.lift_ι]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  have : Mono (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[k + 1]) := by
    have hret : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0) = 𝟙 (Δ[0] : SSet.{u}) := by
      rw [← SSet.stdSimplex.map_comp]
      have hid : SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 ≫ SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0 =
          𝟙 ⦋0⦌ := by
        ext i; fin_cases i; rfl
      rw [hid, CategoryTheory.Functor.map_id]
    exact mono_of_mono_fac hret
  exact mono_of_mono_fac hfac

private lemma pointJoinRightInclusion_naturality' {Y Y' : SSet.{u}} (g : Y ⟶ Y') :
    g ≫ simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Y' =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Y ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
  dsimp only [simplicialJoinRightInclusion, simplicialJoinMap]
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Y
  let G' := emptyAugmentation.{u}.obj Y'
  let _ := augmentedDayConvolution F G
  let _ := augmentedDayConvolution F G'
  let _ : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal (Δ[0] : SSet.{u}))
  have hmap := CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app
    (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)
    (Opposite.op WithInitial.star) (AugmentedSimplexCategory.inclusion.op.obj U)
  have hnat := congrArg (fun φ :
      (F.obj (Opposite.op WithInitial.star) ⊗
        G.obj (AugmentedSimplexCategory.inclusion.op.obj U)) ⟶
      (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G').obj
        (Opposite.op WithInitial.star ⊗ AugmentedSimplexCategory.inclusion.op.obj U) ↦
    ConcreteCategory.hom φ (_root_.id ((default : F.obj (Opposite.op WithInitial.star)), y))) hmap
  change (CategoryTheory.MonoidalCategory.DayConvolution.unit F G').app
      (Opposite.op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj U)
      (_root_.id (default, (emptyAugmentation.map g).app
        (AugmentedSimplexCategory.inclusion.op.obj U) y)) =
    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (Opposite.op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj U) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)).app
        (Opposite.op WithInitial.star ⊗ AugmentedSimplexCategory.inclusion.op.obj U))
      (_root_.id (default, y))
  refine Eq.trans ?_ hnat.symm
  change (CategoryTheory.MonoidalCategory.DayConvolution.unit F G').app
      (Opposite.op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj U)
      (_root_.id (default, (emptyAugmentation.map g).app
        (AugmentedSimplexCategory.inclusion.op.obj U) y)) =
    (CategoryTheory.MonoidalCategory.DayConvolution.unit F G').app
      (Opposite.op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj U)
      (_root_.id (((emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))).app
        (Opposite.op WithInitial.star) default),
        (emptyAugmentation.map g).app
          (AugmentedSimplexCategory.inclusion.op.obj U) y))
  congr 1

private lemma pointJoinStdSimplexIso_const0 (k : ℕ) :
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) ≫
      (pointJoinStdSimplexIso.{u} (k + 1)).hom =
    (pointJoinStdSimplexIso.{u} 0).hom ≫ stdSimplexLeadingEdge (k + 1) := by
  induction k with
  | zero =>
    have hconst : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i; rfl
    rw [hconst]
    change simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ (1 : Fin 2)) ≫
      (pointJoinStdSimplexIso.{u} 1).hom = _
    rw [pointJoinStdSimplexIso_naturality_rightCoface 0 (1 : Fin 2)]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i <;> rfl
  | succ k ih =>
    have hconst : SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 ≫ SimplexCategory.δ (Fin.last (k + 2)) := by
      ext i; fin_cases i; rfl
    rw [hconst, SSet.stdSimplex.map_comp]
    have hsplit : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
            SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (k + 2)))) =
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (k + 2)))) := by
      simpa only [Category.comp_id] using
        (simplicialJoinMap_comp_general (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0))
          (SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (k + 2))))).symm
    rw [hsplit, Category.assoc]
    change simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)) ≫
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ (Fin.last (k + 2))) ≫
        (pointJoinStdSimplexIso (k + 2)).hom = _
    rw [pointJoinStdSimplexIso_naturality_rightCoface (k + 1) (Fin.last (k + 2)),
      ← Category.assoc, ih, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i <;> rfl

/-- **Boundary extension from an initial object**: if `u₀ : E.obj _⦋0⦌` has
`underSliceProjection E.obj u₀` a bicategorical equivalence (i.e. `u₀` is initial in `E`), then
every boundary `g : ∂Δ[k + 1] ⟶ E.obj` sending vertex `0` to `u₀` extends to
`b : Δ[k + 1] ⟶ E.obj`. -/
theorem boundaryExtension_of_initialUnderSlice
    {E : SSet.QCat.{u}} (u₀ : E.obj _⦋0⦌)
    (hInit : IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
        (⟨underSlice E.obj u₀,
          @quasicategory_of_leftFibration _ _ _
            (@underSliceProjection_leftFibration _ u₀ E.property) E.property⟩ :
          SSet.QCat.{u}) ⟶ E))
    (k : ℕ) (g : (SSet.boundary (k + 1) : SSet.{u}) ⟶ E.obj)
    (hg0 : boundaryVertex0 k ≫ g = SSet.yonedaEquiv.symm u₀) :
    ∃ b : (Δ[k + 1] : SSet.{u}) ⟶ E.obj,
      (SSet.boundary (k + 1)).ι ≫ b = g := by
  have : SSet.Quasicategory E.obj := E.property
  have : LeftFibration (underSliceProjection E.obj u₀) :=
    underSliceProjection_leftFibration E.obj u₀
  let projQ : (⟨underSlice E.obj u₀,
      @quasicategory_of_leftFibration _ _ _
        (@underSliceProjection_leftFibration _ u₀ E.property) E.property⟩ : SSet.QCat.{u}) ⟶ E :=
    ObjectProperty.homMk (underSliceProjection E.obj u₀)
  have : LeftFibration projQ.hom := underSliceProjection_leftFibration E.obj u₀
  have hRLP : (monomorphisms SSet.{u}).rlp (underSliceProjection E.obj u₀) :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence projQ hInit
  have : HasLiftingProperty (boundaryVertex0.{u} k) (underSliceProjection E.obj u₀) :=
    hRLP _ (monomorphisms.infer_property _)
  have hbase_proj : SSet.yonedaEquiv.symm (underSliceBasepoint E.obj u₀) ≫
      underSliceProjection E.obj u₀ = SSet.yonedaEquiv.symm u₀ := by
    rw [underSliceProjection_comp_eq_fixedBaseCone]
    unfold underSliceBasepoint underSliceSimplexOfCone
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (CoherentNerveMappingComparison.leftConeStdSimplexIso 0).hom ≫ SSet.const u₀) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm u₀)
    rw [Equiv.apply_symm_apply]
    have hconst : simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (CoherentNerveMappingComparison.leftConeStdSimplexIso 0).hom ≫ SSet.const u₀ =
        SSet.const u₀ := by
      ext U x; rfl
    rw [hconst, yonedaEquiv_const0]
  have hsq : CommSq (SSet.yonedaEquiv.symm (underSliceBasepoint E.obj u₀))
      (boundaryVertex0.{u} k) (underSliceProjection E.obj u₀) g :=
    ⟨hbase_proj.trans hg0.symm⟩
  let gLift : (SSet.boundary (k + 1) : SSet.{u}) ⟶ underSlice E.obj u₀ := hsq.lift
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u₀)
  let ψ : simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (k + 1) : SSet.{u}) ⟶ E.obj :=
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E.obj)
        (SSet.boundary (k + 1) : SSet.{u}) a0) gLift).1
  let hornMap : (Λ[k + 2, (0 : Fin (k + 3))] : SSet.{u}) ⟶ E.obj :=
    (pointJoinBoundaryIsoHorn k).inv ≫ ψ
  have hlead_eq : zeroIndexHornLeadingEdge (k + 1) (by omega) ≫ hornMap =
      SSet.const u₀ := by
    -- The leading edge `(0 → 1)` of `Λ[k + 2, 0]` corresponds under `pointJoinBoundaryIsoHorn`
    -- to `Δ[0] ⋆ {0} ⟶ Δ[0] ⋆ ∂Δ[k + 1]`, whose image under `ψ` is `underSliceBasepoint`.
    have hlead_join : zeroIndexHornLeadingEdge (k + 1) (by omega) ≫
        (pointJoinBoundaryIsoHorn k).inv =
        (pointJoinStdSimplexIso 0).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (boundaryVertex0 k) := by
      apply (cancel_mono ((pointJoinBoundaryIsoHorn k).hom ≫
        (SSet.horn (k + 2) (0 : Fin (k + 3))).ι)).1
      rw [Category.assoc, Iso.inv_hom_id_assoc, zeroIndexHornLeadingEdge_ι]
      rw [Category.assoc, pointJoinBoundaryIsoHorn_hom_ι]
      dsimp only [pointJoinBoundaryAmbientMap]
      rw [← Category.assoc (simplicialJoinMap _ (boundaryVertex0 k)),
        simplicialJoinMap_comp_general, Category.comp_id, boundaryVertex0,
        SSet.Subcomplex.lift_ι]
      -- Now compare `(pointJoinStdSimplexIso 0).inv ≫ (Δ[0] ⋆ vertex0) ≫ pointJoinStdSimplexIso (k+1)`
      -- with `stdSimplexLeadingEdge (k + 1)`.
      apply (cancel_epi (pointJoinStdSimplexIso 0).hom).1
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      -- Both are maps `Δ[0] ⋆ Δ[0] ⟶ Δ[k + 2]`; check on `SSet.stdSimplex.map`.
      have hv0 : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (k + 2))) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      rw [hv0]
      exact (pointJoinStdSimplexIso_const0 k).symm
    dsimp only [hornMap]
    rw [← Category.assoc, hlead_join, Category.assoc]
    have hpre := underSlice_transpose_precomp u₀ (boundaryVertex0 k) gLift
    rw [← hpre, hsq.fac_left]
    unfold underSliceBasepoint underSliceSimplexOfCone
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    rw [← Category.assoc]
    have hiso : (pointJoinStdSimplexIso 0).inv ≫
        (CoherentNerveMappingComparison.leftConeStdSimplexIso 0).hom = 𝟙 (Δ[1] : SSet.{u}) := by
      apply (cancel_epi (pointJoinStdSimplexIso 0).hom).1
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
      rfl
    rw [hiso, Category.id_comp]
  have hlead_equiv : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (zeroIndexHornLeadingEdge (k + 1) (by omega) ≫ hornMap))) := by
    rw [hlead_eq]
    have hconst_eq : SSet.yonedaEquiv (SSet.const u₀ : (Δ[1] : SSet.{u}) ⟶ E.obj) =
        (SSet.Edge.id u₀).edge := by
      change E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op u₀ =
        E.obj.map (SimplexCategory.σ 0).op u₀
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
      rw [hσ]
    rw [hconst_eq]
    have hid : SSet.Edge.mk' (SSet.Edge.id u₀).edge =
        SSet.Edge.castEndpoints (SSet.Edge.id u₀).src_eq (SSet.Edge.id u₀).tgt_eq
          (SSet.Edge.id u₀) := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.mk'_edge, SSet.Edge.castEndpoints_edge]
    rw [hid]
    exact (edgeIsEquivalence_id u₀).castEndpoints _ _
  obtain ⟨bCone, hbCone⟩ := fillPositiveZeroIndexHorn
    (hasAllSpecialLeftHornFillers_direct E.obj) (k + 1) (by omega) hornMap hlead_equiv
  let b : (Δ[k + 1] : SSet.{u}) ⟶ E.obj :=
    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫
      (pointJoinStdSimplexIso (k + 1)).hom ≫ bCone
  refine ⟨b, ?_⟩
  dsimp only [b]
  rw [← Category.assoc, pointJoinRightInclusion_naturality', Category.assoc]
  change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (SSet.boundary (k + 1) : SSet.{u}) ≫
    pointJoinBoundaryAmbientMap k ≫ bCone = g
  rw [← pointJoinBoundaryIsoHorn_hom_ι, Category.assoc, hbCone]
  dsimp only [hornMap]
  rw [Iso.hom_inv_id_assoc]
  have hproj : simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (SSet.boundary (k + 1) : SSet.{u}) ≫
      ψ = gLift ≫ underSliceProjection E.obj u₀ := by
    rw [underSliceProjection_comp_eq_fixedBaseCone]
  rw [hproj, hsq.fac_right]

end PointJoinBoundaryAndInitial

/-! ## Section 3: Reflective and coreflective adjoint existence in `SSet.QCat` -/

section BicategoryIdempotentAdjunction

private lemma strict_id_whiskerLeft {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    (𝟙 X ◁ η) = eqToHom (Category.id_comp f) ≫ η ≫ eqToHom (Category.id_comp g).symm := by
  have h := (Bicategory.leftUnitor_naturality η).symm
  rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso] at h
  simp only [eqToIso.hom] at h
  have h' := congrArg (· ≫ eqToHom (Category.id_comp g).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'.symm

private lemma strict_whiskerRight_id {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    (η ▷ 𝟙 Y) = eqToHom (Category.comp_id f) ≫ η ≫ eqToHom (Category.comp_id g).symm := by
  have h := (Bicategory.rightUnitor_naturality η).symm
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso] at h
  simp only [eqToIso.hom] at h
  have h' := congrArg (· ≫ eqToHom (Category.comp_id g).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'.symm

private lemma strict_eqToHom_whiskerRight {B : Type*} [Bicategory B]
    {X Y Z : B} {f g : X ⟶ Y} (h : f = g) (k : Y ⟶ Z) :
    eqToHom h ▷ k = eqToHom (congrArg (· ≫ k) h) := by
  subst h; simp

private lemma strict_whiskerLeft_eqToHom {B : Type*} [Bicategory B]
    {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (e : g = h) :
    f ◁ eqToHom e = eqToHom (congrArg (f ≫ ·) e) := by
  subst e; simp

private lemma strict_whiskerRight_eqToHom_right {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {X Y Z : B} {f g : X ⟶ Y} (η : f ⟶ g) {k k' : Y ⟶ Z} (h : k = k') :
    (η ▷ k') = eqToHom (congrArg (f ≫ ·) h.symm) ≫ (η ▷ k) ≫ eqToHom (congrArg (g ≫ ·) h) := by
  subst h; simp

private lemma strict_whiskerLeft_eqToHom_left {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {X Y Z : B} {f f' : X ⟶ Y} (h : f = f') {g k : Y ⟶ Z} (η : g ⟶ k) :
    (f' ◁ η) = eqToHom (congrArg (· ≫ g) h.symm) ≫ (f ◁ η) ≫ eqToHom (congrArg (· ≫ k) h) := by
  subst h; simp

private lemma strict_assoc_left {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {W X Y Z : B} {f f' : W ⟶ X} (η : f ⟶ f') (g : X ⟶ Y) (h : Y ⟶ Z) :
    (η ▷ g) ▷ h = eqToHom (Category.assoc f g h) ≫ (η ▷ (g ≫ h)) ≫
      eqToHom (Category.assoc f' g h).symm := by
  have ha := Bicategory.associator_naturality_left η g h
  rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso] at ha
  simp only [eqToIso.hom] at ha
  have h' := congrArg (· ≫ eqToHom (Category.assoc f' g h).symm) ha
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'

private lemma strict_assoc_right {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {W X Y Z : B} (f : W ⟶ X) (g : X ⟶ Y) {h h' : Y ⟶ Z} (η : h ⟶ h') :
    ((f ≫ g) ◁ η) = eqToHom (Category.assoc f g h) ≫ (f ◁ (g ◁ η)) ≫
      eqToHom (Category.assoc f g h').symm := by
  have ha := Bicategory.associator_naturality_right f g η
  rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso] at ha
  simp only [eqToIso.hom] at ha
  have h' := congrArg (· ≫ eqToHom (Category.assoc f g h').symm) ha
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'

private lemma strict_assoc_middle {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {W X Y Z : B} (f : W ⟶ X) {g g' : X ⟶ Y} (η : g ⟶ g') (h : Y ⟶ Z) :
    (f ◁ η) ▷ h = eqToHom (Category.assoc f g h) ≫ (f ◁ (η ▷ h)) ≫
      eqToHom (Category.assoc f g' h).symm := by
  have ha := Bicategory.associator_naturality_middle f η h
  rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso] at ha
  simp only [eqToIso.hom] at ha
  have h' := congrArg (· ≫ eqToHom (Category.assoc f g' h).symm) ha
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'

/-- In a strict bicategory `B`, given `L : C ⟶ D`, `i : D ⟶ C`, `η : 𝟙 C ⟶ L ≫ i`, and
`ε : i ≫ L ⟶ 𝟙 D` satisfying the right triangle identity, the left zigzag
`Bicategory.leftZigzag η ε : L ⟶ L` is idempotent. -/
private theorem leftZigzag_idempotent_of_rightTriangle
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {C D : B} {L : C ⟶ D} {i : D ⟶ C}
    (η : 𝟙 C ⟶ L ≫ i) (ε : i ≫ L ⟶ 𝟙 D)
    (hR : Bicategory.rightZigzag η ε = (Bicategory.rightUnitor i).hom ≫ (Bicategory.leftUnitor i).inv) :
    ((Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag η ε ≫ (Bicategory.rightUnitor L).hom) ≫
      ((Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag η ε ≫ (Bicategory.rightUnitor L).hom) =
      ((Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag η ε ≫ (Bicategory.rightUnitor L).hom) := by
  have hR' : (i ◁ η) ≫ eqToHom (Category.assoc i L i).symm ≫ (ε ▷ i) =
      eqToHom (by rw [Category.comp_id, Category.id_comp] : i ≫ 𝟙 C = 𝟙 D ≫ i) := by
    have h := hR
    dsimp only [Bicategory.rightZigzag] at h
    rw [bicategoricalComp] at h
    have hbic : (BicategoricalCoherence.iso (f := i ≫ L ≫ i) (g := (i ≫ L) ≫ i)).hom =
        eqToHom (Category.assoc i L i).symm := by
      have h1 : (BicategoricalCoherence.iso (f := i ≫ L ≫ i) (g := (i ≫ L) ≫ i)).hom =
          (Bicategory.associator i L i).inv := by bicategory
      rw [h1, Bicategory.Strict.associator_eqToIso]
      rfl
    rw [hbic, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso] at h
    simpa only [eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
  have hLdef : (Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag η ε ≫ (Bicategory.rightUnitor L).hom =
      eqToHom (Category.id_comp L).symm ≫ (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫
        (L ◁ ε) ≫ eqToHom (Category.comp_id L) := by
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := (L ≫ i) ≫ L) (g := L ≫ i ≫ L)).hom =
        eqToHom (Category.assoc L i L) := by
      have h1 : (BicategoricalCoherence.iso (f := (L ≫ i) ≫ L) (g := L ≫ i ≫ L)).hom =
          (Bicategory.associator L i L).hom := by bicategory
      rw [h1, Bicategory.Strict.associator_eqToIso]
      rfl
    rw [hbic, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, Category.assoc]
  rw [hLdef]
  have hstep1 :
      (L ◁ ε) ≫ eqToHom (by rw [Category.comp_id, Category.id_comp] : L ≫ 𝟙 D = 𝟙 C ≫ L) ≫
        (η ▷ L) =
      eqToHom (Category.id_comp (L ≫ i ≫ L)).symm ≫ (η ▷ (L ≫ i ≫ L)) ≫
        ((L ≫ i) ◁ (L ◁ ε)) ≫ eqToHom (congrArg ((L ≫ i) ≫ ·) (Category.comp_id L)) := by
    have hex := Bicategory.whisker_exchange η (L ◁ ε)
    rw [strict_id_whiskerLeft, strict_whiskerRight_eqToHom_right η (Category.comp_id L).symm] at hex
    simp only [Category.assoc, eqToHom_trans_assoc] at hex
    have h' := congrArg (eqToHom (Category.id_comp (L ≫ i ≫ L)).symm ≫ · ≫
      eqToHom (congrArg ((L ≫ i) ≫ ·) (Category.comp_id L))) hex
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h'
    exact h'
  have hstep2 :
      (η ▷ L) ≫ eqToHom (by rw [Category.id_comp, Category.assoc] : (L ≫ i) ≫ L = 𝟙 C ≫ (L ≫ i ≫ L)) ≫
        (η ▷ (L ≫ i ≫ L)) =
      (η ▷ L) ≫ eqToHom (by rw [Category.assoc, Category.comp_id] : (L ≫ i) ≫ L = L ≫ (i ≫ 𝟙 C) ≫ L) ≫
        (L ◁ ((i ◁ η) ▷ L)) ≫
        eqToHom (by simp only [Category.assoc] : L ≫ (i ≫ L ≫ i) ≫ L = (L ≫ i) ≫ (L ≫ i ≫ L)) := by
    have hex := Bicategory.whisker_exchange η η
    rw [strict_id_whiskerLeft, strict_whiskerRight_id] at hex
    have hη : η ≫ eqToHom (Category.id_comp (L ≫ i)).symm ≫ (η ▷ (L ≫ i)) =
        η ≫ eqToHom (Category.comp_id (L ≫ i)).symm ≫ ((L ≫ i) ◁ η) := by
      have h' := congrArg (eqToHom (Category.id_comp (𝟙 C)).symm ≫ ·) hex
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h'
      exact h'
    have hηL := congrArg (· ▷ L) hη
    simp only [Bicategory.comp_whiskerRight] at hηL
    rw [strict_assoc_left, strict_assoc_right] at hηL
    simp only [Bicategory.comp_whiskerRight, strict_eqToHom_whiskerRight] at hηL
    rw [strict_assoc_middle, strict_whiskerRight_eqToHom_right η (Category.assoc L i L).symm] at hηL
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hηL
    have h' := congrArg (· ≫ eqToHom (by simp only [Category.assoc] :
      ((L ≫ i) ≫ L ≫ i) ≫ L = (L ≫ i) ≫ L ≫ i ≫ L)) hηL
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
    exact h'
  have hstep3 :
      ((L ≫ i) ◁ (L ◁ ε)) ≫
        eqToHom (by rw [Category.comp_id, Category.assoc] : (L ≫ i) ≫ (L ≫ 𝟙 D) = L ≫ i ≫ L) ≫
        (L ◁ ε) =
      eqToHom (by simp only [Category.assoc] : (L ≫ i) ≫ L ≫ i ≫ L = L ≫ ((i ≫ L) ≫ i) ≫ L) ≫
        (L ◁ ((ε ▷ i) ▷ L)) ≫
        eqToHom (by rw [Category.id_comp] : L ≫ (𝟙 D ≫ i) ≫ L = L ≫ i ≫ L) ≫
        (L ◁ ε) := by
    have hex := Bicategory.whisker_exchange ε ε
    rw [strict_id_whiskerLeft, strict_whiskerRight_id] at hex
    have hε : ((i ≫ L) ◁ ε) ≫ eqToHom (Category.comp_id (i ≫ L)) ≫ ε =
        (ε ▷ (i ≫ L)) ≫ eqToHom (Category.id_comp (i ≫ L)) ≫ ε := by
      have h' := congrArg (· ≫ eqToHom (Category.comp_id (𝟙 D))) hex
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      exact h'
    have hLε := congrArg (L ◁ ·) hε
    simp only [Bicategory.whiskerLeft_comp, strict_whiskerLeft_eqToHom] at hLε
    have hass1 : (L ◁ ((i ≫ L) ◁ ε)) =
        eqToHom (Category.assoc L (i ≫ L) (i ≫ L)).symm ≫ ((L ≫ i ≫ L) ◁ ε) ≫
          eqToHom (Category.assoc L (i ≫ L) (𝟙 D)) := by
      have h := (strict_assoc_right L (i ≫ L) ε).symm
      have h' := congrArg (eqToHom (Category.assoc L (i ≫ L) (i ≫ L)).symm ≫ · ≫
        eqToHom (Category.assoc L (i ≫ L) (𝟙 D))) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    have hass1b : ((L ≫ i) ◁ (L ◁ ε)) =
        eqToHom (Category.assoc (L ≫ i) L (i ≫ L)).symm ≫ (((L ≫ i) ≫ L) ◁ ε) ≫
          eqToHom (Category.assoc (L ≫ i) L (𝟙 D)) := by
      have h := (strict_assoc_right (L ≫ i) L ε).symm
      have h' := congrArg (eqToHom (Category.assoc (L ≫ i) L (i ≫ L)).symm ≫ · ≫
        eqToHom (Category.assoc (L ≫ i) L (𝟙 D))) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    have hass2 : (ε ▷ (i ≫ L)) =
        eqToHom (Category.assoc (i ≫ L) i L).symm ≫ ((ε ▷ i) ▷ L) ≫
          eqToHom (Category.assoc (𝟙 D) i L) := by
      have h := (strict_assoc_left ε i L).symm
      have h' := congrArg (eqToHom (Category.assoc (i ≫ L) i L).symm ≫ · ≫
        eqToHom (Category.assoc (𝟙 D) i L)) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    rw [hass1, hass2] at hLε
    simp only [Bicategory.whiskerLeft_comp, strict_whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans_assoc] at hLε
    rw [hass1b, strict_whiskerLeft_eqToHom_left (Category.assoc L i L).symm ε]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h' := congrArg (eqToHom (by simp only [Category.assoc] :
      (L ≫ i) ≫ L ≫ i ≫ L = L ≫ (i ≫ L) ≫ i ≫ L) ≫ ·) hLε
    simp only [eqToHom_trans_assoc] at h'
    exact h'
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hmid :
      (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫ (L ◁ ε) ≫
        eqToHom (by rw [Category.comp_id, Category.id_comp] : L ≫ 𝟙 D = 𝟙 C ≫ L) ≫
        (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫ (L ◁ ε) =
      (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫ (L ◁ ε) := by
    calc
      (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫
          (L ◁ ε) ≫ eqToHom (by rw [Category.comp_id, Category.id_comp] : L ≫ 𝟙 D = 𝟙 C ≫ L) ≫
            (η ▷ L) ≫
          eqToHom (Category.assoc L i L) ≫ (L ◁ ε)
        = (η ▷ L) ≫ eqToHom (by rw [Category.id_comp, Category.assoc] : (L ≫ i) ≫ L = 𝟙 C ≫ (L ≫ i ≫ L)) ≫
            (η ▷ (L ≫ i ≫ L)) ≫
            ((L ≫ i) ◁ (L ◁ ε)) ≫
            eqToHom (by rw [Category.comp_id, Category.assoc] : (L ≫ i) ≫ (L ≫ 𝟙 D) = L ≫ i ≫ L) ≫
            (L ◁ ε) := by
          rw [← Category.assoc (L ◁ ε), ← Category.assoc ((L ◁ ε) ≫ _), Category.assoc (L ◁ ε), hstep1]
          simp only [Category.assoc, eqToHom_trans_assoc]
      _ = (η ▷ L) ≫ eqToHom (by rw [Category.assoc, Category.comp_id] : (L ≫ i) ≫ L = L ≫ (i ≫ 𝟙 C) ≫ L) ≫
            (L ◁ ((i ◁ η) ▷ L)) ≫
            eqToHom (by simp only [Category.assoc] : L ≫ (i ≫ L ≫ i) ≫ L = L ≫ ((i ≫ L) ≫ i) ≫ L) ≫
            (L ◁ ((ε ▷ i) ▷ L)) ≫
            eqToHom (by rw [Category.id_comp] : L ≫ (𝟙 D ≫ i) ≫ L = L ≫ i ≫ L) ≫
            (L ◁ ε) := by
          rw [← Category.assoc (η ▷ L), ← Category.assoc ((η ▷ L) ≫ _), Category.assoc (η ▷ L), hstep2]
          simp only [Category.assoc]
          rw [hstep3]
          simp only [eqToHom_trans_assoc]
      _ = (η ▷ L) ≫ eqToHom (by rw [Category.assoc, Category.comp_id] : (L ≫ i) ≫ L = L ≫ (i ≫ 𝟙 C) ≫ L) ≫
            (L ◁ (((i ◁ η) ≫ eqToHom (Category.assoc i L i).symm ≫ (ε ▷ i)) ▷ L)) ≫
            eqToHom (by rw [Category.id_comp] : L ≫ (𝟙 D ≫ i) ≫ L = L ≫ i ≫ L) ≫
            (L ◁ ε) := by
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
            strict_eqToHom_whiskerRight, strict_whiskerLeft_eqToHom, Category.assoc]
      _ = (η ▷ L) ≫ eqToHom (Category.assoc L i L) ≫ (L ◁ ε) := by
          rw [hR']
          simp only [strict_eqToHom_whiskerRight, strict_whiskerLeft_eqToHom, eqToHom_trans_assoc]
  have hres := congrArg (eqToHom (Category.id_comp L).symm ≫ · ≫ eqToHom (Category.comp_id L)) hmid
  simpa only [Category.assoc] using hres

/-- **Bicategorical adjunction upgrade (left adjoint)**: in a strict bicategory, if `η : 𝟙 C ⟶ L ≫ i`
and `ε : i ≫ L ⟶ 𝟙 D` satisfy the right triangle identity and the left zigzag is an isomorphism,
then `L ⊣ i`. -/
def adjunction_of_rightTriangle_and_isIso_leftZigzag
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {C D : B} {L : C ⟶ D} {i : D ⟶ C}
    (η : 𝟙 C ⟶ L ≫ i) (ε : i ≫ L ⟶ 𝟙 D)
    (hR : Bicategory.rightZigzag η ε = (Bicategory.rightUnitor i).hom ≫ (Bicategory.leftUnitor i).inv)
    (hIso : IsIso (Bicategory.leftZigzag η ε)) :
    Bicategory.Adjunction L i where
  unit := η
  counit := ε
  left_triangle := by
    let φ : L ⟶ L := (Bicategory.leftUnitor L).inv ≫ Bicategory.leftZigzag η ε ≫ (Bicategory.rightUnitor L).hom
    have hidem : φ ≫ φ = φ := leftZigzag_idempotent_of_rightTriangle η ε hR
    have : IsIso φ := inferInstance
    have hφ : φ = 𝟙 L := by
      have := congrArg (inv φ ≫ ·) hidem
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id] using this
    have h1 := congrArg ((Bicategory.leftUnitor L).hom ≫ · ≫ (Bicategory.rightUnitor L).inv) hφ
    simpa only [φ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp] using h1
  right_triangle := hR

/-- Dual: in a strict bicategory `B`, given `i : D ⟶ C`, `R : C ⟶ D`, `η : 𝟙 D ⟶ i ≫ R`, and
`ε : R ≫ i ⟶ 𝟙 C` satisfying the left triangle identity, the right zigzag
`Bicategory.rightZigzag η ε : R ⟶ R` is idempotent. -/
private theorem rightZigzag_idempotent_of_leftTriangle
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {C D : B} {i : D ⟶ C} {R : C ⟶ D}
    (η : 𝟙 D ⟶ i ≫ R) (ε : R ≫ i ⟶ 𝟙 C)
    (hL : Bicategory.leftZigzag η ε = (Bicategory.leftUnitor i).hom ≫ (Bicategory.rightUnitor i).inv) :
    ((Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag η ε ≫ (Bicategory.leftUnitor R).hom) ≫
      ((Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag η ε ≫ (Bicategory.leftUnitor R).hom) =
      ((Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag η ε ≫ (Bicategory.leftUnitor R).hom) := by
  have hL' : (η ▷ i) ≫ eqToHom (Category.assoc i R i) ≫ (i ◁ ε) =
      eqToHom (by rw [Category.id_comp, Category.comp_id] : 𝟙 D ≫ i = i ≫ 𝟙 C) := by
    have h := hL
    dsimp only [Bicategory.leftZigzag] at h
    rw [bicategoricalComp] at h
    have hbic : (BicategoricalCoherence.iso (f := (i ≫ R) ≫ i) (g := i ≫ R ≫ i)).hom =
        eqToHom (Category.assoc i R i) := by
      have h1 : (BicategoricalCoherence.iso (f := (i ≫ R) ≫ i) (g := i ≫ R ≫ i)).hom =
          (Bicategory.associator i R i).hom := by bicategory
      rw [h1, Bicategory.Strict.associator_eqToIso]
      rfl
    rw [hbic, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso] at h
    simpa only [eqToIso.hom, eqToIso.inv, eqToHom_trans, Category.assoc] using h
  have hRdef : (Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag η ε ≫ (Bicategory.leftUnitor R).hom =
      eqToHom (Category.comp_id R).symm ≫ (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫
        (ε ▷ R) ≫ eqToHom (Category.id_comp R) := by
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := R ≫ i ≫ R) (g := (R ≫ i) ≫ R)).hom =
        eqToHom (Category.assoc R i R).symm := by
      have h1 : (BicategoricalCoherence.iso (f := R ≫ i ≫ R) (g := (R ≫ i) ≫ R)).hom =
          (Bicategory.associator R i R).inv := by bicategory
      rw [h1, Bicategory.Strict.associator_eqToIso]
      rfl
    rw [hbic, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, Category.assoc]
  rw [hRdef]
  have hstep1 :
      (ε ▷ R) ≫ eqToHom (by rw [Category.id_comp, Category.comp_id] : 𝟙 C ≫ R = R ≫ 𝟙 D) ≫
        (R ◁ η) =
      eqToHom (Category.comp_id ((R ≫ i) ≫ R)).symm ≫ (((R ≫ i) ≫ R) ◁ η) ≫
        ((ε ▷ R) ▷ (i ≫ R)) ≫ eqToHom (congrArg (· ≫ (i ≫ R)) (Category.id_comp R)) := by
    have hex := (Bicategory.whisker_exchange (ε ▷ R) η).symm
    rw [strict_whiskerRight_id, strict_whiskerLeft_eqToHom_left (Category.id_comp R).symm η] at hex
    simp only [Category.assoc, eqToHom_trans_assoc] at hex
    have h' := congrArg (eqToHom (Category.comp_id ((R ≫ i) ≫ R)).symm ≫ · ≫
      eqToHom (congrArg (· ≫ (i ≫ R)) (Category.id_comp R))) hex
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h'
    exact h'
  have hstep2 :
      (R ◁ η) ≫ eqToHom (by rw [Category.comp_id, Category.assoc] : R ≫ (i ≫ R) = ((R ≫ i) ≫ R) ≫ 𝟙 D) ≫
        (((R ≫ i) ≫ R) ◁ η) =
      (R ◁ η) ≫ eqToHom (by simp only [Category.assoc, Category.id_comp] : R ≫ (i ≫ R) = (R ≫ (𝟙 D ≫ i)) ≫ R) ≫
        ((R ◁ (η ▷ i)) ▷ R) ≫
        eqToHom (by simp only [Category.assoc] : (R ≫ (i ≫ R) ≫ i) ≫ R = ((R ≫ i) ≫ R) ≫ (i ≫ R)) := by
    have hex := Bicategory.whisker_exchange η η
    rw [strict_id_whiskerLeft, strict_whiskerRight_id] at hex
    have hη : η ≫ eqToHom (Category.comp_id (i ≫ R)).symm ≫ ((i ≫ R) ◁ η) =
        η ≫ eqToHom (Category.id_comp (i ≫ R)).symm ≫ (η ▷ (i ≫ R)) := by
      have h' := congrArg (eqToHom (Category.id_comp (𝟙 D)).symm ≫ ·) hex.symm
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h'
      exact h'
    have hRη := congrArg (R ◁ ·) hη
    simp only [Bicategory.whiskerLeft_comp, strict_whiskerLeft_eqToHom] at hRη
    have hass1 : (R ◁ ((i ≫ R) ◁ η)) =
        eqToHom (Category.assoc R (i ≫ R) (𝟙 D)).symm ≫ ((R ≫ i ≫ R) ◁ η) ≫
          eqToHom (Category.assoc R (i ≫ R) (i ≫ R)) := by
      have h := (strict_assoc_right R (i ≫ R) η).symm
      have h' := congrArg (eqToHom (Category.assoc R (i ≫ R) (𝟙 D)).symm ≫ · ≫
        eqToHom (Category.assoc R (i ≫ R) (i ≫ R))) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    have hass2 : (η ▷ (i ≫ R)) =
        eqToHom (Category.assoc (𝟙 D) i R).symm ≫ ((η ▷ i) ▷ R) ≫
          eqToHom (Category.assoc (i ≫ R) i R) := by
      have h := (strict_assoc_left η i R).symm
      have h' := congrArg (eqToHom (Category.assoc (𝟙 D) i R).symm ≫ · ≫
        eqToHom (Category.assoc (i ≫ R) i R)) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    have hass3 : (R ◁ ((η ▷ i) ▷ R)) =
        eqToHom (Category.assoc R (𝟙 D ≫ i) R).symm ≫ ((R ◁ (η ▷ i)) ▷ R) ≫
          eqToHom (Category.assoc R ((i ≫ R) ≫ i) R) := by
      have h := (strict_assoc_middle R (η ▷ i) R).symm
      have h' := congrArg (eqToHom (Category.assoc R (𝟙 D ≫ i) R).symm ≫ · ≫
        eqToHom (Category.assoc R ((i ≫ R) ≫ i) R)) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    rw [hass1, hass2] at hRη
    simp only [Bicategory.whiskerLeft_comp, strict_whiskerLeft_eqToHom] at hRη
    rw [hass3, strict_whiskerLeft_eqToHom_left (Category.assoc R i R) η] at hRη
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hRη
    have h' := congrArg (· ≫ eqToHom (by simp only [Category.assoc] :
      R ≫ (i ≫ R) ≫ i ≫ R = ((R ≫ i) ≫ R) ≫ i ≫ R)) hRη
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
    exact h'
  have hstep3 :
      ((ε ▷ R) ▷ (i ≫ R)) ≫
        eqToHom (by rw [Category.id_comp, Category.assoc] : (𝟙 C ≫ R) ≫ (i ≫ R) = (R ≫ i) ≫ R) ≫
        (ε ▷ R) =
      eqToHom (by simp only [Category.assoc] : ((R ≫ i) ≫ R) ≫ (i ≫ R) = (R ≫ (i ≫ R ≫ i)) ≫ R) ≫
        ((R ◁ (i ◁ ε)) ▷ R) ≫
        eqToHom (by rw [Category.comp_id] : (R ≫ (i ≫ 𝟙 C)) ≫ R = (R ≫ i) ≫ R) ≫
        (ε ▷ R) := by
    have hex := Bicategory.whisker_exchange ε ε
    rw [strict_id_whiskerLeft, strict_whiskerRight_id] at hex
    have hε : (ε ▷ (R ≫ i)) ≫ eqToHom (Category.id_comp (R ≫ i)) ≫ ε =
        ((R ≫ i) ◁ ε) ≫ eqToHom (Category.comp_id (R ≫ i)) ≫ ε := by
      have h' := congrArg (· ≫ eqToHom (Category.comp_id (𝟙 C))) hex.symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      exact h'
    have hεR := congrArg (· ▷ R) hε
    simp only [Bicategory.comp_whiskerRight, strict_eqToHom_whiskerRight] at hεR
    rw [strict_assoc_left, strict_assoc_right] at hεR
    simp only [Bicategory.comp_whiskerRight, strict_eqToHom_whiskerRight] at hεR
    have hass1b : ((ε ▷ R) ▷ (i ≫ R)) =
        eqToHom (Category.assoc (R ≫ i) R (i ≫ R)) ≫ (ε ▷ (R ≫ (i ≫ R))) ≫
          eqToHom (Category.assoc (𝟙 C) R (i ≫ R)).symm :=
      strict_assoc_left ε R (i ≫ R)
    rw [hass1b, strict_whiskerRight_eqToHom_right ε (Category.assoc R i R)]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h' := congrArg (eqToHom (by simp only [Category.assoc] :
      ((R ≫ i) ≫ R) ≫ i ≫ R = ((R ≫ i) ≫ R ≫ i) ≫ R) ≫ ·) hεR
    simp only [Category.assoc, eqToHom_trans_assoc] at h'
    exact h'
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hmid :
      (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫ (ε ▷ R) ≫
        eqToHom (by rw [Category.id_comp, Category.comp_id] : 𝟙 C ≫ R = R ≫ 𝟙 D) ≫
        (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫ (ε ▷ R) =
      (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫ (ε ▷ R) := by
    calc
      (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫
          (ε ▷ R) ≫ eqToHom (by rw [Category.id_comp, Category.comp_id] : 𝟙 C ≫ R = R ≫ 𝟙 D) ≫
            (R ◁ η) ≫
          eqToHom (Category.assoc R i R).symm ≫ (ε ▷ R)
        = (R ◁ η) ≫ eqToHom (by rw [Category.comp_id, Category.assoc] : R ≫ (i ≫ R) = ((R ≫ i) ≫ R) ≫ 𝟙 D) ≫
            (((R ≫ i) ≫ R) ◁ η) ≫
            ((ε ▷ R) ▷ (i ≫ R)) ≫
            eqToHom (by rw [Category.id_comp, Category.assoc] : (𝟙 C ≫ R) ≫ (i ≫ R) = (R ≫ i) ≫ R) ≫
            (ε ▷ R) := by
          rw [← Category.assoc (ε ▷ R), ← Category.assoc ((ε ▷ R) ≫ _), Category.assoc (ε ▷ R), hstep1]
          simp only [Category.assoc, eqToHom_trans_assoc]
      _ = (R ◁ η) ≫ eqToHom (by simp only [Category.assoc, Category.id_comp] : R ≫ (i ≫ R) = (R ≫ (𝟙 D ≫ i)) ≫ R) ≫
            ((R ◁ (η ▷ i)) ▷ R) ≫
            eqToHom (by simp only [Category.assoc] : (R ≫ (i ≫ R) ≫ i) ≫ R = (R ≫ (i ≫ R ≫ i)) ≫ R) ≫
            ((R ◁ (i ◁ ε)) ▷ R) ≫
            eqToHom (by rw [Category.comp_id] : (R ≫ (i ≫ 𝟙 C)) ≫ R = (R ≫ i) ≫ R) ≫
            (ε ▷ R) := by
          rw [← Category.assoc (R ◁ η), ← Category.assoc ((R ◁ η) ≫ _), Category.assoc (R ◁ η), hstep2]
          simp only [Category.assoc]
          rw [hstep3]
          simp only [eqToHom_trans_assoc]
      _ = (R ◁ η) ≫ eqToHom (by simp only [Category.assoc, Category.id_comp] : R ≫ (i ≫ R) = (R ≫ (𝟙 D ≫ i)) ≫ R) ≫
            ((R ◁ ((η ▷ i) ≫ eqToHom (Category.assoc i R i) ≫ (i ◁ ε))) ▷ R) ≫
            eqToHom (by rw [Category.comp_id] : (R ≫ (i ≫ 𝟙 C)) ≫ R = (R ≫ i) ≫ R) ≫
            (ε ▷ R) := by
          simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
            strict_whiskerLeft_eqToHom, strict_eqToHom_whiskerRight, Category.assoc]
      _ = (R ◁ η) ≫ eqToHom (Category.assoc R i R).symm ≫ (ε ▷ R) := by
          rw [hL']
          simp only [strict_whiskerLeft_eqToHom, strict_eqToHom_whiskerRight, eqToHom_trans_assoc]
  have hres := congrArg (eqToHom (Category.comp_id R).symm ≫ · ≫ eqToHom (Category.id_comp R)) hmid
  simpa only [Category.assoc] using hres

/-- **Bicategorical adjunction upgrade (right adjoint)**: in a strict bicategory, if
`η : 𝟙 D ⟶ i ≫ R` and `ε : R ≫ i ⟶ 𝟙 C` satisfy the left triangle identity and the right
zigzag is an isomorphism, then `i ⊣ R`. -/
def adjunction_of_leftTriangle_and_isIso_rightZigzag
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {C D : B} {i : D ⟶ C} {R : C ⟶ D}
    (η : 𝟙 D ⟶ i ≫ R) (ε : R ≫ i ⟶ 𝟙 C)
    (hL : Bicategory.leftZigzag η ε = (Bicategory.leftUnitor i).hom ≫ (Bicategory.rightUnitor i).inv)
    (hIso : IsIso (Bicategory.rightZigzag η ε)) :
    Bicategory.Adjunction i R where
  unit := η
  counit := ε
  left_triangle := hL
  right_triangle := by
    let ψ : R ⟶ R := (Bicategory.rightUnitor R).inv ≫ Bicategory.rightZigzag η ε ≫ (Bicategory.leftUnitor R).hom
    have hidem : ψ ≫ ψ = ψ := rightZigzag_idempotent_of_leftTriangle η ε hL
    have : IsIso ψ := inferInstance
    have hψ : ψ = 𝟙 R := by
      have := congrArg (inv ψ ≫ ·) hidem
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id] using this
    have h1 := congrArg ((Bicategory.rightUnitor R).hom ≫ · ≫ (Bicategory.leftUnitor R).inv) hψ
    simpa only [ψ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp] using h1

end BicategoryIdempotentAdjunction

/-! ## Section 3b: Reflection-edge trivial fibration and reflective/coreflective adjoints -/

section ReflectionEdgeTrivialFibration

/-- The full sub-quasicategory of `underSlice C.obj x` spanned by edges `x ⟶ y` with `P y`. -/
def underSliceRestricted (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) (x : C.obj _⦋0⦌) :
    SSet.QCat.{u} :=
  letI : SSet.Quasicategory C.obj := C.property
  letI : SSet.Quasicategory (underSlice C.obj x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection C.obj x)
  fullSubQCat ⟨underSlice C.obj x, inferInstance⟩
    (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))

/-- The vertex of `underSlice Q x` corresponding to an edge `e : SSet.Edge x y`. -/
def underSliceVertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : SSet.Edge x y) :
    (underSlice Q x) _⦋0⦌ :=
  SSet.yonedaEquiv
    ((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q)
      (Δ[0] : SSet.{u})
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).symm
      (fixedBaseDayConvolutionMapOfJoin
        ((pointJoinStdSimplexIso 0).hom ≫ SSet.yonedaEquiv.symm e.edge)
        (SSet.yonedaEquiv.symm x)
        (by
          rw [← Category.assoc]
          have hLeft0 : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              (pointJoinStdSimplexIso 0).hom =
              SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
            dsimp only [pointJoinStdSimplexIso]
            simpa using simplicialJoinLeftInclusion_stdSimplex 0 0
          rw [hLeft0]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hδ1 : standardJoinLeftOperator 0 0 = SimplexCategory.δ (1 : Fin 2) := by
            ext i; fin_cases i; rfl
          rw [hδ1]
          change Q.δ (1 : Fin 2) e.edge = x
          exact e.src_eq)))

lemma underSliceProjection_underSliceVertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (e : SSet.Edge x y) :
    (underSliceProjection Q x).app (op ⦋0⦌) (underSliceVertexOfEdge e) = y := by
  have h := congrArg SSet.yonedaEquiv
    (underSliceProjection_comp_eq_fixedBaseCone Q x (Δ[0] : SSet.{u})
      (SSet.yonedaEquiv.symm (underSliceVertexOfEdge e)))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [h]
  unfold underSliceVertexOfEdge
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
  rw [← Category.assoc]
  have hRight0 : simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (pointJoinStdSimplexIso 0).hom =
      SSet.stdSimplex.map (standardJoinRightOperator 0 0) := by
    dsimp only [pointJoinStdSimplexIso]
    simpa using simplicialJoinRightInclusion_stdSimplex 0 0
  rw [hRight0, SSet.yonedaEquiv_comp]
  have hδ0 : standardJoinRightOperator 0 0 = SimplexCategory.δ (0 : Fin 2) := by
    ext i; fin_cases i; rfl
  rw [hδ0]
  change Q.δ (0 : Fin 2) e.edge = y
  exact e.tgt_eq

/-- The vertex of `underSliceRestricted C P x` corresponding to an edge `e : SSet.Edge x y`
with `P y`. -/
def underSliceRestrictedVertexOfEdge (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) (hy : P y) :
    (underSliceRestricted C P x).obj _⦋0⦌ :=
  ⟨underSliceVertexOfEdge e,
    (mem_fullSubcomplexOnVertices_zero_iff (underSlice C.obj x) _ _).2
      (by rw [underSliceProjection_underSliceVertexOfEdge]; exact hy)⟩

/-- An edge `e : x ⟶ y` in `C` is a **`P`-reflection arrow** if `P y` and the corresponding
vertex of `underSliceRestricted C P x` is initial in `underSliceRestricted C P x`. -/
def IsReflectionArrow (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) : Prop :=
  ∃ hy : P y,
    let E := underSliceRestricted C P x
    let u₀ : E.obj _⦋0⦌ := underSliceRestrictedVertexOfEdge C P e hy
    haveI : SSet.Quasicategory (underSlice E.obj u₀) :=
      @quasicategory_of_leftFibration _ _ _
        (@underSliceProjection_leftFibration _ u₀ E.property) E.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
        (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E)

lemma IsReflectionArrow.castEndpoints {C : SSet.QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    {x₀ x₁ y₀ y₁ : C.obj _⦋0⦌} (h₀ : x₀ = y₀) (h₁ : x₁ = y₁)
    {e : SSet.Edge y₀ y₁} (he : IsReflectionArrow C P e) :
    IsReflectionArrow C P (SSet.Edge.castEndpoints h₀ h₁ e) := by
  subst h₀; subst h₁; exact he

/-- Vertex predicate on `(ihom Δ[1]).obj C.obj` picking out `P`-reflection edges. -/
def IsReflectionEdge (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C.obj) _⦋0⦌) : Prop :=
  IsReflectionArrow C P
    (SSet.Edge.mk' (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj v)))

/-- The full subcomplex of `(ihom Δ[1]).obj C.obj` spanned by `P`-reflection edges. -/
def reflectionEdgeInternalHom (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) :
    ((ihom (Δ[1] : SSet.{u})).obj C.obj).Subcomplex :=
  fullSubcomplexOnVertices ((ihom (Δ[1] : SSet.{u})).obj C.obj) (IsReflectionEdge C P)

/-- Source evaluation `ev₀ : reflectionEdgeInternalHom C P ⟶ C.obj`. -/
def reflectionEdgeEval₀ (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) :
    (reflectionEdgeInternalHom C P : SSet.{u}) ⟶ C.obj :=
  (reflectionEdgeInternalHom C P).ι ≫ internalHomEdgeEval₀ C.obj

/-- Target evaluation `ev₁ : reflectionEdgeInternalHom C P ⟶ C.obj`. -/
def reflectionEdgeEval₁ (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) :
    (reflectionEdgeInternalHom C P : SSet.{u}) ⟶ C.obj :=
  (reflectionEdgeInternalHom C P).ι ≫ internalHomEdgeEval₁ C.obj

private lemma yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ f) = X.map φ.op (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  exact ConcreteCategory.congr_hom (f.naturality φ.op)
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))

private lemma fillZeroHorn_of_reflectionEdge
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) (m : ℕ)
    (a₀ : (Λ[m + 2, (0 : Fin (m + 3))] : SSet.{u}) ⟶ C.obj)
    (hlead : IsReflectionArrow C P (SSet.Edge.mk'
      (SSet.yonedaEquiv (zeroIndexHornLeadingEdge (m + 1) (Nat.zero_lt_succ m) ≫ a₀))))
    (hpos : ∀ v : (Λ[m + 2, (0 : Fin (m + 3))] : SSet.{u}) _⦋0⦌,
      SSet.stdSimplex.obj₀Equiv v.val ≠ (0 : Fin (m + 3)) →
      P (a₀.app (op ⦋0⦌) v)) :
    ∃ b : (Δ[m + 2] : SSet.{u}) ⟶ C.obj,
      (SSet.horn (m + 2) (0 : Fin (m + 3))).ι ≫ b = a₀ := by
  let e₀ := SSet.Edge.mk'
    (SSet.yonedaEquiv (zeroIndexHornLeadingEdge (m + 1) (Nat.zero_lt_succ m) ≫ a₀))
  let x₀ : C.obj _⦋0⦌ := C.obj.δ (1 : Fin 2) e₀.edge
  rcases hlead with ⟨hy, hInit⟩
  let E := underSliceRestricted C P x₀
  let u₀ : E.obj _⦋0⦌ := underSliceRestrictedVertexOfEdge C P e₀ hy
  let ψ : simplicialJoin (Δ[0] : SSet.{u}) (SSet.boundary (m + 1) : SSet.{u}) ⟶ C.obj :=
    (pointJoinBoundaryIsoHorn m).hom ≫ a₀
  have hlead_join :
      (pointJoinStdSimplexIso 0).inv ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (boundaryVertex0 m) ≫
        (pointJoinBoundaryIsoHorn m).hom =
      zeroIndexHornLeadingEdge (m + 1) (Nat.zero_lt_succ m) := by
    apply (cancel_mono (SSet.horn (m + 2) (0 : Fin (m + 3))).ι).1
    rw [Category.assoc, Category.assoc, pointJoinBoundaryIsoHorn_hom_ι,
      zeroIndexHornLeadingEdge_ι]
    dsimp only [pointJoinBoundaryAmbientMap]
    rw [← Category.assoc (simplicialJoinMap _ (boundaryVertex0 m)),
      simplicialJoinMap_comp_general, Category.comp_id, boundaryVertex0,
      SSet.Subcomplex.lift_ι]
    have hv0 : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2))) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [hv0, pointJoinStdSimplexIso_const0 m, Iso.inv_hom_id_assoc]
  have hψ_left : simplicialJoinLeftInclusion (Δ[0] : SSet.{u})
      (SSet.boundary (m + 1) : SSet.{u}) ≫ ψ = SSet.yonedaEquiv.symm x₀ := by
    rw [← pointJoinLeftInclusion_naturality (boundaryVertex0 m), Category.assoc]
    dsimp only [ψ]
    rw [← Category.assoc (simplicialJoinMap _ _)]
    have hlead' : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (boundaryVertex0 m) ≫
        (pointJoinBoundaryIsoHorn m).hom =
        (pointJoinStdSimplexIso 0).hom ≫ zeroIndexHornLeadingEdge (m + 1) (Nat.zero_lt_succ m) := by
      rw [← hlead_join, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [hlead', ← Category.assoc, ← Category.assoc]
    have hLeft0 : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (pointJoinStdSimplexIso 0).hom =
        SSet.stdSimplex.map (standardJoinLeftOperator 0 0) := by
      dsimp only [pointJoinStdSimplexIso]
      simpa using simplicialJoinLeftInclusion_stdSimplex 0 0
    rw [hLeft0, Category.assoc]
    apply SSet.yonedaEquiv.injective
    have hδ1 : standardJoinLeftOperator 0 0 = SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i; rfl
    rw [hδ1, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
    rfl
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x₀)
  let gRaw : (SSet.boundary (m + 1) : SSet.{u}) ⟶ underSlice C.obj x₀ :=
    (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (SSet.boundary (m + 1) : SSet.{u}) a0).symm
      (fixedBaseDayConvolutionMapOfJoin ψ (SSet.yonedaEquiv.symm x₀) hψ_left)
  have hgRaw_mem : SSet.Subcomplex.range gRaw ≤
      fullSubcomplexOnVertices (underSlice C.obj x₀)
        (fun u ↦ P ((underSliceProjection C.obj x₀).app (op ⦋0⦌) u)) := by
    rintro U _ ⟨z, rfl⟩ i
    let v : (SSet.boundary (m + 1) : SSet.{u}) _⦋0⦌ :=
      (SSet.boundary (m + 1) : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op z
    have hnat : (underSlice C.obj x₀).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (gRaw.app U z) = gRaw.app (op ⦋0⦌) v :=
      (ConcreteCategory.congr_hom (gRaw.naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) z).symm
    change P ((underSliceProjection C.obj x₀).app (op ⦋0⦌)
      ((underSlice C.obj x₀).map (SimplexCategory.const ⦋0⦌ U.unop i).op (gRaw.app U z)))
    rw [hnat]
    have hproj : (underSliceProjection C.obj x₀).app (op ⦋0⦌) (gRaw.app (op ⦋0⦌) v) =
        a₀.app (op ⦋0⦌) ((simplicialJoinRightInclusion (Δ[0] : SSet.{u})
          (SSet.boundary (m + 1) : SSet.{u}) ≫ (pointJoinBoundaryIsoHorn m).hom).app (op ⦋0⦌) v) := by
      have h1 := congrArg (fun φ ↦ φ.app (op ⦋0⦌) v)
        (underSliceProjection_comp_eq_fixedBaseCone C.obj x₀
          (SSet.boundary (m + 1) : SSet.{u}) gRaw)
      dsimp only [gRaw] at h1
      rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val'] at h1
      exact h1
    rw [hproj]
    apply hpos
    have hright : simplicialJoinRightInclusion (Δ[0] : SSet.{u})
          (SSet.boundary (m + 1) : SSet.{u}) ≫
        (pointJoinBoundaryIsoHorn m).hom ≫
        (SSet.horn (m + 2) (0 : Fin (m + 3))).ι =
        (SSet.boundary (m + 1)).ι ≫
          SSet.stdSimplex.map (standardJoinRightOperator 0 (m + 1) ≫
            eqToHom (by congr 1; omega)) := by
      rw [pointJoinBoundaryIsoHorn_hom_ι]
      dsimp only [pointJoinBoundaryAmbientMap]
      rw [← Category.assoc, ← pointJoinRightInclusion_naturality', Category.assoc]
      congr 1
      dsimp only [pointJoinStdSimplexIso]
      rw [Iso.trans_hom, ← Category.assoc, simplicialJoinRightInclusion_stdSimplex 0 (m + 1),
        SSet.stdSimplex.mapIso_hom, ← Functor.map_comp]
      rfl
    have hv := congrArg (fun φ ↦ φ.app (op ⦋0⦌) v) hright
    change SSet.stdSimplex.obj₀Equiv
      (((simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (SSet.boundary (m + 1) : SSet.{u}) ≫
        (pointJoinBoundaryIsoHorn m).hom) ≫ (SSet.horn (m + 2) (0 : Fin (m + 3))).ι).app
          (op ⦋0⦌) v) ≠ 0
    rw [Category.assoc, hv]
    intro hzero
    have hval := congrArg Fin.val hzero
    have hmem : ((standardJoinRightOperator 0 (m + 1) ≫
        eqToHom (by congr 1; omega : ⦋0 + (m + 1) + 1⦌ = ⦋m + 2⦌)).toOrderHom
        (SSet.stdSimplex.obj₀Equiv v.val)).val = 0 := hval
    simp [standardJoinRightOperator, SimplexCategory.eqToHom_toOrderHom] at hmem
  let gE : (SSet.boundary (m + 1) : SSet.{u}) ⟶ E.obj :=
    SSet.Subcomplex.lift gRaw hgRaw_mem
  have hg0 : boundaryVertex0 m ≫ gE = SSet.yonedaEquiv.symm u₀ := by
    apply (cancel_mono (fullSubcomplexOnVertices (underSlice C.obj x₀)
      (fun u ↦ P ((underSliceProjection C.obj x₀).app (op ⦋0⦌) u))).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (Δ[0] : SSet.{u}) a0).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    rw [underSlice_transpose_precomp]
    dsimp only [gRaw]
    rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    have hrhs : SSet.yonedaEquiv.symm u₀ ≫
        (fullSubcomplexOnVertices (underSlice C.obj x₀)
          (fun u ↦ P ((underSliceProjection C.obj x₀).app (op ⦋0⦌) u))).ι =
        SSet.yonedaEquiv.symm (underSliceVertexOfEdge e₀) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change ((fullSubcomplexOnVertices (underSlice C.obj x₀)
        (fun u ↦ P ((underSliceProjection C.obj x₀).app (op ⦋0⦌) u))).ι.app (op ⦋0⦌)) u₀ =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm (underSliceVertexOfEdge e₀))
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hrhs]
    unfold underSliceVertexOfEdge
    dsimp only [F0, a0, x₀, e₀, SSet.Edge.mk']
    erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    dsimp only [ψ]
    rw [← Category.assoc]
    have hlead' : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (boundaryVertex0 m) ≫
        (pointJoinBoundaryIsoHorn m).hom =
        (pointJoinStdSimplexIso 0).hom ≫ zeroIndexHornLeadingEdge (m + 1) (Nat.zero_lt_succ m) := by
      rw [← hlead_join, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [hlead', Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    erw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨bE, hbE⟩ := boundaryExtension_of_initialUnderSlice u₀ hInit m gE hg0
  let bRaw : (Δ[m + 1] : SSet.{u}) ⟶ underSlice C.obj x₀ :=
    bE ≫ (fullSubcomplexOnVertices (underSlice C.obj x₀)
      (fun u ↦ P ((underSliceProjection C.obj x₀).app (op ⦋0⦌) u))).ι
  let bCone : simplicialJoin (Δ[0] : SSet.{u}) (Δ[m + 1] : SSet.{u}) ⟶ C.obj :=
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
        (Δ[m + 1] : SSet.{u}) a0) bRaw).1
  let b : (Δ[m + 2] : SSet.{u}) ⟶ C.obj := (pointJoinStdSimplexIso (m + 1)).inv ≫ bCone
  refine ⟨b, ?_⟩
  apply (cancel_epi (pointJoinBoundaryIsoHorn m).hom).1
  rw [← Category.assoc, pointJoinBoundaryIsoHorn_hom_ι]
  dsimp only [pointJoinBoundaryAmbientMap, b]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  have hpre := (underSlice_transpose_precomp x₀ (SSet.boundary (m + 1)).ι bRaw).symm
  dsimp only [bCone]
  rw [hpre]
  have hbd : (SSet.boundary (m + 1)).ι ≫ bRaw = gRaw := by
    dsimp only [bRaw]
    rw [← Category.assoc, hbE, SSet.Subcomplex.lift_ι]
  rw [hbd]
  dsimp only [gRaw]
  rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']

private lemma fillZeroHorn_of_reflectionEdge_pos
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) (d : ℕ) (hd : 0 < d)
    (a₀ : (Λ[d + 1, (0 : Fin (d + 2))] : SSet.{u}) ⟶ C.obj)
    (hlead : IsReflectionArrow C P (SSet.Edge.mk'
      (SSet.yonedaEquiv (zeroIndexHornLeadingEdge d hd ≫ a₀))))
    (hpos : ∀ v : (Λ[d + 1, (0 : Fin (d + 2))] : SSet.{u}) _⦋0⦌,
      SSet.stdSimplex.obj₀Equiv v.val ≠ (0 : Fin (d + 2)) →
      P (a₀.app (op ⦋0⦌) v)) :
    ∃ b : (Δ[d + 1] : SSet.{u}) ⟶ C.obj,
      (SSet.horn (d + 1) (0 : Fin (d + 2))).ι ≫ b = a₀ := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ m => exact fillZeroHorn_of_reflectionEdge C P m a₀ hlead hpos

private noncomputable abbrev reflPairingCore (k : ℕ) :=
  SSet.prodStdSimplex.pairingCore.{u} (0 : Fin 1) (k + 1)

private noncomputable def reflRank (k : ℕ) :
    (reflPairingCore.{u} k).pairing.RankFunction ℕ :=
  (reflPairingCore.{u} k).pairing.rankFunction

private noncomputable def reflRankCellCore {k r : ℕ}
    (c : (reflRank.{u} k).Cell r) : (reflPairingCore.{u} k).ι :=
  (reflPairingCore.{u} k).equivII.symm c.s

private theorem reflRank_cell_index_val {k r : ℕ}
    (c : (reflRank.{u} k).Cell r) :
    c.index.val = ((reflPairingCore.{u} k).index (reflRankCellCore c)).val := by
  let core := reflPairingCore.{u} k
  rcases c with ⟨cs, hcs⟩
  obtain ⟨s, rfl⟩ := core.equivII.surjective cs
  let c' : (reflRank.{u} k).Cell r := ⟨core.equivII s, hcs⟩
  change c'.index.val = (core.index (core.equivII.symm (core.equivII s))).val
  rw [core.equivII.symm_apply_apply]
  dsimp only [c', SSet.Subcomplex.Pairing.RankFunction.Cell.index]
  convert core.isUniquelyCodimOneFace_index_coe s rfl using 1
  congr 2
  exact congrArg (fun x ↦ x.toS) (core.type₁_pairing s).symm

private theorem reflRank_cell_index_ne_last (k r : ℕ)
    (c : (reflRank.{u} k).Cell r) :
    c.index ≠ Fin.last (c.dim + 1) := by
  let core := reflPairingCore.{u} k
  let s := reflRankCellCore c
  intro h
  have hindex := reflRank_cell_index_val c
  have hlt : (core.index s).val < c.dim + 1 := by
    have hs : core.equivII s = c.s := core.equivII.apply_symm_apply c.s
    change s.index.castSucc.val < c.s.val.dim + 1
    rw [← hs]
    exact s.index.isLt
  have hlast := congrArg Fin.val h
  simp only [Fin.val_last] at hlast
  have hx : (core.index s).val = c.dim + 1 := hindex.symm.trans hlast
  omega

private theorem reflRank_cell_dim {k r : ℕ}
    (c : (reflRank.{u} k).Cell r) :
    c.dim = (reflRankCellCore c).d := by
  let core := reflPairingCore.{u} k
  let s := reflRankCellCore c
  have hs : core.equivII s = c.s := core.equivII.apply_symm_apply c.s
  calc
    c.dim = c.s.val.dim := rfl
    _ = (core.equivII s).val.dim := by rw [hs]
    _ = (core.type₂ s).dim := by rw [core.equivII_apply_coe]
    _ = s.d := rfl

private theorem reflCore_dim_pos {k : ℕ} (s : (reflPairingCore.{u} k).ι)
    (h : (reflPairingCore.{u} k).index s = 0) :
    0 < s.d := by
  have hsindex : s.index = 0 := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change s.index.castSucc.val = 0 at hv
    simpa using hv
  by_contra hd
  have hdzero : s.d = 0 := Nat.eq_zero_of_not_pos hd
  have hnotmem : (s.x.cast s.hd).simplex ∉
      (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).obj (op ⦋s.d + 1⦌) := by
    have h1 := (s.x.cast s.hd).notMem
    simpa [SSet.Subcomplex.N.cast] using h1
  have hnotbd : (s.x.cast s.hd).simplex.2 ∉ (SSet.boundary (k + 1)).obj (op ⦋s.d + 1⦌) := by
    intro hmem
    apply hnotmem
    exact (SSet.Subcomplex.mem_unionProd_iff
      (S := SSet.horn 1 (0 : Fin 2)) (T := SSet.boundary (k + 1)) _).2 (Or.inl hmem)
  have hsurj : Function.Surjective (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom := by
    by_contra hns
    apply hnotbd
    change ¬ Function.Surjective (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom
    exact hns
  obtain ⟨i₀, hi₀⟩ := hsurj (0 : Fin (k + 2))
  obtain ⟨i₁, hi₁⟩ := hsurj (1 : Fin (k + 2))
  have hconst : ∀ i : Fin (s.d + 2),
      (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom i =
        (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom 0 := by
    intro i
    have hilt : i.val < 2 := by omega
    have hcases : i.val = 0 ∨ i.val = 1 := by omega
    rcases hcases with h0 | h1
    · have : i = 0 := Fin.ext h0
      rw [this]
    · have hi1 : i = s.index.succ := by
        apply Fin.ext
        rw [hsindex]
        exact h1
      have hsec := s.isIndex.simplex_snd_succ
      rw [hi1]
      simpa [hsindex] using hsec
  have h01 : (0 : Fin (k + 2)) = 1 := by
    rw [← hi₀, ← hi₁, hconst i₀, hconst i₁]
  have := congrArg Fin.val h01
  simp at this

private def reflProductLeadingEdge (k : ℕ) (t : Fin (k + 2)) :
    (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), stdSimplexConstantOneSimplex (k + 1) t)

private def reflBoundaryVertex (k : ℕ) (t : Fin (k + 2)) :
    (Δ[0] : SSet.{u}) ⟶ (SSet.boundary (k + 1) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm t)) (by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    change ¬ Function.Surjective
      (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm t)).toOrderHom
    intro hsurj
    by_cases ht : t = 0
    · obtain ⟨i, hi⟩ := hsurj (1 : Fin (k + 2))
      fin_cases i
      change t = 1 at hi
      rw [ht] at hi
      have := congrArg Fin.val hi
      simp at this
    · obtain ⟨i, hi⟩ := hsurj (0 : Fin (k + 2))
      fin_cases i
      change t = 0 at hi
      exact ht hi)

private def reflUnionProdLeadingEdge (k : ℕ) (t : Fin (k + 2)) :
    (Δ[1] : SSet.{u}) ⟶
      (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1] : SSet.{u}) :=
  (ρ_ (Δ[1] : SSet.{u})).inv ≫
    ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
      reflBoundaryVertex k t)) ≫
    SSet.Subcomplex.unionProd.ι₁ (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1))

private theorem reflUnionProdLeadingEdge_ι (k : ℕ) (t : Fin (k + 2)) :
    reflUnionProdLeadingEdge k t ≫
        (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι =
      reflProductLeadingEdge k t := by
  apply SSet.yonedaEquiv.injective
  apply SSet.prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem reflCore_leadingEdge {k : ℕ} (s : (reflPairingCore.{u} k).ι)
    (h : (reflPairingCore.{u} k).index s = 0) :
    stdSimplexLeadingEdge s.d ≫ SSet.yonedaEquiv.symm (s.x.cast s.hd).simplex =
      reflProductLeadingEdge k ((s.x.cast s.hd).simplex.2 0) := by
  have hsindex : s.index = 0 := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change s.index.castSucc.val = 0 at hv
    simpa using hv
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, reflProductLeadingEdge, Equiv.apply_symm_apply]
  rw [stdSimplexLeadingEdge, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply SSet.prodStdSimplex.objEquiv.injective
  rw [← SSet.prodStdSimplex.objEquiv_naturality]
  apply OrderHom.ext
  funext i
  fin_cases i
  · apply Prod.ext
    · change (s.x.cast s.hd).simplex.1 0 = 0
      have hfirst := s.isIndex.simplex_fst_castSucc
      rw [hsindex] at hfirst
      exact hfirst
    · rfl
  · apply Prod.ext
    · change (s.x.cast s.hd).simplex.1 1 = 1
      have hsecond := s.isIndex.simplex_fst_succ
      rw [hsindex] at hsecond
      exact hsecond
    · change (s.x.cast s.hd).simplex.2 1 = (s.x.cast s.hd).simplex.2 0
      have hsecond := s.isIndex.simplex_snd_succ
      rw [hsindex] at hsecond
      exact hsecond

private def reflCoreParameterVertex {k : ℕ} (s : (reflPairingCore.{u} k).ι) :
    Fin (k + 2) :=
  (s.x.cast s.hd).simplex.2 0

private theorem reflRank_cell_leadingEdge {k r : ℕ}
    (c : (reflRank.{u} k).Cell r) (h : c.index = 0) :
    stdSimplexLeadingEdge c.dim ≫ c.map =
      reflProductLeadingEdge k
        (reflCoreParameterVertex (reflRankCellCore c)) := by
  let core := reflPairingCore.{u} k
  rcases c with ⟨cs, hcs⟩
  obtain ⟨s, rfl⟩ := core.equivII.surjective cs
  dsimp only [core] at *
  have hsymm : reflRankCellCore
      ({ s := (reflPairingCore.{u} k).equivII s, rank_s := hcs } :
        (reflRank.{u} k).Cell r) = s :=
    (reflPairingCore.{u} k).equivII.symm_apply_apply s
  have hindex : (reflPairingCore.{u} k).index s = 0 := by
    apply Fin.ext
    have hv := reflRank_cell_index_val
      ({ s := (reflPairingCore.{u} k).equivII s, rank_s := hcs } :
        (reflRank.{u} k).Cell r)
    rw [hsymm] at hv
    have hz := congrArg Fin.val h
    simp only [Fin.val_zero] at hz ⊢
    omega
  rw [hsymm]
  dsimp only [reflCoreParameterVertex]
  rw [← reflCore_leadingEdge s hindex]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, stdSimplexLeadingEdge, Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  congr 1
  have hp :
      ((reflPairingCore.{u} k).pairing.p
        ((reflPairingCore.{u} k).equivII s)).val = s.x := by
    rw [← (reflPairingCore.{u} k).type₁_pairing s]
    exact SSet.prodStdSimplex.type₁_pairingCore (0 : Fin 1) s
  have hcast :
      ((reflPairingCore.{u} k).pairing.p
          ((reflPairingCore.{u} k).equivII s)).val.cast
            ((reflPairingCore.{u} k).pairing.dim_p
              ((reflPairingCore.{u} k).equivII s)) =
        s.x.cast s.hd := by
    rw [SSet.Subcomplex.N.cast_eq_self, SSet.Subcomplex.N.cast_eq_self, hp]
  rw [← SSet.S.ext_iff]
  exact congrArg (fun z ↦ z.toS) hcast

/-- For any `c.index = 0` cell `c` of `reflRank k`, every positive vertex `j ≠ 0` of `Δ[c.dim + 1]`
maps under `c.map` to `(1, t)` for some `t : Fin (k + 2)`. -/
private theorem reflRank_cell_pos_vertex {k r : ℕ}
    (c : (reflRank.{u} k).Cell r) (h : c.index = 0)
    (j : Fin (c.dim + 2)) (hj : j ≠ 0) :
    ∃ t : Fin (k + 2),
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm j) ≫ c.map =
        SSet.stdSimplex.δ (0 : Fin 2) ≫
          reflUnionProdLeadingEdge k t ≫
          (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι := by
  let t : Fin (k + 2) := (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).2).toOrderHom j
  refine ⟨t, ?_⟩
  rw [reflUnionProdLeadingEdge_ι]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, reflProductLeadingEdge, Equiv.apply_symm_apply]
  apply SSet.prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i
  apply Prod.ext
  · have h1 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom
        (⟨1, by omega⟩ : Fin (c.dim + 2)) = (1 : Fin 2) := by
      have hlead := reflRank_cell_leadingEdge c h
      have hle := congrArg (fun φ ↦
        ((SSet.prodStdSimplex.objEquiv (SSet.yonedaEquiv φ)) (1 : Fin 2)).1) hlead
      have hlhs : ((SSet.prodStdSimplex.objEquiv
            (SSet.yonedaEquiv (stdSimplexLeadingEdge c.dim ≫ c.map))) (1 : Fin 2)).1 =
          (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom
            (⟨1, by omega⟩ : Fin (c.dim + 2)) := by
        have hmap : stdSimplexLeadingEdge c.dim =
            SSet.stdSimplex.map (SimplexCategory.mkHom
              ⟨fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : Fin (c.dim + 2)),
                fun _ _ h ↦ h⟩) := rfl
        rw [hmap, yonedaEquiv_stdSimplex_map_comp]
        rfl
      have hrhs : ((SSet.prodStdSimplex.objEquiv
            (SSet.yonedaEquiv (reflProductLeadingEdge.{u} k
              (reflCoreParameterVertex (reflRankCellCore c))))) (1 : Fin 2)).1 = (1 : Fin 2) := by
        dsimp only [reflProductLeadingEdge]
        rw [Equiv.apply_symm_apply]
        rfl
      exact hlhs.symm.trans (hle.trans hrhs)
    have hle1 : (⟨1, by omega⟩ : Fin (c.dim + 2)) ≤ j := by
      simp only [Fin.le_def]
      have : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      omega
    have hmono := (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom.monotone hle1
    rw [h1] at hmono
    have hval : ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom j).val = 1 := by
      have hlt := ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom j).isLt
      change ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom j).val < 2 at hlt
      have hge : 1 ≤ ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c.map).1).toOrderHom j).val := hmono
      omega
    exact Fin.ext hval
  · rfl

private lemma whiskerLeft_eval0_uncurry' {B Q : SSet.{u}}
    (h : B ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ B) ≫ MonoidalClosed.uncurry h =
      CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) B ≫
        h ≫ internalHomEdgeEval₀ Q := by
  rw [horn10_ι_eq_const']
  unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
  ext U z
  rfl

/-- Construct a vertex of `reflectionEdgeInternalHom C P` from an edge `e : SSet.Edge x y`
satisfying `IsReflectionArrow C P e`. -/
def reflectionEdgeVertex {C : SSet.QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) (he : IsReflectionArrow C P e) :
    (reflectionEdgeInternalHom C P : SSet.{u}) _⦋0⦌ :=
  let v : ((ihom (Δ[1] : SSet.{u})).obj C.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C.obj)
      (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge))
  ⟨v, (mem_fullSubcomplexOnVertices_zero_iff ((ihom (Δ[1] : SSet.{u})).obj C.obj)
    (IsReflectionEdge C P) v).2 (by
      unfold IsReflectionEdge
      have hmap : SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj v) = e.edge := by
        dsimp only [v, internalHomVertexMap]
        rw [Equiv.symm_apply_apply]
        unfold MonoidalClosed.curry' MonoidalClosed.uncurry'
        rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
      have hedge : SSet.Edge.mk' (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj v)) =
          SSet.Edge.castEndpoints (by rw [hmap]; exact e.src_eq) (by rw [hmap]; exact e.tgt_eq) e := by
        apply SSet.Edge.ext
        simpa using hmap
      rw [hedge]
      exact he.castEndpoints _ _)⟩

lemma reflectionEdgeEval₀_reflectionEdgeVertex {C : SSet.QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) (he : IsReflectionArrow C P e) :
    (reflectionEdgeEval₀ C P).app (op ⦋0⦌) (reflectionEdgeVertex e he) = x := by
  have hcomp : (SSet.unitHomEquiv (reflectionEdgeInternalHom C P : SSet.{u})).symm
        (reflectionEdgeVertex e he) ≫ reflectionEdgeEval₀ C P =
      (SSet.unitHomEquiv C.obj).symm x := by
    have h1 : (SSet.unitHomEquiv (reflectionEdgeInternalHom C P : SSet.{u})).symm
          (reflectionEdgeVertex e he) ≫
        (reflectionEdgeInternalHom C P).ι =
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C.obj)).symm
          (reflectionEdgeVertex e he).1 := by
      apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C.obj)).injective
      rfl
    dsimp only [reflectionEdgeEval₀]
    rw [← Category.assoc, h1]
    dsimp only [reflectionEdgeVertex]
    rw [Equiv.symm_apply_apply]
    unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex MonoidalClosed.curry'
    rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    have hδ1 : (λ_ (𝟙_ SSet.{u})).inv ≫
        ((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0 ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[1] : SSet.{u})).hom =
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
      rw [MonoidalCategory.rightUnitor_naturality, ← Category.assoc,
        MonoidalCategory.unitors_inv_equal, Iso.inv_hom_id, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (λ_ (𝟙_ SSet.{u})).inv, hδ1]
    apply (SSet.unitHomEquiv C.obj).injective
    rw [Equiv.apply_symm_apply]
    have hsrc : SSet.unitHomEquiv C.obj
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ≫
          SSet.yonedaEquiv.symm e.edge) =
        (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := rfl
    rw [hsrc]
    have hδ1' : stdSimplex1Vertex0 =
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) := by
      apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
    rw [hδ1', ← SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have h2 := congrArg (SSet.unitHomEquiv C.obj) hcomp
  simpa [SSet.unitHomEquiv] using h2

/-- **Reflection-edge source evaluation is a trivial fibration**: if every object `x` of `C`
admits a `P`-reflection arrow `e : x ⟶ y`, then
`reflectionEdgeEval₀ C P : reflectionEdgeInternalHom C P ⟶ C.obj` lies in
`(monomorphisms SSet).rlp`. -/
theorem reflectionEdgeEval₀_mem_monomorphisms_rlp
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (hRefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge x y),
      IsReflectionArrow C P e) :
    (monomorphisms SSet.{u}).rlp (reflectionEdgeEval₀ C P) := by
  have : SSet.Quasicategory C.obj := C.property
  apply markedRestricted_mem_monomorphisms_rlp
  intro n
  cases n with
  | zero =>
    constructor
    intro f g sq
    let x : C.obj _⦋0⦌ := SSet.yonedaEquiv g
    obtain ⟨y, e, he⟩ := hRefl x
    let l : (Δ[0] : SSet.{u}) ⟶ (reflectionEdgeInternalHom C P : SSet.{u}) :=
      SSet.yonedaEquiv.symm (reflectionEdgeVertex e he)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, reflectionEdgeEval₀_reflectionEdgeVertex]
  | succ k =>
    constructor
    intro f g sq
    let hpo := SSet.Subcomplex.unionProd.isPushout
      (SSet.horn.{u} 1 (0 : Fin 2)) (SSet.boundary.{u} (k + 1))
    let fUncurry : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary (k + 1) : SSet.{u}) ⟶ C.obj :=
      MonoidalClosed.uncurry (f ≫ (reflectionEdgeInternalHom C P).ι)
    let gProj : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) ⟶ C.obj :=
      CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ g
    have hcompat :
        ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (SSet.boundary (k + 1) : SSet.{u})) ≫ fUncurry =
          ((Λ[1, (0 : Fin 2)] : SSet.{u}) ◁ (SSet.boundary (k + 1)).ι) ≫ gProj := by
      dsimp only [fUncurry, gProj]
      rw [whiskerLeft_eval0_uncurry']
      have hw : f ≫ (reflectionEdgeInternalHom C P).ι ≫ internalHomEdgeEval₀ C.obj =
          (SSet.boundary (k + 1)).ι ≫ g := by
        simpa only [reflectionEdgeEval₀, Category.assoc] using sq.w
      rw [Category.assoc, hw]
      ext U z
      rfl
    let a : (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1] : SSet.{u}) ⟶ C.obj :=
      hpo.desc fUncurry gProj hcompat
    have ha_lead : ∀ t : Fin (k + 2),
        IsReflectionArrow C P (SSet.Edge.mk'
          (SSet.yonedaEquiv (reflUnionProdLeadingEdge k t ≫ a))) := by
      intro t
      have hcomp : reflUnionProdLeadingEdge k t ≫ a =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫
            ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
              reflBoundaryVertex k t)) ≫ fUncurry := by
        dsimp only [reflUnionProdLeadingEdge, a]
        rw [Category.assoc, Category.assoc, hpo.inl_desc]
      rw [hcomp]
      let v : (SSet.boundary (k + 1) : SSet.{u}) _⦋0⦌ :=
        SSet.yonedaEquiv (reflBoundaryVertex k t)
      have hv : SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
          reflBoundaryVertex k t =
          (SSet.unitHomEquiv (SSet.boundary (k + 1) : SSet.{u})).symm v := by
        ext U z
        obtain ⟨⟩ := z
        dsimp only [v]
        apply Subtype.ext
        rfl
      rw [hv]
      have hfmap : (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv (SSet.boundary (k + 1) : SSet.{u})).symm v) ≫
            fUncurry =
          internalHomVertexMap (Δ[1] : SSet.{u}) C.obj
            ((f ≫ (reflectionEdgeInternalHom C P).ι).app (op ⦋0⦌) v) := by
        dsimp only [fUncurry, internalHomVertexMap]
        rw [unitHomEquiv_symm_natural]
        unfold MonoidalClosed.uncurry'
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc]
      rw [hfmap]
      have hmem := (f.app (op ⦋0⦌) v).2 (0 : Fin 1)
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
      exact hmem
    have hfill : (reflRank.{u} k).HasFixedCellFillers ((reflRank.{u} k).initialMap a) := by
      apply (reflRank.{u} k).hasFixedCellFillers_of_zero_and_inner
        ((reflRank.{u} k).initialMap a)
        (reflRank_cell_index_ne_last k)
      intro r φ hφ c hindex
      have hdim : 0 < c.dim := by
        rw [reflRank_cell_dim]
        apply reflCore_dim_pos (reflRankCellCore c)
        apply Fin.ext
        have hv := reflRank_cell_index_val c
        have hz := congrArg Fin.val hindex
        simp only [Fin.val_zero] at hz ⊢
        omega
      let eHorn : (c.horn : SSet.{u}) ≅ Λ[c.dim + 1, (0 : Fin (c.dim + 2))] :=
        SSet.Subcomplex.eqToIso (by
          dsimp only [SSet.Subcomplex.Pairing.RankFunction.Cell.horn]
          rw [hindex])
      let a₀ : (Λ[c.dim + 1, (0 : Fin (c.dim + 2))] : SSet.{u}) ⟶ C.obj :=
        eHorn.inv ≫ c.mapHorn ≫ φ
      let t₀ : Fin (k + 2) :=
        reflCoreParameterVertex (reflRankCellCore c)
      have hlead : zeroIndexHornLeadingEdge c.dim hdim ≫ eHorn.inv ≫ c.mapHorn =
          reflUnionProdLeadingEdge k t₀ ≫
            (reflRank.{u} k).filtrationZeroIso.inv ≫
            (reflRank.{u} k).filtrationMap (Nat.zero_le r) := by
        apply (cancel_mono ((reflRank.{u} k).filtration r).ι).1
        simp only [Category.assoc, (reflRank.{u} k).filtrationMap_ι,
          (reflRank.{u} k).filtrationZeroIso_inv_ι]
        change zeroIndexHornLeadingEdge c.dim hdim ≫
            eHorn.inv ≫ c.mapHorn ≫ ((reflRank.{u} k).filtration r).ι =
          reflUnionProdLeadingEdge k t₀ ≫
            (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι
        rw [reflUnionProdLeadingEdge_ι]
        rw [c.mapHorn_ι]
        have heι : eHorn.inv ≫ c.horn.ι = (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι := rfl
        rw [← Category.assoc, ← Category.assoc, Category.assoc (zeroIndexHornLeadingEdge c.dim hdim),
          heι, zeroIndexHornLeadingEdge_ι]
        exact reflRank_cell_leadingEdge c hindex
      have he₀ : IsReflectionArrow C P (SSet.Edge.mk'
          (SSet.yonedaEquiv (zeroIndexHornLeadingEdge c.dim hdim ≫ a₀))) := by
        have hrew : zeroIndexHornLeadingEdge c.dim hdim ≫ a₀ =
            reflUnionProdLeadingEdge k t₀ ≫ a := by
          dsimp only [a₀]
          rw [← Category.assoc eHorn.inv c.mapHorn φ,
            ← Category.assoc (zeroIndexHornLeadingEdge c.dim hdim) (eHorn.inv ≫ c.mapHorn) φ,
            hlead]
          simp only [Category.assoc, hφ]
          exact congrArg (fun z ↦ reflUnionProdLeadingEdge k t₀ ≫ z)
            ((reflRank.{u} k).filtrationZeroIso_inv_initialMap a)
        rw [hrew]
        exact ha_lead t₀
      have hpos : ∀ v : (Λ[c.dim + 1, (0 : Fin (c.dim + 2))] : SSet.{u}) _⦋0⦌,
          SSet.stdSimplex.obj₀Equiv v.val ≠ (0 : Fin (c.dim + 2)) →
          P (a₀.app (op ⦋0⦌) v) := by
        intro v hv
        let j : Fin (c.dim + 2) := SSet.stdSimplex.obj₀Equiv v.val
        obtain ⟨t, ht⟩ := reflRank_cell_pos_vertex c hindex j hv
        have hv_eq : SSet.yonedaEquiv.symm v ≫ eHorn.inv ≫ c.mapHorn =
            SSet.stdSimplex.δ (0 : Fin 2) ≫
              reflUnionProdLeadingEdge k t ≫
              (reflRank.{u} k).filtrationZeroIso.inv ≫
              (reflRank.{u} k).filtrationMap (Nat.zero_le r) := by
          apply (cancel_mono ((reflRank.{u} k).filtration r).ι).1
          simp only [Category.assoc, (reflRank.{u} k).filtrationMap_ι,
            (reflRank.{u} k).filtrationZeroIso_inv_ι]
          rw [c.mapHorn_ι]
          have heι : eHorn.inv ≫ c.horn.ι = (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι := rfl
          rw [← Category.assoc, ← Category.assoc,
            Category.assoc (SSet.yonedaEquiv.symm v), heι]
          have hv0 : SSet.yonedaEquiv.symm v ≫ (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι =
              SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm j) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact (Equiv.symm_apply_apply SSet.stdSimplex.obj₀Equiv v.val).symm
          rw [hv0]
          exact ht
        have happ : a₀.app (op ⦋0⦌) v =
            C.obj.δ (0 : Fin 2) (SSet.yonedaEquiv (reflUnionProdLeadingEdge k t ≫ a)) := by
          have h1 : SSet.yonedaEquiv.symm v ≫ a₀ =
              SSet.stdSimplex.δ (0 : Fin 2) ≫ reflUnionProdLeadingEdge k t ≫ a := by
            dsimp only [a₀]
            rw [← Category.assoc eHorn.inv c.mapHorn φ,
              ← Category.assoc (SSet.yonedaEquiv.symm v), hv_eq]
            simp only [Category.assoc, hφ]
            exact congrArg (fun z ↦ SSet.stdSimplex.δ (0 : Fin 2) ≫
              reflUnionProdLeadingEdge k t ≫ z)
              ((reflRank.{u} k).filtrationZeroIso_inv_initialMap a)
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          exact h2.trans (yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (0 : Fin 2))
            (reflUnionProdLeadingEdge k t ≫ a))
        rw [happ]
        exact (ha_lead t).1
      obtain ⟨b, hb⟩ := fillZeroHorn_of_reflectionEdge_pos C P c.dim hdim a₀ he₀ hpos
      refine ⟨b, ?_⟩
      have hhom : eHorn.hom ≫ (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι = c.horn.ι := rfl
      calc
        c.horn.ι ≫ b = eHorn.hom ≫ (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι ≫ b := by
          rw [← Category.assoc, hhom]
        _ = eHorn.hom ≫ a₀ := by rw [hb]
        _ = c.mapHorn ≫ φ := by simp [a₀]
    let extMap : (Δ[1] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) ⟶ C.obj :=
      (reflRank.{u} k).extensionFromInitial a hfill
    have hext_restrict :
        (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap = a :=
      (reflRank.{u} k).extensionFromInitial_restrict a hfill
    let lRaw : (Δ[k + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.obj :=
      MonoidalClosed.curry extMap
    have hlRaw_bd : (SSet.boundary (k + 1)).ι ≫ lRaw =
        f ≫ (reflectionEdgeInternalHom C P).ι := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [lRaw]
      rw [MonoidalClosed.uncurry_curry]
      calc
        ((Δ[1] : SSet.{u}) ◁ (SSet.boundary (k + 1)).ι) ≫ extMap
            = SSet.Subcomplex.unionProd.ι₁
                (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫
              (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap := by
              rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
        _ = SSet.Subcomplex.unionProd.ι₁
              (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫ a := by
              rw [hext_restrict]
        _ = fUncurry := hpo.inl_desc _ _ _
    let l : (Δ[k + 1] : SSet.{u}) ⟶ (reflectionEdgeInternalHom C P : SSet.{u}) :=
      SSet.Subcomplex.lift lRaw (by
        rintro U _ ⟨x, rfl⟩ i
        rw [← NatTrans.naturality_apply lRaw
          (SimplexCategory.const ⦋0⦌ U.unop i).op x]
        let v0 : (Δ[k + 1] : SSet.{u}) _⦋0⦌ :=
          (Δ[k + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op x
        let t : Fin (k + 2) := SSet.stdSimplex.obj₀Equiv v0
        let vbd : (SSet.boundary (k + 1) : SSet.{u}) _⦋0⦌ :=
          SSet.yonedaEquiv (reflBoundaryVertex k t)
        have hvbd : (SSet.boundary (k + 1)).ι.app (op ⦋0⦌) vbd = v0 := by
          have h1 : reflBoundaryVertex k t ≫ (SSet.boundary (k + 1)).ι =
              SSet.yonedaEquiv.symm v0 := by
            dsimp only [reflBoundaryVertex, t]
            rw [SSet.Subcomplex.lift_ι, Equiv.symm_apply_apply]
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          exact h2
        change IsReflectionEdge C P (lRaw.app (op ⦋0⦌) v0)
        rw [← hvbd]
        have hval := congrFun (congrArg (fun φ ↦ φ.app (op ⦋0⦌)) hlRaw_bd) vbd
        change lRaw.app (op ⦋0⦌) ((SSet.boundary (k + 1)).ι.app (op ⦋0⦌) vbd) =
          (reflectionEdgeInternalHom C P).ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) vbd) at hval
        rw [hval]
        have hmem := (f.app (op ⦋0⦌) vbd).2 (0 : Fin 1)
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
        exact hmem)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono (reflectionEdgeInternalHom C P).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact hlRaw_bd
    · have hlRaw_ev :
          ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (Δ[k + 1] : SSet.{u})) ≫ extMap = gProj := by
        calc
          ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (Δ[k + 1] : SSet.{u})) ≫ extMap
              = SSet.Subcomplex.unionProd.ι₂
                  (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫
                (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap := by
                rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
          _ = SSet.Subcomplex.unionProd.ι₂
                (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫ a := by
                rw [hext_restrict]
          _ = gProj := hpo.inr_desc _ _ _
      have hlRaw_ev0 : lRaw ≫ internalHomEdgeEval₀ C.obj = g := by
        have h1 : CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫
            (lRaw ≫ internalHomEdgeEval₀ C.obj) =
            CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ g := by
          rw [← whiskerLeft_eval0_uncurry' lRaw]
          dsimp only [lRaw]
          rw [MonoidalClosed.uncurry_curry]
          exact hlRaw_ev
        let v0 : (Λ[1, (0 : Fin 2)] : SSet.{u}) _⦋0⦌ :=
          ⟨stdSimplex1Vertex0, by
            apply (SSet.mem_horn_iff_notMem_range _ 0).2
            refine ⟨1, by simp, ?_⟩
            rintro ⟨i, hi⟩
            fin_cases i
            have h0 : (stdSimplex1Vertex0.{u} : Fin 1 → Fin 2) 0 = 0 := rfl
            have := congrArg Fin.val (h0.symm.trans hi)
            simp at this⟩
        ext U x
        have h2 := congrFun (congrArg (fun φ ↦ φ.app U) h1)
          ((Λ[1, (0 : Fin 2)] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v0, x)
        exact h2
      change l ≫ (reflectionEdgeInternalHom C P).ι ≫ internalHomEdgeEval₀ C.obj = g
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]
      exact hlRaw_ev0

end ReflectionEdgeTrivialFibration

/-! ### Section 3b (cont.): Initiality invariance, reflective and coreflective adjoints -/

section ReflectiveAndCoreflectiveAdjoints

/-- Any bicategorical equivalence `f : E ⟶ E'` induces a bicategorical equivalence on under-slices
`underSliceMap f.hom x : underSlice E.obj x ⟶ underSlice E'.obj (f x)`. -/
theorem underSliceMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence
    {E E' : SSet.QCat.{u}} (f : E ⟶ E') (hf : IsBicategoricalEquivalence f)
    (x : E.obj _⦋0⦌) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory E'.obj := E'.property
    haveI : SSet.Quasicategory (underSlice E.obj x) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj x)
    haveI : SSet.Quasicategory (underSlice E'.obj (f.hom.app (op ⦋0⦌) x)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceMap f.hom x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨underSlice E'.obj (f.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory E'.obj := E'.property
  have : SSet.Quasicategory (underSlice E.obj x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E.obj x)
  have : SSet.Quasicategory (underSlice E'.obj (f.hom.app (op ⦋0⦌) x)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x))
  let x' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) x
  let P := pullback f.hom (underSliceProjection E'.obj x')
  have hpb : IsPullback (pullback.fst f.hom (underSliceProjection E'.obj x'))
      (pullback.snd f.hom (underSliceProjection E'.obj x'))
      f.hom (underSliceProjection E'.obj x') :=
    IsPullback.of_hasPullback f.hom (underSliceProjection E'.obj x')
  have : LeftFibration (pullback.fst f.hom (underSliceProjection E'.obj x')) :=
    leftFibration_of_isPullback hpb
  have : SSet.Quasicategory P :=
    SSet.quasicategory_of_innerFibration (pullback.fst f.hom (underSliceProjection E'.obj x'))
  let sndQ : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSlice E'.obj x', inferInstance⟩ :=
    ObjectProperty.homMk (pullback.snd f.hom (underSliceProjection E'.obj x'))
  have hsnd : IsBicategoricalEquivalence sndQ := by
    have hpb' : IsPullback (underSliceProjection E'.obj x') (𝟙 (underSlice E'.obj x'))
        (𝟙 E'.obj) (underSliceProjection E'.obj x') := IsPullback.of_id_snd
    have hres := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb hpb' (qcatIsofibration_underSliceProjection E'.obj x')
      f.hom (Category.comp_id f.hom) hf
    have heq : (ObjectProperty.homMk
        (hpb'.lift (pullback.fst f.hom (underSliceProjection E'.obj x') ≫ f.hom)
          (pullback.snd f.hom (underSliceProjection E'.obj x'))
          (by rw [Category.assoc, Category.comp_id, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨underSlice E'.obj x', inferInstance⟩) = sndQ := by
      ext1
      exact hpb'.lift_snd _ _ _
    rw [← heq]
    exact hres
  let αHom : underSlice E.obj x ⟶ P :=
    pullback.lift (underSliceProjection E.obj x) (underSliceMap f.hom x)
      (underSliceMap_comp_projection f.hom x).symm
  let α : (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P, inferInstance⟩ :=
    ObjectProperty.homMk αHom
  have hα : IsBicategoricalEquivalence α := by
    have : LeftFibration (ObjectProperty.homMk (underSliceProjection E.obj x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶ E).hom := by
      change LeftFibration (underSliceProjection E.obj x); infer_instance
    have : LeftFibration (ObjectProperty.homMk (pullback.fst f.hom (underSliceProjection E'.obj x')) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E).hom := by
      change LeftFibration (pullback.fst f.hom (underSliceProjection E'.obj x')); infer_instance
    refine isBicategoricalEquivalence_of_fiberwise_leftFibration
      (ObjectProperty.homMk (underSliceProjection E.obj x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶ E)
      (ObjectProperty.homMk (pullback.fst f.hom (underSliceProjection E'.obj x')) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E)
      α (pullback.lift_fst _ _ _) ?_
    intro y
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
    let y' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) y
    have hpbP : IsPullback
        (pullback.fst (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y) ≫
          pullback.snd f.hom (underSliceProjection E'.obj x'))
        (pullback.snd (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y))
        (underSliceProjection E'.obj x') (endpointVertex E'.obj y') := by
      have h1 := (IsPullback.of_hasPullback
        (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y)).flip
      have h3 := h1.paste_vert hpb
      have hvy : endpointVertex E.obj y ≫ f.hom = endpointVertex E'.obj y' := by
        rw [endpointVertex, endpointVertex, SSet.const_comp]
      simpa only [hvy] using h3.flip
    let eIso : pullback (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y) ≅
        leftMappingSpace E'.obj x' y' :=
      hpbP.isoPullback
    have : LeftFibration (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd (pullback.fst f.hom (underSliceProjection E'.obj x'))
        (endpointVertex E.obj y)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex (pullback (underSliceProjection E.obj x) (endpointVertex E.obj y)) :=
      kanComplex_of_leftFibration (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y))
    have : SSet.KanComplex (pullback (pullback.fst f.hom (underSliceProjection E'.obj x'))
        (endpointVertex E.obj y)) :=
      kanComplex_of_leftFibration
        (pullback.snd (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y))
    let eIsoQ : (⟨pullback (pullback.fst f.hom (underSliceProjection E'.obj x'))
          (endpointVertex E.obj y), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨leftMappingSpace E'.obj x' y', inferInstance⟩ :=
      { hom := ObjectProperty.homMk eIso.hom
        inv := ObjectProperty.homMk eIso.inv
        hom_inv_id := by ext1; exact eIso.hom_inv_id
        inv_hom_id := by ext1; exact eIso.inv_hom_id }
    have hcomp :
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (underSliceProjection E.obj x) (endpointVertex E.obj y) ≫ αHom)
            (pullback.snd (underSliceProjection E.obj x) (endpointVertex E.obj y))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback (underSliceProjection E.obj x) (endpointVertex E.obj y), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (pullback.fst f.hom (underSliceProjection E'.obj x')) (endpointVertex E.obj y),
            inferInstance⟩) ≫ eIsoQ.hom =
        leftMappingSpaceQCatMap f x y := by
      ext1
      apply pullback.hom_ext
      · dsimp only [eIsoQ, eIso, leftMappingSpaceQCatMap, leftMappingSpaceMap]
        change (pullback.lift _ _ _ ≫ hpbP.isoPullback.hom) ≫ _ = pullback.lift _ _ _ ≫ _
        rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc]
        dsimp only [αHom]
        rw [pullback.lift_snd, pullback.lift_fst]
        rfl
      · dsimp only [eIsoQ, eIso, leftMappingSpaceQCatMap, leftMappingSpaceMap]
        change (pullback.lift _ _ _ ≫ hpbP.isoPullback.hom) ≫ _ = pullback.lift _ _ _ ≫ _
        rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
        rfl
    have heIso_eq : IsBicategoricalEquivalence eIsoQ.hom :=
      ⟨{ hom := eIsoQ.hom, inv := eIsoQ.inv,
         unit := eqToIso eIsoQ.hom_inv_id.symm,
         counit := eqToIso eIsoQ.inv_hom_id }, rfl⟩
    have hlm := leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence f hf x y
    refine IsBicategoricalEquivalence.of_comp_right heIso_eq ?_
    exact (show _ = leftMappingSpaceQCatMap f x y from hcomp).symm ▸ hlm
  have hfac : α ≫ sndQ =
      (ObjectProperty.homMk (underSliceMap f.hom x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨underSlice E'.obj x', inferInstance⟩) := by
    ext1
    exact pullback.lift_snd _ _ _
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp hα hsnd

/-- Initiality (being an object whose under-slice projection is a bicategorical equivalence) is
invariant under bicategorical equivalences in `SSet.QCat`. -/
theorem initial_iff_of_isBicategoricalEquivalence
    {E E' : SSet.QCat.{u}} (f : E ⟶ E') (hf : IsBicategoricalEquivalence f)
    (x : E.obj _⦋0⦌) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory E'.obj := E'.property
    haveI : SSet.Quasicategory (underSlice E.obj x) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj x)
    haveI : SSet.Quasicategory (underSlice E'.obj (f.hom.app (op ⦋0⦌) x)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) ↔
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x)) :
        (⟨underSlice E'.obj (f.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶ E') := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory E'.obj := E'.property
  have : SSet.Quasicategory (underSlice E.obj x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E.obj x)
  have : SSet.Quasicategory (underSlice E'.obj (f.hom.app (op ⦋0⦌) x)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x))
  have hum := underSliceMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence f hf x
  have hsq :
      (ObjectProperty.homMk (underSliceMap f.hom x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨underSlice E'.obj (f.hom.app (op ⦋0⦌) x), inferInstance⟩) ≫
      (ObjectProperty.homMk (underSliceProjection E'.obj (f.hom.app (op ⦋0⦌) x)) :
        (⟨underSlice E'.obj (f.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶ E') =
      (ObjectProperty.homMk (underSliceProjection E.obj x) :
        (⟨underSlice E.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) ≫ f := by
    ext1
    exact underSliceMap_comp_projection f.hom x
  constructor
  · intro hx
    exact IsBicategoricalEquivalence.of_comp_left hum
      (by rw [hsq]; exact IsBicategoricalEquivalence.comp hx hf)
  · intro hx'
    exact IsBicategoricalEquivalence.of_comp_right hf
      (by rw [← hsq]; exact IsBicategoricalEquivalence.comp hum hx')

/-- Any two parallel edges out of an initial object `u₀` in a quasicategory `E` are homotopic
(equal in `ho(E)`). -/
theorem edgeHomotopyClass_eq_of_initialUnderSlice
    {E : SSet.QCat.{u}} (u₀ : E.obj _⦋0⦌)
    (hInit :
      haveI : SSet.Quasicategory E.obj := E.property
      haveI : SSet.Quasicategory (underSlice E.obj u₀) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₀)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
          (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E))
    {v : E.obj _⦋0⦌} (α₁ α₂ : SSet.Edge u₀ v) :
    edgeHomotopyClass α₁ = edgeHomotopyClass α₂ := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory (underSlice E.obj u₀) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₀)
  have : LeftFibration (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
      (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E).hom := by
    change LeftFibration (underSliceProjection E.obj u₀); infer_instance
  have hrlp_proj : (monomorphisms SSet.{u}).rlp (underSliceProjection E.obj u₀) :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
        (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) hInit
  have hrlp_fib : (monomorphisms SSet.{u}).rlp (leftMappingSpaceToPoint E.obj u₀ v) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (underSliceProjection E.obj u₀) (endpointVertex E.obj v))
      hrlp_proj
  let w₁ : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace E.obj u₀ v :=
    pullback.lift (SSet.yonedaEquiv.symm (underSliceVertexOfEdge α₁)) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (underSliceProjection_underSliceVertexOfEdge α₁).trans
        (yonedaEquiv_const0 v).symm)
  let w₂ : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace E.obj u₀ v :=
    pullback.lift (SSet.yonedaEquiv.symm (underSliceVertexOfEdge α₂)) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (underSliceProjection_underSliceVertexOfEdge α₂).trans
        (yonedaEquiv_const0 v).symm)
  let bdMap : (SSet.boundary 1 : SSet.{u}) ⟶ leftMappingSpace E.obj u₀ v :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        if (SSet.stdSimplex.objEquiv x.1).toOrderHom (0 : Fin (U.unop.len + 1)) = 0 then
          (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.yonedaEquiv w₁)
        else
          (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.yonedaEquiv w₂)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        have hconst : ∀ j : Fin (U.unop.len + 1),
            (SSet.stdSimplex.objEquiv x.1).toOrderHom j =
            (SSet.stdSimplex.objEquiv x.1).toOrderHom (0 : Fin (U.unop.len + 1)) := by
          have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom := x.2
          intro j
          by_contra hne
          apply hns
          intro b
          fin_cases b
          · by_cases h0 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0
            · exact ⟨0, h0⟩
            · exfalso
              have h0' : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 1 := by
                generalize h : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = a at h0 ⊢
                fin_cases a <;> simp_all
              have hj : (SSet.stdSimplex.objEquiv x.1).toOrderHom j = 1 := by
                have hle := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone (Fin.zero_le j)
                rw [h0'] at hle
                exact le_antisymm (Fin.le_last _) hle
              exact hne (hj.trans h0'.symm)
          · by_cases h0 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 1
            · exact ⟨0, h0⟩
            · have h0' : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 := by
                generalize h : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = a at h0 ⊢
                fin_cases a <;> simp_all
              have hj' : (SSet.stdSimplex.objEquiv x.1).toOrderHom j = 1 := by
                rw [h0'] at hne
                generalize h : (SSet.stdSimplex.objEquiv x.1).toOrderHom j = a at hne ⊢
                fin_cases a <;> simp_all
              exact ⟨j, hj'⟩
        have hmap : (SSet.stdSimplex.objEquiv ((SSet.boundary 1 : SSet.{u}).map φ x).1).toOrderHom
              (0 : Fin (V.unop.len + 1)) =
            (SSet.stdSimplex.objEquiv x.1).toOrderHom (0 : Fin (U.unop.len + 1)) := by
          exact hconst (φ.unop.toOrderHom 0)
        change (if (SSet.stdSimplex.objEquiv ((SSet.boundary 1 : SSet.{u}).map φ x).1).toOrderHom 0 = 0
            then _ else _) =
          (leftMappingSpace E.obj u₀ v).map φ
            (if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then _ else _)
        rw [hmap]
        split_ifs <;>
        · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          congr 2 }
  have hsq : CommSq bdMap (SSet.boundary 1).ι (leftMappingSpaceToPoint E.obj u₀ v)
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) := by
    constructor
    ext U
  have hlift := hrlp_fib (SSet.boundary 1).ι (by simp only [monomorphisms]; infer_instance)
  obtain ⟨⟨sqL⟩⟩ := hlift.sq_hasLift hsq
  let γ : (Δ[1] : SSet.{u}) ⟶ underSlice E.obj u₀ :=
    sqL.l ≫ leftMappingSpaceToUnderSlice E.obj u₀ v
  have hγ_proj : γ ≫ underSliceProjection E.obj u₀ =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ endpointVertex E.obj v := by
    dsimp only [γ]
    rw [Category.assoc, leftMappingSpace_condition, ← Category.assoc, sqL.fac_right]
  have hγ_δ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ γ =
      SSet.yonedaEquiv.symm (underSliceVertexOfEdge α₁) := by
    have hbd : SSet.stdSimplex.δ (1 : Fin 2) ≫ sqL.l = w₁ := by
      let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary 1 : SSet.{u}) := boundaryVertex0 0
      have hv0 : v0 ≫ (SSet.boundary 1).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
        dsimp only [v0, boundaryVertex0]
        rw [SSet.Subcomplex.lift_ι]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.obj₀Equiv.injective
        rfl
      rw [← hv0, Category.assoc, sqL.fac_left]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change bdMap.app (op ⦋0⦌) (SSet.yonedaEquiv v0) = SSet.yonedaEquiv w₁
      dsimp only [bdMap]
      have h0 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v0).1).toOrderHom (0 : Fin 1) = 0 := rfl
      change (if (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v0).1).toOrderHom 0 = 0
        then (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv w₁)
        else (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv w₂)) =
        SSet.yonedaEquiv w₁
      simp only [h0, ↓reduceIte]
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hconst, op_id, CategoryTheory.Functor.map_id]
      rfl
    dsimp only [γ]
    rw [← Category.assoc, hbd]
    exact pullback.lift_fst _ _ _
  have hγ_δ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ γ =
      SSet.yonedaEquiv.symm (underSliceVertexOfEdge α₂) := by
    have hbd : SSet.stdSimplex.δ (0 : Fin 2) ≫ sqL.l = w₂ := by
      let v1 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary 1 : SSet.{u}) :=
        SSet.Subcomplex.lift (SSet.stdSimplex.δ (0 : Fin 2)) (by
          rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
          intro hsurj
          obtain ⟨i, hi⟩ := hsurj (0 : Fin 2)
          fin_cases i
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 0 at hi
          have hval := congrArg Fin.val hi
          simp [SimplexCategory.δ] at hval)
      have hv1 : v1 ≫ (SSet.boundary 1).ι = SSet.stdSimplex.δ (0 : Fin 2) :=
        SSet.Subcomplex.lift_ι _ _
      rw [← hv1, Category.assoc, sqL.fac_left]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change bdMap.app (op ⦋0⦌) (SSet.yonedaEquiv v1) = SSet.yonedaEquiv w₂
      dsimp only [bdMap]
      have h1 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v1).1).toOrderHom (0 : Fin 1) ≠ 0 := by
        intro h0
        have hval : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 0 := h0
        have h1' := congrArg Fin.val hval
        simp [SimplexCategory.δ] at h1'
      change (if (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v1).1).toOrderHom 0 = 0
        then (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv w₁)
        else (leftMappingSpace E.obj u₀ v).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv w₂)) =
        SSet.yonedaEquiv w₂
      simp only [h1, ↓reduceIte]
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hconst, op_id, CategoryTheory.Functor.map_id]
      rfl
    dsimp only [γ]
    rw [← Category.assoc, hbd]
    exact pullback.lift_fst _ _ _
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u₀)
  let τMap : (Δ[2] : SSet.{u}) ⟶ E.obj :=
    (pointJoinStdSimplexIso 1).inv ≫
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj E.obj)
          (Δ[1] : SSet.{u}) a0) γ).1
  let τ : E.obj _⦋2⦌ := SSet.yonedaEquiv τMap
  have hτ_d2 : E.obj.δ (2 : Fin 3) τ = α₁.edge := by
    change E.obj.map (SimplexCategory.δ (2 : Fin 3)).op (SSet.yonedaEquiv τMap) = α₁.edge
    rw [← yonedaEquiv_stdSimplex_map_comp]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ τMap) = α₁.edge
    have hδ : SSet.stdSimplex.δ (2 : Fin 3) ≫ (pointJoinStdSimplexIso 1).inv =
        (pointJoinStdSimplexIso 0).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc,
        pointJoinStdSimplexIso_naturality_rightCoface 0 (1 : Fin 2),
        Iso.inv_hom_id_assoc]
      rfl
    dsimp only [τMap]
    rw [← Category.assoc, hδ, Category.assoc, ← underSlice_transpose_precomp, hγ_δ1]
    unfold underSliceVertexOfEdge
    dsimp only [F0, a0]
    erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hτ_d1 : E.obj.δ (1 : Fin 3) τ = α₂.edge := by
    change E.obj.map (SimplexCategory.δ (1 : Fin 3)).op (SSet.yonedaEquiv τMap) = α₂.edge
    rw [← yonedaEquiv_stdSimplex_map_comp]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ τMap) = α₂.edge
    have hδ : SSet.stdSimplex.δ (1 : Fin 3) ≫ (pointJoinStdSimplexIso 1).inv =
        (pointJoinStdSimplexIso 0).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc,
        pointJoinStdSimplexIso_naturality_rightCoface 0 (0 : Fin 2),
        Iso.inv_hom_id_assoc]
      rfl
    dsimp only [τMap]
    rw [← Category.assoc, hδ, Category.assoc, ← underSlice_transpose_precomp, hγ_δ0]
    unfold underSliceVertexOfEdge
    dsimp only [F0, a0]
    erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hτ_d0 : E.obj.δ (0 : Fin 3) τ = (SSet.Edge.id v).edge := by
    change E.obj.map (SimplexCategory.δ (0 : Fin 3)).op (SSet.yonedaEquiv τMap) = (SSet.Edge.id v).edge
    rw [← yonedaEquiv_stdSimplex_map_comp]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ τMap) = (SSet.Edge.id v).edge
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ (pointJoinStdSimplexIso 1).inv =
        simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) := by
      rw [Iso.comp_inv_eq]
      dsimp only [pointJoinStdSimplexIso]
      rw [Iso.trans_hom, ← Category.assoc, simplicialJoinRightInclusion_stdSimplex 0 1,
        SSet.stdSimplex.mapIso_hom, ← Functor.map_comp]
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        SSet.stdSimplex.map (standardJoinRightOperator 0 1 ≫ (eqToIso (by congr 1)).hom)
      congr 1
      ext i; fin_cases i <;> rfl
    dsimp only [τMap]
    rw [← Category.assoc, hδ0, ← underSliceProjection_comp_eq_fixedBaseCone, hγ_proj]
    have hσ0 : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    rw [hσ0, yonedaEquiv_stdSimplex_map_comp]
    change E.obj.σ 0 (SSet.yonedaEquiv (endpointVertex E.obj v)) = E.obj.σ 0 v
    rw [endpointVertex, yonedaEquiv_const0]
  let cs : SSet.Edge.CompStruct α₁ (SSet.Edge.id v) α₂ :=
    { simplex := τ, d₂ := hτ_d2, d₀ := hτ_d0, d₁ := hτ_d1 }
  have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated
  change SSet.Truncated.HomotopyCategory.homMk α₁.toTruncated =
    SSet.Truncated.HomotopyCategory.homMk α₂.toTruncated
  rw [← hcomp]
  change SSet.Truncated.HomotopyCategory.homMk α₁.toTruncated =
    SSet.Truncated.HomotopyCategory.homMk α₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj E.obj) v)
  rw [SSet.Truncated.HomotopyCategory.homMk_id, Category.comp_id]

/-- Every identity edge on a vertex satisfying `P` is a `P`-reflection arrow. -/
theorem isReflectionArrow_id
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) (x : C.obj _⦋0⦌) (hx : P x) :
    IsReflectionArrow C P (SSet.Edge.id x) := by
  refine ⟨hx, ?_⟩
  have : SSet.Quasicategory C.obj := C.property
  let D : SSet.QCat.{u} := fullSubQCat C P
  let i : D ⟶ C := fullSubQCatIncl C P
  let xD : D.obj _⦋0⦌ := ⟨x, (mem_fullSubcomplexOnVertices_zero_iff C.obj P x).2 hx⟩
  let E : SSet.QCat.{u} := underSliceRestricted C P x
  have : SSet.Quasicategory D.obj := D.property
  have : SSet.Quasicategory (underSlice D.obj xD) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection D.obj xD)
  have : SSet.Quasicategory (underSlice C.obj x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection C.obj x)
  have hmem : SSet.Subcomplex.range (underSliceMap i.hom xD) ≤
      fullSubcomplexOnVertices (underSlice C.obj x)
        (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u)) := by
    rintro U _ ⟨z, rfl⟩ k
    have hnat : (underSlice C.obj x).map (SimplexCategory.const ⦋0⦌ U.unop k).op
        ((underSliceMap i.hom xD).app U z) =
        (underSliceMap i.hom xD).app (op ⦋0⦌)
          ((underSlice D.obj xD).map (SimplexCategory.const ⦋0⦌ U.unop k).op z) :=
      (ConcreteCategory.congr_hom
        ((underSliceMap i.hom xD).naturality (SimplexCategory.const ⦋0⦌ U.unop k).op) z).symm
    change P ((underSliceProjection C.obj x).app (op ⦋0⦌)
      ((underSlice C.obj x).map (SimplexCategory.const ⦋0⦌ U.unop k).op
        ((underSliceMap i.hom xD).app U z)))
    rw [hnat]
    have hproj := ConcreteCategory.congr_hom
      (NatTrans.congr_app (underSliceMap_comp_projection i.hom xD) (op ⦋0⦌))
      ((underSlice D.obj xD).map (SimplexCategory.const ⦋0⦌ U.unop k).op z)
    change (underSliceProjection C.obj x).app (op ⦋0⦌)
        ((underSliceMap i.hom xD).app (op ⦋0⦌) _) =
      i.hom.app (op ⦋0⦌) ((underSliceProjection D.obj xD).app (op ⦋0⦌) _) at hproj
    rw [hproj]
    exact (mem_fullSubcomplexOnVertices_zero_iff C.obj P _).1
      ((underSliceProjection D.obj xD).app (op ⦋0⦌) _).property
  let φHom : underSlice D.obj xD ⟶ E.obj := SSet.Subcomplex.lift (underSliceMap i.hom xD) hmem
  let φ : (⟨underSlice D.obj xD, inferInstance⟩ : SSet.QCat.{u}) ⟶ E := ObjectProperty.homMk φHom
  have hprojE_mem : SSet.Subcomplex.range
      ((fullSubcomplexOnVertices (underSlice C.obj x)
        (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))).ι ≫
        underSliceProjection C.obj x) ≤ fullSubcomplexOnVertices C.obj P := by
    rintro U _ ⟨z, rfl⟩ k
    have hnat : C.obj.map (SimplexCategory.const ⦋0⦌ U.unop k).op
        (((fullSubcomplexOnVertices (underSlice C.obj x)
          (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))).ι ≫
          underSliceProjection C.obj x).app U z) =
        (underSliceProjection C.obj x).app (op ⦋0⦌)
          ((underSlice C.obj x).map (SimplexCategory.const ⦋0⦌ U.unop k).op z.1) :=
      (ConcreteCategory.congr_hom
        ((underSliceProjection C.obj x).naturality (SimplexCategory.const ⦋0⦌ U.unop k).op)
        z.1).symm
    change P (C.obj.map (SimplexCategory.const ⦋0⦌ U.unop k).op _)
    rw [hnat]
    exact z.2 k
  let projEHom : E.obj ⟶ D.obj := SSet.Subcomplex.lift _ hprojE_mem
  have hprojE_pb : IsPullback
      (fullSubcomplexOnVertices (underSlice C.obj x)
        (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))).ι
      projEHom (underSliceProjection C.obj x) i.hom := by
    have : Mono i.hom := by
      change Mono (fullSubcomplexOnVertices C.obj P).ι; infer_instance
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ SSet.Subcomplex.lift s.fst (by
        rintro U _ ⟨z, rfl⟩ k
        have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app s.condition (op ⦋0⦌))
          (s.pt.map (SimplexCategory.const ⦋0⦌ U.unop k).op z)
        have hnat1 : (underSlice C.obj x).map (SimplexCategory.const ⦋0⦌ U.unop k).op
            (s.fst.app U z) =
            s.fst.app (op ⦋0⦌) (s.pt.map (SimplexCategory.const ⦋0⦌ U.unop k).op z) :=
          (ConcreteCategory.congr_hom (s.fst.naturality _) z).symm
        change P ((underSliceProjection C.obj x).app (op ⦋0⦌)
          ((underSlice C.obj x).map (SimplexCategory.const ⦋0⦌ U.unop k).op (s.fst.app U z)))
        rw [hnat1]
        change P ((s.fst ≫ underSliceProjection C.obj x).app (op ⦋0⦌) _)
        rw [hcond]
        exact (mem_fullSubcomplexOnVertices_zero_iff C.obj P _).1
          (s.snd.app (op ⦋0⦌) _).property))
      (fun s ↦ SSet.Subcomplex.lift_ι _ _)
      (fun s ↦ by
        apply (cancel_mono i.hom).1
        dsimp only [projEHom, i, fullSubQCatIncl]
        erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι, s.condition]
        rfl)
      (fun s m hm1 _ ↦ by
        apply (cancel_mono (fullSubcomplexOnVertices (underSlice C.obj x)
          (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))).ι).1
        rw [hm1, SSet.Subcomplex.lift_ι])⟩⟩
    exact (SSet.Subcomplex.lift_ι _ hprojE_mem).symm
  have : LeftFibration projEHom := leftFibration_of_isPullback hprojE_pb.flip
  have : Mono i.hom := by
    change Mono (fullSubcomplexOnVertices C.obj P).ι; infer_instance
  have hφ_tri : φHom ≫ projEHom = underSliceProjection D.obj xD := by
    apply (cancel_mono i.hom).1
    dsimp only [φHom, projEHom, i, fullSubQCatIncl]
    erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
    exact underSliceMap_comp_projection i.hom xD
  have hφ_eq : IsBicategoricalEquivalence φ := by
    have : LeftFibration (ObjectProperty.homMk (underSliceProjection D.obj xD) :
        (⟨underSlice D.obj xD, inferInstance⟩ : SSet.QCat.{u}) ⟶ D).hom := by
      change LeftFibration (underSliceProjection D.obj xD); infer_instance
    have : LeftFibration (ObjectProperty.homMk projEHom : E ⟶ D).hom := by
      change LeftFibration projEHom; infer_instance
    refine isBicategoricalEquivalence_of_fiberwise_leftFibration
      (ObjectProperty.homMk (underSliceProjection D.obj xD) :
        (⟨underSlice D.obj xD, inferInstance⟩ : SSet.QCat.{u}) ⟶ D)
      (ObjectProperty.homMk projEHom : E ⟶ D)
      φ hφ_tri ?_
    intro d
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
    have hvd : endpointVertex D.obj d ≫ i.hom = endpointVertex C.obj d.1 := by
      rw [endpointVertex, endpointVertex, SSet.const_comp]
      rfl
    have hpb_d : IsPullback
        (pullback.fst projEHom (endpointVertex D.obj d) ≫
          (fullSubcomplexOnVertices (underSlice C.obj x)
            (fun u ↦ P ((underSliceProjection C.obj x).app (op ⦋0⦌) u))).ι)
        (pullback.snd projEHom (endpointVertex D.obj d))
        (underSliceProjection C.obj x) (endpointVertex C.obj d.1) := by
      have h1 := (IsPullback.of_hasPullback projEHom (endpointVertex D.obj d)).flip
      have h3 := h1.paste_vert hprojE_pb.flip
      simpa only [hvd] using h3.flip
    let eIso : pullback projEHom (endpointVertex D.obj d) ≅ leftMappingSpace C.obj x d.1 :=
      hpb_d.isoPullback
    have : LeftFibration (pullback.snd (underSliceProjection D.obj xD) (endpointVertex D.obj d)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd projEHom (endpointVertex D.obj d)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex (pullback (underSliceProjection D.obj xD) (endpointVertex D.obj d)) :=
      kanComplex_of_leftFibration (pullback.snd (underSliceProjection D.obj xD) (endpointVertex D.obj d))
    have : SSet.KanComplex (pullback projEHom (endpointVertex D.obj d)) :=
      kanComplex_of_leftFibration (pullback.snd projEHom (endpointVertex D.obj d))
    let eIsoQ : (⟨pullback projEHom (endpointVertex D.obj d), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨leftMappingSpace C.obj x d.1, inferInstance⟩ :=
      { hom := ObjectProperty.homMk eIso.hom
        inv := ObjectProperty.homMk eIso.inv
        hom_inv_id := by ext1; exact eIso.hom_inv_id
        inv_hom_id := by ext1; exact eIso.inv_hom_id }
    have hcomp :
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (underSliceProjection D.obj xD) (endpointVertex D.obj d) ≫ φHom)
            (pullback.snd (underSliceProjection D.obj xD) (endpointVertex D.obj d))
            (by rw [Category.assoc, hφ_tri, pullback.condition])) :
          (⟨pullback (underSliceProjection D.obj xD) (endpointVertex D.obj d), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback projEHom (endpointVertex D.obj d), inferInstance⟩) ≫ eIsoQ.hom =
        leftMappingSpaceQCatMap i xD d := by
      ext1
      apply pullback.hom_ext
      · dsimp only [eIsoQ, eIso, leftMappingSpaceQCatMap, leftMappingSpaceMap]
        change (pullback.lift _ _ _ ≫ hpb_d.isoPullback.hom) ≫ _ = pullback.lift _ _ _ ≫ _
        rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc]
        dsimp only [φHom]
        rw [SSet.Subcomplex.lift_ι]
        symm
        exact pullback.lift_fst _ _ _
      · dsimp only [eIsoQ, eIso, leftMappingSpaceQCatMap, leftMappingSpaceMap]
        change (pullback.lift _ _ _ ≫ hpb_d.isoPullback.hom) ≫ _ = pullback.lift _ _ _ ≫ _
        rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
        symm
        exact pullback.lift_snd _ _ _
    have heIso_eq : IsBicategoricalEquivalence eIsoQ.hom :=
      ⟨{ hom := eIsoQ.hom, inv := eIsoQ.inv,
         unit := eqToIso eIsoQ.hom_inv_id.symm,
         counit := eqToIso eIsoQ.inv_hom_id }, rfl⟩
    have hlm : IsBicategoricalEquivalence (leftMappingSpaceQCatMap i xD d) :=
      (endpointFiberQCatMap_isBicategoricalEquivalence_iff_leftMappingSpace i xD d).1
        (fullSubQCat_endpointFiber_isBicategoricalEquivalence C P xD d)
    refine IsBicategoricalEquivalence.of_comp_right heIso_eq ?_
    exact (show _ = leftMappingSpaceQCatMap i xD d from hcomp).symm ▸ hlm
  have hbp : φ.hom.app (op ⦋0⦌) (underSliceBasepoint D.obj xD) =
      underSliceRestrictedVertexOfEdge C P (SSet.Edge.id x) hx := by
    apply Subtype.ext
    change (underSliceMap i.hom xD).app (op ⦋0⦌) (underSliceBasepoint D.obj xD) =
      underSliceVertexOfEdge (SSet.Edge.id x)
    apply SSet.yonedaEquiv.symm.injective
    let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
    let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (Δ[0] : SSet.{u}) a0).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    have h1 : SSet.yonedaEquiv.symm ((underSliceMap i.hom xD).app (op ⦋0⦌) (underSliceBasepoint D.obj xD)) =
        (SSet.yonedaEquiv.symm (underSliceBasepoint D.obj xD) ≫ underSliceMap i.hom xD :
          (Δ[0] : SSet.{u}) ⟶ underSlice C.obj x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hL : forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
          (Δ[0] : SSet.{u}) a0)
          ((SSet.yonedaEquiv (X := underSlice C.obj x)).symm
            ((underSliceMap i.hom xD).app (op ⦋0⦌) (underSliceBasepoint D.obj xD)))).1 =
        SSet.const xD ≫ i.hom := by
      refine (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ underSlice C.obj x ↦
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
            (Δ[0] : SSet.{u}) a0) f).1) h1).trans ?_
      have htr := underSlice_transpose_comp_underSliceMap i.hom xD
        (SSet.yonedaEquiv.symm (underSliceBasepoint D.obj xD))
      refine htr.trans ?_
      congr 1
      unfold underSliceBasepoint underSliceSimplexOfCone
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
      ext U z; rfl
    have hR : forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
          (Δ[0] : SSet.{u}) a0)
          (SSet.yonedaEquiv.symm (underSliceVertexOfEdge (SSet.Edge.id x)))).1 =
        (pointJoinStdSimplexIso 0).hom ≫ SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
      unfold underSliceVertexOfEdge
      dsimp only [F0, a0]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hσ0 : SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hc : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
        Subsingleton.elim _ _
      rw [hc, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
      rfl
    rw [hσ0, ← Category.assoc]
    rw [SSet.const_comp]
    ext U z
    rfl
  have hInitD := (initial_iff_of_isBicategoricalEquivalence φ hφ_eq
    (underSliceBasepoint D.obj xD)).1 (underSliceBasepoint_initial D.obj xD)
  rw [hbp] at hInitD
  exact hInitD

private def qcatHomotopySimplexLocal {A B : SSet.QCat.{u}}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).obj B.obj) _⦋1⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry η)

private def qcatMapVertexLocal {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    ((ihom A.obj).obj B.obj) _⦋0⦌ :=
  SSet.unitHomEquiv _ (MonoidalClosed.curry' f.hom)

private theorem qcatHomotopySimplexLocal_delta_one {A B : SSet.QCat.{u}}
    (f : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom) :
    ((ihom A.obj).obj B.obj).δ 1 (qcatHomotopySimplexLocal η) = qcatMapVertexLocal f := by
  apply EnrichedMappingCylinder.internalHomVertexMap_injective
  exact h0

private theorem qcatHomotopySimplexLocal_delta_zero {A B : SSet.QCat.{u}}
    (g : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom) :
    ((ihom A.obj).obj B.obj).δ 0 (qcatHomotopySimplexLocal η) = qcatMapVertexLocal g := by
  apply EnrichedMappingCylinder.internalHomVertexMap_injective
  exact h1

private def qcatHomotopyEdgeLocal {A B : SSet.QCat.{u}}
    (f g : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom) :
    SSet.Edge (qcatMapVertexLocal f) (qcatMapVertexLocal g) :=
  SSet.Edge.mk (qcatHomotopySimplexLocal η)
    (qcatHomotopySimplexLocal_delta_one f η h0)
    (qcatHomotopySimplexLocal_delta_zero g η h1)

private theorem qcatHomotopySimplexLocal_const {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    qcatHomotopySimplexLocal (CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom) =
      (SSet.Edge.id (qcatMapVertexLocal f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)))
  have hσ : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)) =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
    have h1 : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)) =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (qcatMapVertexLocal f) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv.symm (qcatMapVertexLocal f)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1))) =
        ((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)
      rw [SSet.yonedaEquiv_symm_app]
      rfl
    rw [h1]
    have h2 : SSet.yonedaEquiv.symm (qcatMapVertexLocal f) =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h2, ← Category.assoc]
    congr 1
  rw [hσ, MonoidalClosed.uncurry_natural_left]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    (A.obj ◁ CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) ≫ (ρ_ A.obj).hom ≫ f.hom
  rw [← Category.assoc]
  congr 1

private theorem internalHomPrecomp_app_qcatHomotopySimplexLocal
    {X A B : SSet.QCat.{u}} (L : X ⟶ A) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      qcatHomotopySimplexLocal ((L.hom ▷ (Δ[1] : SSet.{u})) ≫ η) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      ((internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η)) =
      MonoidalClosed.curry η ≫ internalHomPrecomp L.hom B.obj := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecomp, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private theorem ihomMap_app_qcatHomotopySimplexLocal
    {A B Y : SSet.QCat.{u}} (R : B ⟶ Y) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      qcatHomotopySimplexLocal (η ≫ R.hom) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      (((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplexLocal η)) =
      MonoidalClosed.curry η ≫ (ihom A.obj).map R.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]

private theorem castEndpoints_edge_eq_local
    {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

private theorem qcat_base_eqToHom_heq_local
    {A B : SSet.QCat.{u}} {f g : A ⟶ B} (h : f = g) :
    HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom h))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal f))) := by
  subst h
  simp only [eqToHom_refl]
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_id]
  have hid : edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal f)) = 𝟙 _ := by
    dsimp only [edgeHomotopyClass]
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rfl
  exact heq_of_eq hid.symm

private theorem qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom_local
    {X A B : SSet.QCat.{u}} (L : X ⟶ A) {f g : A ⟶ B}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (hfg : L ≫ f = L ≫ g)
    (hconst : (L.hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst X.obj (Δ[1] : SSet.{u}) ≫ (L ≫ f).hom) :
    L ◁ qcatTwoCellOfHomotopy f g η h0 h1 = eqToHom hfg := by
  have hheq : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (L ◁ qcatTwoCellOfHomotopy f g η h0 h1))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal (L ≫ f)))) := by
    refine (qcat_base_whiskerLeft_heq L (qcatTwoCellOfHomotopy f g η h0 h1)).trans ?_
    refine (edgeHomotopyClass_map_heq (qcatHomotopyEdgeLocal f g η h0 h1)
      (internalHomPrecomp L.hom B.obj)).trans ?_
    have hsrc : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertexLocal f) =
        qcatMapVertexLocal (L ≫ f) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    have htgt : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertexLocal g) =
        qcatMapVertexLocal (L ≫ f) := by
      rw [hfg]; apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm
      ((qcatHomotopyEdgeLocal f g η h0 h1).map (internalHomPrecomp L.hom B.obj))).symm.trans ?_
    have hedge : SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((qcatHomotopyEdgeLocal f g η h0 h1).map (internalHomPrecomp L.hom B.obj)) =
        SSet.Edge.id (qcatMapVertexLocal (L ≫ f)) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq_local]
      change (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
        (SSet.Edge.id (qcatMapVertexLocal (L ≫ f))).edge
      rw [internalHomPrecomp_app_qcatHomotopySimplexLocal, hconst, qcatHomotopySimplexLocal_const]
    rw [hedge]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq (hheq.trans (qcat_base_eqToHom_heq_local hfg).symm)

private theorem qcatTwoCellOfHomotopy_whiskerRight_eq_local
    {A B Y : SSet.QCat.{u}} {f g : A ⟶ B} (R : B ⟶ Y)
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (h0R : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      (η ≫ R.hom) = (f ≫ R).hom)
    (h1R : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      (η ≫ R.hom) = (g ≫ R).hom) :
    qcatTwoCellOfHomotopy f g η h0 h1 ▷ R =
      qcatTwoCellOfHomotopy (f ≫ R) (g ≫ R) (η ≫ R.hom) h0R h1R := by
  have hheq : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (qcatTwoCellOfHomotopy f g η h0 h1 ▷ R))
      (edgeHomotopyClass (qcatHomotopyEdgeLocal (f ≫ R) (g ≫ R) (η ≫ R.hom) h0R h1R)) := by
    refine (qcat_base_whiskerRight_heq (qcatTwoCellOfHomotopy f g η h0 h1) R).trans ?_
    refine (edgeHomotopyClass_map_heq (qcatHomotopyEdgeLocal f g η h0 h1)
      ((ihom A.obj).map R.hom)).trans ?_
    have hsrc : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertexLocal f) =
        qcatMapVertexLocal (f ≫ R) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    have htgt : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertexLocal g) =
        qcatMapVertexLocal (g ≫ R) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm
      ((qcatHomotopyEdgeLocal f g η h0 h1).map ((ihom A.obj).map R.hom))).symm.trans ?_
    have hedge : SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((qcatHomotopyEdgeLocal f g η h0 h1).map ((ihom A.obj).map R.hom)) =
        qcatHomotopyEdgeLocal (f ≫ R) (g ≫ R) (η ≫ R.hom) h0R h1R := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq_local]
      exact ihomMap_app_qcatHomotopySimplexLocal R η
    rw [hedge]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq hheq

private theorem internalHomEdgeApp_qcatHomotopyEdgeLocal_edge
    {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (x : A.obj _⦋0⦌) :
    (internalHomEdgeApp (qcatHomotopyEdgeLocal f g η h0 h1) x).edge =
      SSet.yonedaEquiv ((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv A.obj).symm x ▷ (Δ[1] : SSet.{u})) ≫ η) := by
  rw [internalHomEdgeApp, castEndpoints_edge_eq_local]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  have h1' : SSet.yonedaEquiv.symm
      (((qcatHomotopyEdgeLocal f g η h0 h1).map (internalHomEvaluationAtVertex A.obj B.obj x)).edge) =
      MonoidalClosed.curry η ≫ internalHomEvaluationAtVertex A.obj B.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1', internalHomEvaluationAtVertex]
  have hnat : MonoidalClosed.curry η ≫ (λ_ ((ihom A.obj).obj B.obj)).inv =
      (λ_ (Δ[1] : SSet.{u})).inv ≫ (𝟙_ SSet.{u} ◁ MonoidalClosed.curry η) := by
    rw [MonoidalCategory.leftUnitor_inv_naturality]
  rw [← Category.assoc, hnat, Category.assoc]
  congr 1
  rw [← Category.assoc,
    show (𝟙_ SSet.{u} ◁ MonoidalClosed.curry η) ≫
      ((SSet.unitHomEquiv A.obj).symm x ⊗ₘ 𝟙 ((ihom A.obj).obj B.obj)) =
      ((SSet.unitHomEquiv A.obj).symm x ▷ (Δ[1] : SSet.{u})) ≫
        (A.obj ◁ MonoidalClosed.curry η) by
      rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp,
        ← MonoidalCategory.whisker_exchange],
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private theorem isIso_qcatTwoCellOfHomotopy_of_pointwise
    {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (he : ∀ x : A.obj _⦋0⦌, EdgeIsEquivalence (internalHomEdgeApp (qcatHomotopyEdgeLocal f g η h0 h1) x)) :
    IsIso (qcatTwoCellOfHomotopy f g η h0 h1) := by
  let hiso := twoIsoOfInternalHomPointwiseEquivalence (qcatHomotopyEdgeLocal f g η h0 h1) he
  have hEq : qcatTwoCellOfHomotopy f g η h0 h1 = hiso.hom := by
    apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
    rfl
  rw [hEq]
  infer_instance

/-- Construct an edge in `underSlice C.obj x` from a `2`-simplex `σ : Δ[2] ⟶ C.obj` with
`0`-th vertex `x`. Its source is `underSliceVertexOfEdge (d₂ σ)`, its target is
`underSliceVertexOfEdge (d₁ σ)`, and its projection under `underSliceProjection C.obj x`
is `d₀ σ`. -/
private noncomputable def underSliceEdgeOfTwoSimplex
    {C : SSet.QCat.{u}} {x y z : C.obj _⦋0⦌}
    (σ : (Δ[2] : SSet.{u}) ⟶ C.obj)
    (e₂ : SSet.Edge x y) (e₁ : SSet.Edge x z) (e₀ : SSet.Edge y z)
    (hd₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₂.edge)
    (hd₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge)
    (hd₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₀.edge) :
    { α : SSet.Edge (X := underSlice C.obj x)
        (underSliceVertexOfEdge e₂) (underSliceVertexOfEdge e₁) //
      (α.map (underSliceProjection C.obj x)).edge = e₀.edge } := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
  have hleft :
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        ((pointJoinStdSimplexIso 1).hom ≫ σ) = SSet.yonedaEquiv.symm x := by
    have h0' : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        (pointJoinStdSimplexIso 1).hom =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      dsimp only [pointJoinStdSimplexIso]
      rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex 0 1,
        SSet.stdSimplex.mapIso_hom, ← Functor.map_comp]
      change SSet.stdSimplex.map (standardJoinLeftOperator 0 1 ≫ (eqToIso (by congr 1)).hom) =
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
      congr 1
      ext i; fin_cases i; rfl
    rw [← Category.assoc, h0', Category.assoc, hd₂]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.yonedaEquiv.symm e₂.edge) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e₂.src_eq
  let αHom : (Δ[1] : SSet.{u}) ⟶ underSlice C.obj x :=
    (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (Δ[1] : SSet.{u}) a0).symm
      (fixedBaseDayConvolutionMapOfJoin ((pointJoinStdSimplexIso 1).hom ≫ σ)
        (SSet.yonedaEquiv.symm x) hleft)
  have hsrc : (underSlice C.obj x).δ 1 (SSet.yonedaEquiv αHom) = underSliceVertexOfEdge e₂ := by
    apply SSet.yonedaEquiv.symm.injective
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (Δ[0] : SSet.{u}) a0).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    have h1 : SSet.yonedaEquiv.symm ((underSlice C.obj x).δ 1 (SSet.yonedaEquiv αHom)) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ αHom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ αHom)
      rw [yonedaEquiv_stdSimplex_map_comp]
      rfl
    rw [h1]
    rw [underSlice_transpose_precomp]
    dsimp only [αHom]
    unfold underSliceVertexOfEdge
    dsimp only [F0, a0]
    erw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    rw [← Category.assoc, pointJoinStdSimplexIso_naturality_rightCoface 0 (1 : Fin 2),
      Category.assoc]
    exact congrArg ((pointJoinStdSimplexIso 0).hom ≫ ·) hd₂
  have htgt : (underSlice C.obj x).δ 0 (SSet.yonedaEquiv αHom) = underSliceVertexOfEdge e₁ := by
    apply SSet.yonedaEquiv.symm.injective
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C.obj)
      (Δ[0] : SSet.{u}) a0).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    have h1 : SSet.yonedaEquiv.symm ((underSlice C.obj x).δ 0 (SSet.yonedaEquiv αHom)) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ αHom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ αHom)
      rw [yonedaEquiv_stdSimplex_map_comp]
      rfl
    rw [h1]
    rw [underSlice_transpose_precomp]
    dsimp only [αHom]
    unfold underSliceVertexOfEdge
    dsimp only [F0, a0]
    erw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
      forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    rw [← Category.assoc, pointJoinStdSimplexIso_naturality_rightCoface 0 (0 : Fin 2),
      Category.assoc]
    exact congrArg ((pointJoinStdSimplexIso 0).hom ≫ ·) hd₁
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv αHom) hsrc htgt, ?_⟩
  change (underSliceProjection C.obj x).app (op ⦋1⦌) (SSet.yonedaEquiv αHom) = e₀.edge
  apply SSet.yonedaEquiv.symm.injective
  rw [← hd₀]
  have hproj : SSet.yonedaEquiv.symm ((underSliceProjection C.obj x).app (op ⦋1⦌) (SSet.yonedaEquiv αHom)) =
      αHom ≫ underSliceProjection C.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rw [hproj]
  rw [underSliceProjection_comp_eq_fixedBaseCone]
  dsimp only [αHom]
  rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
    ← Category.assoc]
  congr 1
  dsimp only [pointJoinStdSimplexIso]
  rw [Iso.trans_hom, ← Category.assoc, simplicialJoinRightInclusion_stdSimplex 0 1,
    SSet.stdSimplex.mapIso_hom, ← Functor.map_comp]
  change SSet.stdSimplex.map (standardJoinRightOperator 0 1 ≫ (eqToIso (by congr 1)).hom) =
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  congr 1
  ext i; fin_cases i <;> rfl

/-- Packaged reflective adjoint data for a full sub-quasicategory inclusion `fullSubQCatIncl C P`,
exposing the reflector `L`, the adjunction `L ⊣ fullSubQCatIncl C P`, strict retraction
`fullSubQCatIncl C P ≫ L = 𝟙 (fullSubQCat C P)`, and the unit homotopy `H` whose vertex-`x`
component is a `P`-reflection arrow. -/
structure ReflectiveAdjointData (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) where
  reflector : C ⟶ fullSubQCat C P
  adj : Bicategory.Adjunction reflector (fullSubQCatIncl C P)
  incl_comp_reflector : fullSubQCatIncl C P ≫ reflector = 𝟙 (fullSubQCat C P)
  unitHomotopy : C.obj ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj
  unitHomotopy_zero :
    (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ unitHomotopy =
      (𝟙 C : C ⟶ C).hom
  unitHomotopy_one :
    (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ unitHomotopy =
      (reflector ≫ fullSubQCatIncl C P).hom
  unitHomotopy_const :
    ((fullSubQCatIncl C P).hom ▷ (Δ[1] : SSet.{u})) ≫ unitHomotopy =
      CartesianMonoidalCategory.fst (fullSubQCat C P).obj (Δ[1] : SSet.{u}) ≫
        (fullSubQCatIncl C P ≫ 𝟙 C).hom
  unitHomotopy_reflector_pointwise_equiv : ∀ x : C.obj _⦋0⦌,
    EdgeIsEquivalence
      (internalHomEdgeApp
        (qcatHomotopyEdgeLocal (𝟙 C ≫ reflector) ((reflector ≫ fullSubQCatIncl C P) ≫ reflector)
          (unitHomotopy ≫ reflector.hom)
          (by
            rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, unitHomotopy_zero]
            rfl)
          (by
            rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, unitHomotopy_one]
            rfl)) x)
  unitHomotopy_vertex_isReflection : ∀ x : C.obj _⦋0⦌,
    IsReflectionArrow C P
      (internalHomEdgeApp
        (qcatHomotopyEdgeLocal (𝟙 C) (reflector ≫ fullSubQCatIncl C P)
          unitHomotopy unitHomotopy_zero unitHomotopy_one) x)

/-- Construct a reflective left adjoint `L ⊣ fullSubQCatIncl C P` from pointwise existence of
`P`-reflection arrows in `C`. -/
private lemma range_le_fullSubcomplexOnVertices
    {X Y : SSet.{u}} {P : Y _⦋0⦌ → Prop} (f : X ⟶ Y)
    (h : ∀ x : X _⦋0⦌, P (f.app (op ⦋0⦌) x)) :
    SSet.Subcomplex.range f ≤ fullSubcomplexOnVertices Y P := by
  rintro ⟨U⟩ _ ⟨z, rfl⟩ k
  have hnat := (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ U k).op) z).symm
  change Y.map (SimplexCategory.const ⦋0⦌ U k).op (f.app (op U) z) =
    f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ U k).op z) at hnat
  rw [hnat]
  exact h _

noncomputable def reflectiveAdjoint_fullSubQCatIncl_of_reflections
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (hRefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge x y),
      IsReflectionArrow C P e) :
    ReflectiveAdjointData C P := by
  haveI : SSet.Quasicategory C.obj := C.property
  let D : SSet.QCat.{u} := fullSubQCat C P
  let i : D ⟶ C := fullSubQCatIncl C P
  haveI : SSet.Quasicategory D.obj := D.property
  haveI : Mono i.hom := inferInstanceAs (Mono (fullSubcomplexOnVertices C.obj P).ι)
  -- Constant reflection family on `D`: sends `d` to `id (i d)`.
  let constMap : D.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj C.obj :=
    MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)
  have hconst_mem : SSet.Subcomplex.range constMap ≤ reflectionEdgeInternalHom C P := by
    refine range_le_fullSubcomplexOnVertices constMap fun d ↦ ?_
    have hdx : P (i.hom.app (op ⦋0⦌) d) :=
      (mem_fullSubcomplexOnVertices_zero_iff C.obj P _).1 d.property
    have hsim : SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (constMap.app (op ⦋0⦌) d)) =
        (SSet.Edge.id (i.hom.app (op ⦋0⦌) d)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (constMap.app (op ⦋0⦌) d) =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫
            ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv D.obj).symm d) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom := by
        dsimp only [internalHomVertexMap, MonoidalClosed.uncurry']
        have hnatd : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C.obj)).symm (constMap.app (op ⦋0⦌) d) =
            (SSet.unitHomEquiv D.obj).symm d ≫ constMap := by
          exact unitHomEquiv_symm_natural constMap d
        rw [hnatd, MonoidalClosed.uncurry_natural_left]
        dsimp only [constMap]
        rw [MonoidalClosed.uncurry_curry]
      rw [hmap]
      have hsnd : (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv D.obj).symm d) ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ (SSet.unitHomEquiv D.obj).symm d := by
        rw [CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
        congr 1
      rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _), ← Category.assoc (MonoidalCategory.rightUnitor _).inv,
        hsnd, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hσ : CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) =
          SSet.stdSimplex.σ (0 : Fin 1) ≫ CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) := by
        ext U s; rfl
      rw [hσ, Category.assoc]
      change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ _) = _
      rw [yonedaEquiv_stdSimplex_map_comp]
      rw [← unitHomEquiv_symm_natural]
      have hy0 : SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          (SSet.unitHomEquiv C.obj).symm (i.hom.app (op ⦋0⦌) d)) = i.hom.app (op ⦋0⦌) d := by
        change C.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (i.hom.app (op ⦋0⦌) d) = _
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
        simp
      rw [hy0]
      rfl
    have hedge : SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (constMap.app (op ⦋0⦌) d))) =
        SSet.Edge.castEndpoints
          (by
            change C.obj.δ 1 _ = i.hom.app (op ⦋0⦌) d
            rw [hsim]; exact (SSet.Edge.id _).src_eq)
          (by
            change C.obj.δ 0 _ = i.hom.app (op ⦋0⦌) d
            rw [hsim]; exact (SSet.Edge.id _).tgt_eq)
          (SSet.Edge.id (i.hom.app (op ⦋0⦌) d)) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq_local]
      exact hsim
    rw [IsReflectionEdge, hedge]
    exact (isReflectionArrow_id C P (i.hom.app (op ⦋0⦌) d) hdx).castEndpoints _ _
  let constReflD : D.obj ⟶ (reflectionEdgeInternalHom C P : SSet.{u}) :=
    SSet.Subcomplex.lift constMap hconst_mem
  have hsq : CommSq constReflD i.hom (reflectionEdgeEval₀ C P) (𝟙 C.obj) := by
    constructor
    rw [Category.comp_id, reflectionEdgeEval₀, ← Category.assoc, SSet.Subcomplex.lift_ι]
    dsimp only [constMap, internalHomEdgeEval₀, internalHomEvaluationAtVertex]
    have hnat : MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom) ≫
        (MonoidalCategory.leftUnitor ((ihom (Δ[1] : SSet.{u})).obj C.obj)).inv =
        (MonoidalCategory.leftUnitor D.obj).inv ≫
          (𝟙_ SSet.{u} ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) := by
      rw [MonoidalCategory.leftUnitor_inv_naturality]
    change MonoidalClosed.curry _ ≫ (MonoidalCategory.leftUnitor _).inv ≫ _ = i.hom
    rw [← Category.assoc, hnat, Category.assoc,
      ← Category.assoc (𝟙_ SSet.{u} ◁ _),
      show (𝟙_ SSet.{u} ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ⊗ₘ 𝟙 _) =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ▷ D.obj) ≫
          ((Δ[1] : SSet.{u}) ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) by
        rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp,
          ← MonoidalCategory.whisker_exchange],
      Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have hlu : (MonoidalCategory.leftUnitor D.obj).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ▷ D.obj) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj = 𝟙 D.obj := by
      change (MonoidalCategory.leftUnitor D.obj).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ⊗ₘ 𝟙 D.obj) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj = 𝟙 D.obj
      rw [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
      exact (MonoidalCategory.leftUnitor D.obj).inv_hom_id
    rw [Category.assoc (MonoidalCategory.leftUnitor D.obj).inv, hlu, Category.id_comp]
  have hrlp := reflectionEdgeEval₀_mem_monomorphisms_rlp C P hRefl
  have hlift : CommSq.HasLift hsq :=
    hrlp i.hom (MorphismProperty.monomorphisms.infer_property i.hom) |>.sq_hasLift hsq
  refine (fun (rFam : C.obj ⟶ (reflectionEdgeInternalHom C P : SSet.{u}))
      (hrFam_left : i.hom ≫ rFam = constReflD)
      (hrFam_right : rFam ≫ reflectionEdgeEval₀ C P = 𝟙 C.obj) ↦ ?_)
    hlift.exists_lift.some.l hlift.exists_lift.some.fac_left hlift.exists_lift.some.fac_right
  -- Target evaluation lands in `D = fullSubQCat C P`.
  have hL_mem : SSet.Subcomplex.range (rFam ≫ reflectionEdgeEval₁ C P) ≤
      fullSubcomplexOnVertices C.obj P := by
    refine range_le_fullSubcomplexOnVertices (rFam ≫ reflectionEdgeEval₁ C P) fun x ↦ ?_
    have hv : IsReflectionEdge C P (rFam.app (op ⦋0⦌) x).val :=
      (mem_fullSubcomplexOnVertices_zero_iff _ _ _).1 (rFam.app (op ⦋0⦌) x).property
    rcases hv with ⟨hy, _⟩
    have hev : (rFam ≫ reflectionEdgeEval₁ C P).app (op ⦋0⦌) x =
        C.obj.δ 0 (SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (rFam.app (op ⦋0⦌) x).val)) := by
      change (internalHomEdgeEval₁ C.obj).app (op ⦋0⦌) (rFam.app (op ⦋0⦌) x).val = _
      rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex]
      change (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (rFam.app (op ⦋0⦌) x).val).app (op ⦋0⦌)
          stdSimplex1Vertex1 =
        C.obj.map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (rFam.app (op ⦋0⦌) x).val))
      rw [← yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_comp]
      congr 1
      apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
    rw [hev]
    exact hy
  let LHom : C.obj ⟶ D.obj := SSet.Subcomplex.lift (rFam ≫ reflectionEdgeEval₁ C P) hL_mem
  let L : C ⟶ D := ObjectProperty.homMk LHom
  have hLi : (L ≫ i).hom = rFam ≫ reflectionEdgeEval₁ C P :=
    SSet.Subcomplex.lift_ι (rFam ≫ reflectionEdgeEval₁ C P) hL_mem
  have hiL : i ≫ L = 𝟙 D := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono i.hom).1
    change i.hom ≫ (L ≫ i).hom = 𝟙 D.obj ≫ i.hom
    rw [hLi, Category.id_comp, ← Category.assoc, hrFam_left,
      reflectionEdgeEval₁, ← Category.assoc, SSet.Subcomplex.lift_ι]
    dsimp only [constMap, internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    have hnat : MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom) ≫
        (MonoidalCategory.leftUnitor ((ihom (Δ[1] : SSet.{u})).obj C.obj)).inv =
        (MonoidalCategory.leftUnitor D.obj).inv ≫
          (𝟙_ SSet.{u} ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) := by
      rw [MonoidalCategory.leftUnitor_inv_naturality]
    rw [← Category.assoc, hnat, Category.assoc,
      ← Category.assoc (𝟙_ SSet.{u} ◁ _),
      show (𝟙_ SSet.{u} ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 _) =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ▷ D.obj) ≫
          ((Δ[1] : SSet.{u}) ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj ≫ i.hom)) by
        rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp,
          ← MonoidalCategory.whisker_exchange],
      Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    have hlu : (MonoidalCategory.leftUnitor D.obj).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ▷ D.obj) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj = 𝟙 D.obj := by
      change (MonoidalCategory.leftUnitor D.obj).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 D.obj) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) D.obj = 𝟙 D.obj
      rw [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
      exact (MonoidalCategory.leftUnitor D.obj).inv_hom_id
    rw [Category.assoc (MonoidalCategory.leftUnitor D.obj).inv, hlu, Category.id_comp]
  -- Homotopy `H : C.obj ⊗ Δ[1] ⟶ C.obj` from `𝟙 C` to `L ≫ i`, constant on `D`.
  let H : C.obj ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj :=
    (β_ C.obj (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry (rFam ≫ (reflectionEdgeInternalHom C P).ι)
  have h0_eq : EnrichedMappingCylinder.standardIntervalZero =
      (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
    apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
    rw [Equiv.apply_symm_apply]; rfl
  have h1_eq : EnrichedMappingCylinder.standardIntervalOne =
      (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 := by
    apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
    rw [Equiv.apply_symm_apply]; rfl
  have hH_eval : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      (ρ_ C.obj).inv ≫ (C.obj ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v) ≫ H =
        rFam ≫ (reflectionEdgeInternalHom C P).ι ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) C.obj v := by
    intro v
    dsimp only [H, internalHomEvaluationAtVertex]
    have hbr : (C.obj ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v) ≫
        (β_ C.obj (Δ[1] : SSet.{u})).hom =
        (β_ C.obj (𝟙_ SSet.{u})).hom ≫
          ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v ▷ C.obj) := by
      rw [BraidedCategory.braiding_naturality_right]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (ρ_ C.obj).inv, hbr,
      ← Category.assoc (ρ_ C.obj).inv,
      show (ρ_ C.obj).inv ≫ (β_ C.obj (𝟙_ SSet.{u})).hom = (MonoidalCategory.leftUnitor C.obj).inv by
        apply CartesianMonoidalCategory.hom_ext <;> simp]
    rw [MonoidalClosed.uncurry_eq]
    have hnat : (rFam ≫ (reflectionEdgeInternalHom C P).ι) ≫
        (MonoidalCategory.leftUnitor ((ihom (Δ[1] : SSet.{u})).obj C.obj)).inv =
        (MonoidalCategory.leftUnitor C.obj).inv ≫
          (𝟙_ SSet.{u} ◁ (rFam ≫ (reflectionEdgeInternalHom C P).ι)) := by
      rw [MonoidalCategory.leftUnitor_inv_naturality]
    rw [← Category.assoc rFam, ← Category.assoc (rFam ≫ _), hnat, Category.assoc,
      Category.assoc (MonoidalCategory.leftUnitor C.obj).inv]
    congr 1
  have hH0 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H =
      (𝟙 C : C ⟶ C).hom := by
    rw [h0_eq, hH_eval stdSimplex1Vertex0]
    exact hrFam_right
  have hH1 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H =
      (L ≫ i).hom := by
    rw [h1_eq, hH_eval stdSimplex1Vertex1, hLi]
    rfl
  have hH_const : (i.hom ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst D.obj (Δ[1] : SSet.{u}) ≫ (i ≫ 𝟙 C).hom := by
    dsimp only [H]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hrFam_left,
      SSet.Subcomplex.lift_ι]
    dsimp only [constMap]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    ext U s
    rfl
  let η : 𝟙 C ⟶ L ≫ i := qcatTwoCellOfHomotopy (𝟙 C) (L ≫ i) H hH0 hH1
  let ε : i ≫ L ⟶ 𝟙 D := eqToHom hiL
  -- Right triangle holds strictly because `H` is constant on `D` and `ε = eqToHom hiL`.
  have hrightTri : Bicategory.rightZigzag η ε =
      (Bicategory.rightUnitor i).hom ≫ (Bicategory.leftUnitor i).inv := by
    dsimp only [Bicategory.rightZigzag]
    have hiη : i ◁ η = eqToHom (by rw [Category.comp_id, ← Category.assoc, hiL, Category.id_comp]) :=
      qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom_local i H hH0 hH1
        (by rw [Category.comp_id, ← Category.assoc, hiL, Category.id_comp]) hH_const
    rw [hiη]
    dsimp only [ε]
    rw [Bicategory.eqToHom_whiskerRight]
    change eqToHom _ ≫ eqToHom (Category.assoc i L i).symm ≫ eqToHom _ =
      eqToHom (Category.comp_id i) ≫ eqToHom (Category.id_comp i).symm
    simp only [eqToHom_trans]
  -- At each `x : C.obj _⦋0⦌`, the vertex-`x` edge of `H` is a `P`-reflection arrow.
  have hH_refl : ∀ x : C.obj _⦋0⦌,
      IsReflectionArrow C P
        (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x) := by
    intro x
    have hv : IsReflectionEdge C P (rFam.app (op ⦋0⦌) x).val :=
      (mem_fullSubcomplexOnVertices_zero_iff _ _ _).1 (rFam.app (op ⦋0⦌) x).property
    have hedge : (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x).edge =
        SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (rFam.app (op ⦋0⦌) x).val) := by
      rw [internalHomEdgeApp_qcatHomotopyEdgeLocal_edge]
      congr 1
      dsimp only [H, internalHomVertexMap]
      rw [← Category.assoc ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u})),
        BraidedCategory.braiding_naturality_left, Category.assoc,
        ← MonoidalClosed.uncurry_natural_left]
      have hx_rFam : (SSet.unitHomEquiv C.obj).symm x ≫ rFam ≫ (reflectionEdgeInternalHom C P).ι =
          (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C.obj)).symm (rFam.app (op ⦋0⦌) x).val := by
        exact (unitHomEquiv_symm_natural (rFam ≫ (reflectionEdgeInternalHom C P).ι) x).symm
      rw [hx_rFam]
      rw [← Category.assoc,
        show (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫ (β_ (𝟙_ SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (ρ_ (Δ[1] : SSet.{u})).inv by apply CartesianMonoidalCategory.hom_ext <;> simp]
      rfl
    have hEqEdge : internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x =
        SSet.Edge.castEndpoints
          (by
            rw [← hedge]; exact (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x).src_eq.symm)
          (by
            rw [← hedge]; exact (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x).tgt_eq.symm)
          (SSet.Edge.mk' (SSet.yonedaEquiv
            (internalHomVertexMap (Δ[1] : SSet.{u}) C.obj (rFam.app (op ⦋0⦌) x).val))) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq_local]
      exact hedge
    rw [hEqEdge]
    exact hv.castEndpoints _ _
  -- Left zigzag is invertible: `η ▷ L` is pointwise an equivalence in `D`.
  have hH0L : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      (H ≫ L.hom) = (𝟙 C ≫ L).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, hH0]
    rfl
  have hH1L : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      (H ≫ L.hom) = ((L ≫ i) ≫ L).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, hH1]
    rfl
  have hηL_pw : ∀ x : C.obj _⦋0⦌,
      EdgeIsEquivalence
        (internalHomEdgeApp
          (qcatHomotopyEdgeLocal (𝟙 C ≫ L) ((L ≫ i) ≫ L) (H ≫ L.hom) hH0L hH1L) x) := by
    intro x
    -- Test equivalence in `D` via `i : D ⟶ C`.
    rw [fullSubcomplexOnVertices_edgeIsEquivalence_iff]
    let ηx : SSet.Edge x (mapVertex (L ≫ i) x) :=
      internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (L ≫ i) H hH0 hH1) x
    let y : C.obj _⦋0⦌ := mapVertex (L ≫ i) x
    have hηx_refl : IsReflectionArrow C P ηx := hH_refl x
    rcases hηx_refl with ⟨hy, hInit⟩
    let eLxC : SSet.Edge y y :=
      SSet.Edge.castEndpoints
        (by rfl)
        (by
          change (L ≫ i).hom.app (op ⦋0⦌) x = (((L ≫ i) ≫ L) ≫ i).hom.app (op ⦋0⦌) x
          rw [Category.assoc L i L, hiL, Category.comp_id])
        ((internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C ≫ L) ((L ≫ i) ≫ L) (H ≫ L.hom) hH0L hH1L) x).map i.hom)
    suffices hEqv : EdgeIsEquivalence eLxC by
      have hEqv' := hEqv.castEndpoints
        (by change i.hom.app (op ⦋0⦌) (mapVertex (𝟙 C ≫ L) x) = y; rfl)
        (by
          change i.hom.app (op ⦋0⦌) (mapVertex ((L ≫ i) ≫ L) x) = y
          change (((L ≫ i) ≫ L) ≫ i).hom.app (op ⦋0⦌) x = (L ≫ i).hom.app (op ⦋0⦌) x
          rw [Category.assoc L i L, hiL, Category.comp_id])
      have hEqEdge : SSet.Edge.castEndpoints
          (by change i.hom.app (op ⦋0⦌) (mapVertex (𝟙 C ≫ L) x) = y; rfl)
          (by
            change i.hom.app (op ⦋0⦌) (mapVertex ((L ≫ i) ≫ L) x) = y
            change (((L ≫ i) ≫ L) ≫ i).hom.app (op ⦋0⦌) x = (L ≫ i).hom.app (op ⦋0⦌) x
            rw [Category.assoc L i L, hiL, Category.comp_id]) eLxC =
          (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C ≫ L) ((L ≫ i) ≫ L) (H ≫ L.hom) hH0L hH1L) x).map i.hom := by
        apply SSet.Edge.ext
        rw [castEndpoints_edge_eq_local, castEndpoints_edge_eq_local]
      change EdgeIsEquivalence ((internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C ≫ L) ((L ≫ i) ≫ L) (H ≫ L.hom) hH0L hH1L) x).map i.hom)
      rw [← hEqEdge]
      exact hEqv'
    -- Construct the square `S = (ηx ▷ Δ[1]) ≫ H : Δ[1] ⊗ Δ[1] ⟶ C.obj`.
    have hηx_hom : SSet.yonedaEquiv.symm ηx.edge =
        (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u})) ≫ H := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact internalHomEdgeApp_qcatHomotopyEdgeLocal_edge H hH0 hH1 x
    let S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj :=
      (SSet.yonedaEquiv.symm ηx.edge ▷ (Δ[1] : SSet.{u})) ≫ H
    -- Two 2-simplices of `Δ[1] ⊗ Δ[1]`:
    -- `τ₁`: `(0,0) → (1,0) → (1,1)`
    -- `τ₂`: `(0,0) → (0,1) → (1,1)`
    let p10 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩
    let p01 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩
    let τ₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (SSet.stdSimplex.map p10) (SSet.stdSimplex.map p01)
    let τ₂ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (SSet.stdSimplex.map p01) (SSet.stdSimplex.map p10)
    let diagHom : (Δ[1] : SSet.{u}) ⟶ C.obj :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ S
    -- Compute the 3 faces of `τ₁ ≫ S` and `τ₂ ≫ S`.
    have hτ₁_d₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ (τ₁ ≫ S) = SSet.yonedaEquiv.symm ηx.edge := by
      rw [← Category.assoc]
      have hfac : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ₁ =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
            show ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) =
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) by
              simp [CartesianMonoidalCategory.whiskerLeft_fst]]
          change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map p10 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (2 : Fin 3) ≫ p10 = 𝟙 ⦋1⦌ := by
            ext i; fin_cases i <;> rfl
          rw [hp, CategoryTheory.Functor.map_id]
          exact (ρ_ (Δ[1] : SSet.{u})).inv_hom_id.symm
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
          change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map p01 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (2 : Fin 3) ≫ p01 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
              SimplexCategory.δ (1 : Fin 2) := by
            ext i; fin_cases i <;> rfl
          rw [hp, SSet.stdSimplex.map_comp]
          ext U s; rfl
      rw [hfac, Category.assoc]
      dsimp only [S]
      rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc,
        ← Category.assoc (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, hH0]
      exact Category.comp_id _
    have hτ₁_d₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ (τ₁ ≫ S) = diagHom := by
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.stdSimplex.map p10 = 𝟙 _
        rw [← SSet.stdSimplex.map_comp]
        have hp : SimplexCategory.δ (1 : Fin 3) ≫ p10 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
        rw [hp, CategoryTheory.Functor.map_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.stdSimplex.map p01 = 𝟙 _
        rw [← SSet.stdSimplex.map_comp]
        have hp : SimplexCategory.δ (1 : Fin 3) ≫ p01 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
        rw [hp, CategoryTheory.Functor.map_id]
    have hτ₁_d₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ (τ₁ ≫ S) = SSet.yonedaEquiv.symm (SSet.Edge.id y).edge := by
      rw [← Category.assoc]
      have hfac : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ₁ =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ (EnrichedMappingCylinder.standardIntervalOne ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc]
          change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.stdSimplex.map p10 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (0 : Fin 3) ≫ p10 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
              SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
          rw [hp, SSet.stdSimplex.map_comp]
          ext U s; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
            show (EnrichedMappingCylinder.standardIntervalOne ▷ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) =
              CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) by
              simp [CartesianMonoidalCategory.whiskerRight_snd]]
          change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.stdSimplex.map p01 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (0 : Fin 3) ≫ p01 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
          rw [hp, CategoryTheory.Functor.map_id]
          exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id.symm
      rw [hfac, Category.assoc]
      dsimp only [S]
      rw [← Category.assoc (EnrichedMappingCylinder.standardIntervalOne ▷ _),
        ← MonoidalCategory.comp_whiskerRight]
      have h1y : EnrichedMappingCylinder.standardIntervalOne ≫ SSet.yonedaEquiv.symm ηx.edge =
          (SSet.unitHomEquiv D.obj).symm (L.hom.app (op ⦋0⦌) x) ≫ i.hom := by
        apply (SSet.unitHomEquiv C.obj).injective
        rw [← unitHomEquiv_symm_natural, Equiv.apply_symm_apply, h1_eq]
        change C.obj.map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op ηx.edge =
          (L ≫ i).hom.app (op ⦋0⦌) x
        rw [show SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} = SimplexCategory.δ (0 : Fin 2) by
          ext k; fin_cases k; rfl]
        exact ηx.tgt_eq
      rw [h1y, MonoidalCategory.comp_whiskerRight, Category.assoc, hH_const]
      rw [← Category.assoc ((SSet.unitHomEquiv D.obj).symm _ ▷ _),
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
        ← Category.assoc (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv]
      have hlfst : (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
          CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) =
          SSet.stdSimplex.σ (0 : Fin 1) ≫ CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) := by
        ext U s; rfl
      rw [hlfst, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ _) = _
      rw [yonedaEquiv_stdSimplex_map_comp]
      have hi1 : (i ≫ 𝟙 C).hom = i.hom := by simp
      rw [hi1, ← unitHomEquiv_symm_natural]
      have hy0 : SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          (SSet.unitHomEquiv C.obj).symm (i.hom.app (op ⦋0⦌) (L.hom.app (op ⦋0⦌) x))) =
          i.hom.app (op ⦋0⦌) (L.hom.app (op ⦋0⦌) x) := by
        change C.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
        simp
      rw [hy0]
      rfl
    have hτ₂_d₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ (τ₂ ≫ S) = SSet.yonedaEquiv.symm ηx.edge := by
      rw [← Category.assoc]
      have hfac : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ₂ =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ (EnrichedMappingCylinder.standardIntervalZero ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc]
          change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map p01 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (2 : Fin 3) ≫ p01 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
              SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i <;> rfl
          rw [hp, SSet.stdSimplex.map_comp]
          ext U s; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
            show (EnrichedMappingCylinder.standardIntervalZero ▷ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) =
              CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) by
              simp [CartesianMonoidalCategory.whiskerRight_snd]]
          change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.stdSimplex.map p10 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (2 : Fin 3) ≫ p10 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
          rw [hp, CategoryTheory.Functor.map_id]
          exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id.symm
      rw [hfac, Category.assoc]
      dsimp only [S]
      rw [← Category.assoc (EnrichedMappingCylinder.standardIntervalZero ▷ _),
        ← MonoidalCategory.comp_whiskerRight]
      have h0x : EnrichedMappingCylinder.standardIntervalZero ≫ SSet.yonedaEquiv.symm ηx.edge =
          (SSet.unitHomEquiv C.obj).symm x := by
        apply (SSet.unitHomEquiv C.obj).injective
        rw [Equiv.apply_symm_apply, h0_eq]
        change C.obj.map (SSet.stdSimplex.objEquiv stdSimplex1Vertex0).op ηx.edge = x
        rw [show SSet.stdSimplex.objEquiv stdSimplex1Vertex0.{u} = SimplexCategory.δ (1 : Fin 2) by
          ext k; fin_cases k; rfl]
        exact ηx.src_eq
      rw [h0x, ← hηx_hom]
    have hτ₂_d₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ (τ₂ ≫ S) = diagHom := by
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.stdSimplex.map p01 = 𝟙 _
        rw [← SSet.stdSimplex.map_comp]
        have hp : SimplexCategory.δ (1 : Fin 3) ≫ p01 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
        rw [hp, CategoryTheory.Functor.map_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.stdSimplex.map p10 = 𝟙 _
        rw [← SSet.stdSimplex.map_comp]
        have hp : SimplexCategory.δ (1 : Fin 3) ≫ p10 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
        rw [hp, CategoryTheory.Functor.map_id]
    have hτ₂_d₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ (τ₂ ≫ S) = SSet.yonedaEquiv.symm eLxC.edge := by
      rw [← Category.assoc]
      have hfac : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ₂ =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
            show ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) =
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) by
              simp [CartesianMonoidalCategory.whiskerLeft_fst]]
          change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.stdSimplex.map p01 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (0 : Fin 3) ≫ p01 = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
          rw [hp, CategoryTheory.Functor.map_id]
          exact (ρ_ (Δ[1] : SSet.{u})).inv_hom_id.symm
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
          change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.stdSimplex.map p10 = _
          rw [← SSet.stdSimplex.map_comp]
          have hp : SimplexCategory.δ (0 : Fin 3) ≫ p10 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
              SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
          rw [hp, SSet.stdSimplex.map_comp]
          ext U s; rfl
      rw [hfac, Category.assoc]
      dsimp only [S]
      rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc,
        ← Category.assoc (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, hH1]
      rw [hηx_hom, Category.assoc, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [eLxC]
      rw [castEndpoints_edge_eq_local]
      change _ = i.hom.app (op ⦋1⦌) (internalHomEdgeApp _ x).edge
      rw [internalHomEdgeApp_qcatHomotopyEdgeLocal_edge]
      rw [← SSet.yonedaEquiv_comp]
      congr 1
    let diagEdge : SSet.Edge x y := SSet.Edge.mk (SSet.yonedaEquiv diagHom)
      (by
        have hsrc : SSet.stdSimplex.δ (1 : Fin 2) ≫ diagHom =
            SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ηx.edge := by
          have hdd : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
              SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
              SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            congr 1; ext i; fin_cases i; rfl
          rw [← hτ₁_d₁, ← hτ₁_d₂]
          simp only [← Category.assoc]
          rw [hdd]
        have := congrArg SSet.yonedaEquiv hsrc
        change C.obj.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv diagHom) = x
        rw [← yonedaEquiv_stdSimplex_map_comp]
        refine this.trans ?_
        change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          SSet.yonedaEquiv.symm ηx.edge) = x
        rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
        exact ηx.src_eq)
      (by
        have htgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ diagHom =
            SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.Edge.id y).edge := by
          have hdd : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
              SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
              SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k; rfl)
          rw [← hτ₁_d₁, ← hτ₁_d₀]
          simp only [← Category.assoc]
          rw [hdd]
        have := congrArg SSet.yonedaEquiv htgt
        change C.obj.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv diagHom) = y
        rw [← yonedaEquiv_stdSimplex_map_comp]
        refine this.trans ?_
        change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          SSet.yonedaEquiv.symm (SSet.Edge.id y).edge) = y
        rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
        exact (SSet.Edge.id y).tgt_eq)
    have hdiagHom : SSet.yonedaEquiv.symm diagEdge.edge = diagHom :=
      Equiv.symm_apply_apply SSet.yonedaEquiv diagHom
    -- Build the two parallel edges in `E = underSliceRestricted C P x`.
    let a₁ := underSliceEdgeOfTwoSimplex (τ₁ ≫ S) ηx diagEdge (SSet.Edge.id y)
      hτ₁_d₂ (hτ₁_d₁.trans hdiagHom.symm) hτ₁_d₀
    let a₂ := underSliceEdgeOfTwoSimplex (τ₂ ≫ S) ηx diagEdge eLxC
      hτ₂_d₂ (hτ₂_d₁.trans hdiagHom.symm) hτ₂_d₀
    let E := underSliceRestricted C P x
    let u₀ : E.obj _⦋0⦌ := underSliceRestrictedVertexOfEdge C P ηx hy
    let u₁ : E.obj _⦋0⦌ := underSliceRestrictedVertexOfEdge C P diagEdge hy
    let liftEdge : ∀ (a : SSet.Edge (X := underSlice C.obj x)
        (underSliceVertexOfEdge ηx) (underSliceVertexOfEdge diagEdge)),
        SSet.Edge (X := E.obj) u₀ u₁ := fun a ↦
      SSet.Edge.mk
        ⟨a.edge, fun k ↦ by
          fin_cases k
          · dsimp only
            rw [show SimplexCategory.const ⦋0⦌ (Opposite.unop (op ⦋1⦌)) ⟨0, by decide⟩ =
              SimplexCategory.δ (1 : Fin 2) by ext i; fin_cases i; rfl]
            change P ((underSliceProjection C.obj x).app (op ⦋0⦌) ((underSlice C.obj x).δ 1 a.edge))
            rw [a.src_eq, underSliceProjection_underSliceVertexOfEdge]; exact hy
          · dsimp only
            rw [show SimplexCategory.const ⦋0⦌ (Opposite.unop (op ⦋1⦌)) ⟨1, by decide⟩ =
              SimplexCategory.δ (0 : Fin 2) by ext i; fin_cases i; rfl]
            change P ((underSliceProjection C.obj x).app (op ⦋0⦌) ((underSlice C.obj x).δ 0 a.edge))
            rw [a.tgt_eq, underSliceProjection_underSliceVertexOfEdge]; exact hy⟩
        (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq)
    let α₁ : SSet.Edge (X := E.obj) u₀ u₁ := liftEdge a₁.1
    let α₂ : SSet.Edge (X := E.obj) u₀ u₁ := liftEdge a₂.1
    have hho_eq : edgeHomotopyClass α₁ = edgeHomotopyClass α₂ :=
      edgeHomotopyClass_eq_of_initialUnderSlice u₀ hInit α₁ α₂
    let projE : E.obj ⟶ C.obj :=
      (fullSubcomplexOnVertices (underSlice C.obj x) _).ι ≫ underSliceProjection C.obj x
    have hmap_eq := congrArg (SSet.hoFunctor.map projE).toFunctor.map hho_eq
    have h1_heq : HEq ((SSet.hoFunctor.map projE).toFunctor.map (edgeHomotopyClass α₁))
        (edgeHomotopyClass (SSet.Edge.id y)) := by
      refine (edgeHomotopyClass_map_heq α₁ projE).trans ?_
      have hs : projE.app (op ⦋0⦌) u₀ = y := underSliceProjection_underSliceVertexOfEdge ηx
      have ht : projE.app (op ⦋0⦌) u₁ = y := underSliceProjection_underSliceVertexOfEdge diagEdge
      refine (edgeHomotopyClass_castEndpoints_heq hs.symm ht.symm (α₁.map projE)).symm.trans ?_
      have hedge : SSet.Edge.castEndpoints hs.symm ht.symm (α₁.map projE) = SSet.Edge.id y := by
        apply SSet.Edge.ext
        rw [castEndpoints_edge_eq_local]
        dsimp only [α₁, liftEdge, projE, SSet.Edge.map]
        exact a₁.2
      rw [hedge]
    have h2_heq : HEq ((SSet.hoFunctor.map projE).toFunctor.map (edgeHomotopyClass α₂))
        (edgeHomotopyClass eLxC) := by
      refine (edgeHomotopyClass_map_heq α₂ projE).trans ?_
      have hs : projE.app (op ⦋0⦌) u₀ = y := underSliceProjection_underSliceVertexOfEdge ηx
      have ht : projE.app (op ⦋0⦌) u₁ = y := underSliceProjection_underSliceVertexOfEdge diagEdge
      refine (edgeHomotopyClass_castEndpoints_heq hs.symm ht.symm (α₂.map projE)).symm.trans ?_
      have hedge : SSet.Edge.castEndpoints hs.symm ht.symm (α₂.map projE) = eLxC := by
        apply SSet.Edge.ext
        rw [castEndpoints_edge_eq_local]
        dsimp only [α₂, liftEdge, projE, SSet.Edge.map]
        exact a₂.2
      rw [hedge]
    have hEqClass : edgeHomotopyClass (SSet.Edge.id y) = edgeHomotopyClass eLxC :=
      eq_of_heq (h1_heq.symm.trans ((heq_of_eq hmap_eq).trans h2_heq))
    change IsIso (edgeHomotopyClass eLxC)
    rw [← hEqClass]
    have hid : edgeHomotopyClass (SSet.Edge.id y) = 𝟙 _ := by
      dsimp only [edgeHomotopyClass]
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
      rfl
    rw [hid]
    infer_instance
  have hηL_iso : IsIso (η ▷ L) := by
    rw [qcatTwoCellOfHomotopy_whiskerRight_eq_local L H hH0 hH1 hH0L hH1L]
    exact isIso_qcatTwoCellOfHomotopy_of_pointwise _ _ _ hηL_pw
  have hleftIso : IsIso (Bicategory.leftZigzag η ε) := by
    have : IsIso (η ▷ L) := hηL_iso
    have : IsIso ε := inferInstanceAs (IsIso (eqToHom hiL))
    have : IsIso (L ◁ ε) := inferInstance
    change IsIso ((η ▷ L) ≫ (Bicategory.associator L i L).hom ≫ (L ◁ ε))
    infer_instance
  exact
    { reflector := L
      adj := adjunction_of_rightTriangle_and_isIso_leftZigzag η ε hrightTri hleftIso
      incl_comp_reflector := hiL
      unitHomotopy := H
      unitHomotopy_zero := hH0
      unitHomotopy_one := hH1
      unitHomotopy_const := hH_const
      unitHomotopy_reflector_pointwise_equiv := hηL_pw
      unitHomotopy_vertex_isReflection := hH_refl }

/-- **Reflective sub-quasicategory adjoint criterion**: if every vertex `x` of `C` admits a
`P`-reflection arrow `e : x ⟶ y`, then the full sub-quasicategory inclusion
`fullSubQCatIncl C P : fullSubQCat C P ⟶ C` is a right adjoint (`Bicategory.IsRightAdjoint`). -/
theorem isRightAdjoint_fullSubQCatIncl_of_reflections
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (hRefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge x y),
      IsReflectionArrow C P e) :
    Bicategory.IsRightAdjoint (fullSubQCatIncl C P) :=
  let data := reflectiveAdjoint_fullSubQCatIncl_of_reflections C P hRefl
  ⟨data.reflector, data.adj⟩

/-- A `P`-coreflection arrow `e : y ⟶ x` in `C` is a `P`-reflection arrow `edgeOp e : x ⟶ y`
in `opQCat C`. -/
def IsCoreflectionArrow (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    {x y : C.obj _⦋0⦌} (e : SSet.Edge y x) : Prop :=
  IsReflectionArrow (opQCat C) P (edgeOp e)

/-- Coreflective adjoint data for a full sub-quasicategory inclusion `fullSubQCatIncl C P`,
exposing the coreflector `R`, the adjunction `fullSubQCatIncl C P ⊣ R`, strict retraction
`fullSubQCatIncl C P ≫ R = 𝟙 (fullSubQCat C P)`, and the counit homotopy `K` whose vertex-`x`
component is a `P`-coreflection arrow. -/
structure CoreflectiveAdjointData (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop) where
  coreflector : C ⟶ fullSubQCat C P
  adj : Bicategory.Adjunction (fullSubQCatIncl C P) coreflector
  incl_comp_coreflector : fullSubQCatIncl C P ≫ coreflector = 𝟙 (fullSubQCat C P)
  counitHomotopy : C.obj ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj
  counitHomotopy_zero :
    (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ counitHomotopy =
      (coreflector ≫ fullSubQCatIncl C P).hom
  counitHomotopy_one :
    (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ counitHomotopy =
      (𝟙 C : C ⟶ C).hom
  counitHomotopy_vertex_isCoreflection : ∀ x : C.obj _⦋0⦌,
    IsCoreflectionArrow C P
      (internalHomEdgeApp
        (qcatHomotopyEdgeLocal (coreflector ≫ fullSubQCatIncl C P) (𝟙 C)
          counitHomotopy counitHomotopy_zero counitHomotopy_one) x)

private def unopHom {X Y : SSet.{u}} (f : X.op ⟶ Y.op) : X ⟶ Y :=
  (SSet.opFunctorCompOpFunctorIso.app X).inv ≫
    SSet.opFunctor.map f ≫
    (SSet.opFunctorCompOpFunctorIso.app Y).hom

private lemma unopHom_comp {X Y Z : SSet.{u}} (f : X.op ⟶ Y.op) (g : Y.op ⟶ Z.op) :
    unopHom (f ≫ g) = unopHom f ≫ unopHom g := by
  simp [unopHom]

private lemma unopHom_id (X : SSet.{u}) : unopHom (𝟙 X.op) = 𝟙 X := by
  simp [unopHom]

private lemma unopHom_opFunctor_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    unopHom (SSet.opFunctor.map f) = f := by
  dsimp only [unopHom]
  have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality f
  change (SSet.opFunctorCompOpFunctorIso.app X).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.map f) =
      f ≫ (SSet.opFunctorCompOpFunctorIso.app Y).inv at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma opFunctor_map_unopHom {X Y : SSet.{u}} (f : X.op ⟶ Y.op) :
    SSet.opFunctor.map (unopHom f) = f := by
  let _ : SSet.opFunctor.{u}.Faithful := (SSet.opEquivalence.{u}).faithful_functor
  apply SSet.opFunctor.map_injective
  ext U s
  rfl

private lemma yonedaEquiv_stdSimplex_opIso_inv_comp_opFunctor_map {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f) =
      SSet.yonedaEquiv f := by
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋1⦌) (SSet.stdSimplex.opObjEquiv.{u, u}.symm
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = f.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  congr 1
  apply SSet.stdSimplex.ext
  intro k; fin_cases k <;> rfl

private def opFullSubcomplexIso (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    (fullSubcomplexOnVertices X P : SSet.{u}).op ≅ (fullSubcomplexOnVertices X.op P : SSet.{u}) where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.val, fun k ↦ by
        have hk := s.property (Fin.rev k)
        change P (X.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop k)).op s.val)
        rw [show SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop k) =
          SimplexCategory.const ⦋0⦌ U.unop (Fin.rev k) by ext i; fin_cases i; rfl]
        exact hk⟩
      naturality := fun _ _ _ ↦ by ext s; rfl }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.val, fun k ↦ by
        have hk := s.property (Fin.rev k)
        change P (X.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop (Fin.rev k))).op s.val) at hk
        rw [show SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop (Fin.rev k)) =
          SimplexCategory.const ⦋0⦌ U.unop k by
            ext i; fin_cases i; simp] at hk
        exact hk⟩
      naturality := fun _ _ _ ↦ by ext s; rfl }
  hom_inv_id := by ext U s; rfl
  inv_hom_id := by ext U s; rfl

private lemma opFullSubcomplexIso_hom_ι (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    (opFullSubcomplexIso X P).hom ≫ (fullSubcomplexOnVertices X.op P).ι =
      SSet.opFunctor.map (fullSubcomplexOnVertices X P).ι := by
  ext U s; rfl

private lemma opFullSubcomplexIso_inv_ι (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    (opFullSubcomplexIso X P).inv ≫ SSet.opFunctor.map (fullSubcomplexOnVertices X P).ι =
      (fullSubcomplexOnVertices X.op P).ι := by
  ext U s; rfl

private lemma stdSimplex1_opIso_hom_zero :
    SSet.opFunctor.map EnrichedMappingCylinder.standardIntervalZero ≫
      (SSet.stdSimplex.opIso ⦋1⦌).hom =
    (SSet.opFunctor.map (CartesianMonoidalCategory.toUnit (𝟙_ SSet.{u}))) ≫
      EnrichedMappingCylinder.standardIntervalOne := by
  ext U s
  apply SSet.stdSimplex.ext
  intro i
  change Fin.rev (0 : Fin 2) = (1 : Fin 2)
  decide

private lemma stdSimplex1_opIso_hom_one :
    SSet.opFunctor.map EnrichedMappingCylinder.standardIntervalOne ≫
      (SSet.stdSimplex.opIso ⦋1⦌).hom =
    (SSet.opFunctor.map (CartesianMonoidalCategory.toUnit (𝟙_ SSet.{u}))) ≫
      EnrichedMappingCylinder.standardIntervalZero := by
  ext U s
  apply SSet.stdSimplex.ext
  intro i
  change Fin.rev (1 : Fin 2) = (0 : Fin 2)
  decide

/-- Construct a coreflective right adjoint `fullSubQCatIncl C P ⊣ R` from pointwise existence
of `P`-coreflection arrows in `C`. -/
noncomputable def coreflectiveAdjoint_fullSubQCatIncl_of_coreflections
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (hCorefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge y x),
      IsCoreflectionArrow C P e) :
    CoreflectiveAdjointData C P := by
  haveI : SSet.Quasicategory C.obj := C.property
  let D : SSet.QCat.{u} := fullSubQCat C P
  let i : D ⟶ C := fullSubQCatIncl C P
  haveI : SSet.Quasicategory D.obj := D.property
  have hReflOp : ∀ x : (opQCat C).obj _⦋0⦌, ∃ (y : (opQCat C).obj _⦋0⦌) (e : SSet.Edge x y),
      IsReflectionArrow (opQCat C) P e := by
    intro x
    obtain ⟨y, e, he⟩ := hCorefl x
    exact ⟨y, edgeOp e, he⟩
  let data := reflectiveAdjoint_fullSubQCatIncl_of_reflections (opQCat C) P hReflOp
  let L_op : opQCat C ⟶ fullSubQCat (opQCat C) P := data.reflector
  let i_op : fullSubQCat (opQCat C) P ⟶ opQCat C := fullSubQCatIncl (opQCat C) P
  let H_op : C.obj.op ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj.op := data.unitHomotopy
  let opIso := opFullSubcomplexIso C.obj P
  let RHom : C.obj ⟶ D.obj := unopHom (L_op.hom ≫ opIso.inv)
  let R : C ⟶ D := ObjectProperty.homMk RHom
  have hiR : i ≫ R = 𝟙 D := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change i.hom ≫ RHom = 𝟙 D.obj
    rw [← unopHom_opFunctor_map i.hom, ← unopHom_comp]
    change unopHom (SSet.opFunctor.map (fullSubcomplexOnVertices C.obj P).ι ≫ L_op.hom ≫ opIso.inv) = 𝟙 D.obj
    rw [← opFullSubcomplexIso_hom_ι C.obj P, Category.assoc]
    change unopHom (opIso.hom ≫ i_op.hom ≫ L_op.hom ≫ opIso.inv) = 𝟙 D.obj
    rw [← Category.assoc i_op.hom]
    have hiL : i_op.hom ≫ L_op.hom = 𝟙 (fullSubQCat (opQCat C) P).obj :=
      congrArg InducedCategory.Hom.hom data.incl_comp_reflector
    rw [hiL, Category.id_comp, Iso.hom_inv_id, unopHom_id]
    rfl
  have hRi : (R ≫ i).hom = unopHom (L_op.hom ≫ i_op.hom) := by
    change RHom ≫ i.hom = _
    rw [← unopHom_opFunctor_map i.hom, ← unopHom_comp, Category.assoc]
    change unopHom (L_op.hom ≫ opIso.inv ≫ SSet.opFunctor.map (fullSubcomplexOnVertices C.obj P).ι) = _
    rw [opFullSubcomplexIso_inv_ι C.obj P]
    rfl
  -- Transport `H_op` back to a counit homotopy `K : C.obj ⊗ Δ[1] ⟶ C.obj`.
  let prodOpSwap : (C.obj ⊗ (Δ[1] : SSet.{u})).op ⟶ C.obj.op ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift
      (SSet.opFunctor.map (CartesianMonoidalCategory.fst C.obj (Δ[1] : SSet.{u})))
      (SSet.opFunctor.map (CartesianMonoidalCategory.snd C.obj (Δ[1] : SSet.{u})) ≫
        (SSet.stdSimplex.opIso ⦋1⦌).hom)
  let K : C.obj ⊗ (Δ[1] : SSet.{u}) ⟶ C.obj := unopHom (prodOpSwap ≫ H_op)
  have hK0 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ K =
      (R ≫ i).hom := by
    rw [← Category.assoc (ρ_ C.obj).inv,
      ← unopHom_opFunctor_map ((ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero)),
      ← unopHom_comp, ← Category.assoc, hRi]
    apply congrArg unopHom
    have hswap0 : SSet.opFunctor.map
        ((ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero)) ≫ prodOpSwap =
        (ρ_ C.obj.op).inv ≫ (C.obj.op ◁ EnrichedMappingCylinder.standardIntervalOne) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← SSet.opFunctor.map_comp,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          show (ρ_ C.obj).inv ≫ CartesianMonoidalCategory.fst C.obj (𝟙_ SSet.{u}) = 𝟙 C.obj by
            exact (ρ_ C.obj).inv_hom_id,
          SSet.opFunctor.map_id, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          show (ρ_ C.obj.op).inv ≫ CartesianMonoidalCategory.fst C.obj.op (𝟙_ SSet.{u}) =
            𝟙 C.obj.op by exact (ρ_ C.obj.op).inv_hom_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          ← SSet.opFunctor.map_comp, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, SSet.opFunctor.map_comp, Category.assoc, stdSimplex1_opIso_hom_zero,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          ← Category.assoc]
        congr 1
    rw [hswap0, Category.assoc]
    exact data.unitHomotopy_one
  have hK1 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ K =
      (𝟙 C : C ⟶ C).hom := by
    rw [← Category.assoc (ρ_ C.obj).inv,
      ← unopHom_opFunctor_map ((ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne)),
      ← unopHom_comp, ← Category.assoc]
    have hswap1 : SSet.opFunctor.map
        ((ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne)) ≫ prodOpSwap =
        (ρ_ C.obj.op).inv ≫ (C.obj.op ◁ EnrichedMappingCylinder.standardIntervalZero) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← SSet.opFunctor.map_comp,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          show (ρ_ C.obj).inv ≫ CartesianMonoidalCategory.fst C.obj (𝟙_ SSet.{u}) = 𝟙 C.obj by
            exact (ρ_ C.obj).inv_hom_id,
          SSet.opFunctor.map_id, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          show (ρ_ C.obj.op).inv ≫ CartesianMonoidalCategory.fst C.obj.op (𝟙_ SSet.{u}) =
            𝟙 C.obj.op by exact (ρ_ C.obj.op).inv_hom_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          ← SSet.opFunctor.map_comp, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc, SSet.opFunctor.map_comp, Category.assoc, stdSimplex1_opIso_hom_one,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          ← Category.assoc]
        congr 1
    rw [hswap1, Category.assoc]
    change unopHom ((ρ_ (opQCat C).obj).inv ≫
      ((opQCat C).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ data.unitHomotopy) = 𝟙 C.obj
    rw [data.unitHomotopy_zero]
    exact unopHom_id C.obj
  have hK_const : (i.hom ▷ (Δ[1] : SSet.{u})) ≫ K =
      CartesianMonoidalCategory.fst D.obj (Δ[1] : SSet.{u}) ≫ (i ≫ (R ≫ i)).hom := by
    rw [← unopHom_opFunctor_map (i.hom ▷ (Δ[1] : SSet.{u})), ← unopHom_comp, ← Category.assoc]
    have hswapI : SSet.opFunctor.map (i.hom ▷ (Δ[1] : SSet.{u})) ≫ prodOpSwap =
        CartesianMonoidalCategory.lift
          (SSet.opFunctor.map (CartesianMonoidalCategory.fst D.obj (Δ[1] : SSet.{u})))
          (SSet.opFunctor.map (CartesianMonoidalCategory.snd D.obj (Δ[1] : SSet.{u})) ≫
            (SSet.stdSimplex.opIso ⦋1⦌).hom) ≫
        (opIso.hom ▷ (Δ[1] : SSet.{u})) ≫ (i_op.hom ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext U s; rfl
      · ext U s; rfl
    rw [hswapI, Category.assoc, Category.assoc, data.unitHomotopy_const]
    have hi_eq : (i ≫ (R ≫ i)).hom = i.hom := by
      rw [← Category.assoc, hiR, Category.id_comp]
    rw [hi_eq, ← unopHom_opFunctor_map (CartesianMonoidalCategory.fst D.obj (Δ[1] : SSet.{u}) ≫ i.hom)]
    congr 1
  let η : 𝟙 D ⟶ i ≫ R := eqToHom hiR.symm
  let ε : R ≫ i ⟶ 𝟙 C := qcatTwoCellOfHomotopy (R ≫ i) (𝟙 C) K hK0 hK1
  have hleftTri : Bicategory.leftZigzag η ε =
      (Bicategory.leftUnitor i).hom ≫ (Bicategory.rightUnitor i).inv := by
    dsimp only [Bicategory.leftZigzag]
    have hiε : i ◁ ε = eqToHom (by rw [← Category.assoc, hiR, Category.id_comp, Category.comp_id]) :=
      qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom_local i K hK0 hK1
        (by rw [← Category.assoc, hiR, Category.id_comp, Category.comp_id]) hK_const
    rw [hiε]
    dsimp only [η]
    rw [Bicategory.eqToHom_whiskerRight]
    change eqToHom _ ≫ eqToHom (Category.assoc i R i) ≫ eqToHom _ =
      eqToHom (Category.id_comp i) ≫ eqToHom (Category.comp_id i).symm
    simp only [eqToHom_trans]
  -- Vertex-`x` edge of `K` has the same underlying 1-simplex as vertex-`x` edge of `H_op`.
  have hK_edge : ∀ x : C.obj _⦋0⦌,
      (internalHomEdgeApp (qcatHomotopyEdgeLocal (R ≫ i) (𝟙 C) K hK0 hK1) x).edge =
      (internalHomEdgeApp
        (qcatHomotopyEdgeLocal (𝟙 (opQCat C)) (L_op ≫ i_op) H_op
          data.unitHomotopy_zero data.unitHomotopy_one) x).edge := by
    intro x
    rw [internalHomEdgeApp_qcatHomotopyEdgeLocal_edge,
      internalHomEdgeApp_qcatHomotopyEdgeLocal_edge]
    have hswapx : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map ((λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u}))) ≫ prodOpSwap =
        (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv C.obj.op).symm x ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          ← SSet.opFunctor.map_comp, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        ext U s; rfl
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_snd,
          show (λ_ (Δ[1] : SSet.{u})).inv ≫
            CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) by
            exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id,
          SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_snd,
          show (λ_ (Δ[1] : SSet.{u})).inv ≫
            CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) by
            exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id]
    have hhom : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map ((λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u})) ≫ K) =
        (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv C.obj.op).symm x ▷ (Δ[1] : SSet.{u})) ≫ H_op := by
      rw [← Category.assoc (λ_ (Δ[1] : SSet.{u})).inv, SSet.opFunctor.map_comp,
        opFunctor_map_unopHom, ← Category.assoc, ← Category.assoc, Category.assoc _ _ prodOpSwap,
        hswapx, Category.assoc]
    rw [← yonedaEquiv_stdSimplex_opIso_inv_comp_opFunctor_map, hhom]
    rfl
  have hK_corefl : ∀ x : C.obj _⦋0⦌,
      IsCoreflectionArrow C P
        (internalHomEdgeApp (qcatHomotopyEdgeLocal (R ≫ i) (𝟙 C) K hK0 hK1) x) := by
    intro x
    have heq : edgeOp (internalHomEdgeApp (qcatHomotopyEdgeLocal (R ≫ i) (𝟙 C) K hK0 hK1) x) =
        SSet.Edge.castEndpoints
          (by rfl)
          (by
            change (R ≫ i).hom.app (op ⦋0⦌) x = (L_op ≫ i_op).hom.app (op ⦋0⦌) x
            rw [hRi]; rfl)
          (internalHomEdgeApp
            (qcatHomotopyEdgeLocal (𝟙 (opQCat C)) (L_op ≫ i_op) H_op
              data.unitHomotopy_zero data.unitHomotopy_one) x) := by
      apply SSet.Edge.ext
      rw [edgeOp_edge, castEndpoints_edge_eq_local]
      exact hK_edge x
    rw [IsCoreflectionArrow, heq]
    exact (data.unitHomotopy_vertex_isReflection x).castEndpoints _ _
  have hK0R : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      (K ≫ R.hom) = ((R ≫ i) ≫ R).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, hK0]
    rfl
  have hK1R : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      (K ≫ R.hom) = (𝟙 C ≫ R).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, hK1]
    rfl
  have hεR_iso : IsIso (ε ▷ R) := by
    rw [qcatTwoCellOfHomotopy_whiskerRight_eq_local R K hK0 hK1 hK0R hK1R]
    apply isIso_qcatTwoCellOfHomotopy_of_pointwise
    intro x
    rw [fullSubcomplexOnVertices_edgeIsEquivalence_iff]
    have : SSet.Quasicategory (opQCat C).obj := (opQCat C).property
    have hHop0L : (ρ_ (opQCat C).obj).inv ≫
        ((opQCat C).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ (H_op ≫ L_op.hom) =
        (𝟙 (opQCat C) ≫ L_op).hom := by
      have h0 : ((MonoidalCategory.rightUnitor (opQCat C).obj).inv ≫
          (opQCat C).obj ◁ EnrichedMappingCylinder.standardIntervalZero ≫ H_op) ≫ L_op.hom =
          𝟙 (opQCat C).obj ≫ L_op.hom :=
        congrArg (· ≫ L_op.hom) data.unitHomotopy_zero
      refine Eq.trans ?_ (h0.trans rfl)
      simp only [Category.assoc]
    have hHop1L : (ρ_ (opQCat C).obj).inv ≫
        ((opQCat C).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ (H_op ≫ L_op.hom) =
        ((L_op ≫ i_op) ≫ L_op).hom := by
      have h1 : ((MonoidalCategory.rightUnitor (opQCat C).obj).inv ≫
          (opQCat C).obj ◁ EnrichedMappingCylinder.standardIntervalOne ≫ H_op) ≫ L_op.hom =
          (L_op ≫ i_op).hom ≫ L_op.hom :=
        congrArg (· ≫ L_op.hom) data.unitHomotopy_one
      refine Eq.trans ?_ (h1.trans rfl)
      simp only [Category.assoc]
    have hop_C : EdgeIsEquivalence
        ((internalHomEdgeApp
          (qcatHomotopyEdgeLocal (𝟙 (opQCat C) ≫ L_op) ((L_op ≫ i_op) ≫ L_op)
            (H_op ≫ L_op.hom) hHop0L hHop1L) x).map i_op.hom) :=
      (fullSubcomplexOnVertices_edgeIsEquivalence_iff (X := (opQCat C).obj) P _).1
        (data.unitHomotopy_reflector_pointwise_equiv x)
    have hop_C_rev := hop_C.op.map (SSet.opFunctorCompOpFunctorIso.app C.obj).hom
    have hedge_eq : (internalHomEdgeApp
        (qcatHomotopyEdgeLocal ((R ≫ i) ≫ R) (𝟙 C ≫ R) (K ≫ R.hom) hK0R hK1R) x).map i.hom =
        SSet.Edge.castEndpoints
          (by
            change ((R ≫ i) ≫ R ≫ i).hom.app (op ⦋0⦌) x =
              (((L_op ≫ i_op) ≫ L_op) ≫ i_op).hom.app (op ⦋0⦌) x
            have hR1 : (R ≫ i) ≫ R ≫ i = R ≫ i := by
              rw [Category.assoc R i (R ≫ i), ← Category.assoc i R i, hiR, Category.id_comp]
            rw [hR1, hRi]
            have : ((L_op ≫ i_op) ≫ L_op) ≫ i_op = L_op ≫ i_op := by
              rw [Category.assoc L_op i_op L_op, data.incl_comp_reflector, Category.comp_id]
            rw [this]; rfl)
          (by
            change ((𝟙 C ≫ R) ≫ i).hom.app (op ⦋0⦌) x = ((𝟙 (opQCat C) ≫ L_op) ≫ i_op).hom.app (op ⦋0⦌) x
            rw [Category.id_comp, Category.id_comp, hRi]; rfl)
          ((edgeOp ((internalHomEdgeApp
            (qcatHomotopyEdgeLocal (𝟙 (opQCat C) ≫ L_op) ((L_op ≫ i_op) ≫ L_op)
              (H_op ≫ L_op.hom) hHop0L hHop1L) x).map i_op.hom)).map
            (SSet.opFunctorCompOpFunctorIso.app C.obj).hom) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq_local]
      simp only [SSet.Edge.map_edge, edgeOp_edge]
      have hL_edge := internalHomEdgeApp_qcatHomotopyEdgeLocal_edge
        (f := (R ≫ i) ≫ R) (g := 𝟙 C ≫ R) (K ≫ R.hom) hK0R hK1R x
      have hR_edge := internalHomEdgeApp_qcatHomotopyEdgeLocal_edge
        (f := 𝟙 (opQCat C) ≫ L_op) (g := (L_op ≫ i_op) ≫ L_op) (H_op ≫ L_op.hom) hHop0L hHop1L x
      change i.hom.app (op ⦋1⦌) _ = i_op.hom.app (op ⦋1⦌) _
      rw [hL_edge, hR_edge, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      have hRcomp : K ≫ R.hom ≫ i.hom = unopHom (prodOpSwap ≫ H_op ≫ L_op.hom ≫ i_op.hom) := by
        change K ≫ (R ≫ i).hom = _
        rw [hRi, ← unopHom_comp, Category.assoc]
      have hhom : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (((λ_ (Δ[1] : SSet.{u})).inv ≫
            ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u})) ≫ K ≫ R.hom) ≫ i.hom) =
          ((λ_ (Δ[1] : SSet.{u})).inv ≫
            ((SSet.unitHomEquiv C.obj.op).symm x ▷ (Δ[1] : SSet.{u})) ≫ H_op ≫ L_op.hom) ≫ i_op.hom := by
        rw [Category.assoc, Category.assoc, Category.assoc, hRcomp,
          ← Category.assoc (λ_ (Δ[1] : SSet.{u})).inv, SSet.opFunctor.map_comp,
          opFunctor_map_unopHom, ← Category.assoc, ← Category.assoc, Category.assoc _ _ prodOpSwap]
        have hswapx : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
            SSet.opFunctor.map ((λ_ (Δ[1] : SSet.{u})).inv ≫
              ((SSet.unitHomEquiv C.obj).symm x ▷ (Δ[1] : SSet.{u}))) ≫ prodOpSwap =
            (λ_ (Δ[1] : SSet.{u})).inv ≫
              ((SSet.unitHomEquiv C.obj.op).symm x ▷ (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
              ← SSet.opFunctor.map_comp, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
            ext U s; rfl
          · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
              ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_snd,
              show (λ_ (Δ[1] : SSet.{u})).inv ≫
                CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) by
                exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id,
              SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_snd,
              show (λ_ (Δ[1] : SSet.{u})).inv ≫
                CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) by
                exact (λ_ (Δ[1] : SSet.{u})).inv_hom_id]
        rw [hswapx]
        simp only [Category.assoc]
      rw [← yonedaEquiv_stdSimplex_opIso_inv_comp_opFunctor_map, hhom]
      rfl
    change EdgeIsEquivalence ((internalHomEdgeApp
      (qcatHomotopyEdgeLocal ((R ≫ i) ≫ R) (𝟙 C ≫ R) (K ≫ R.hom) hK0R hK1R) x).map i.hom)
    rw [hedge_eq]
    exact hop_C_rev.castEndpoints _ _
  have hrightIso : IsIso (Bicategory.rightZigzag η ε) := by
    have : IsIso (ε ▷ R) := hεR_iso
    have : IsIso η := inferInstanceAs (IsIso (eqToHom hiR.symm))
    have : IsIso (R ◁ η) := inferInstance
    change IsIso ((R ◁ η) ≫ (Bicategory.associator R i R).inv ≫ (ε ▷ R))
    infer_instance
  exact
    { coreflector := R
      adj := adjunction_of_leftTriangle_and_isIso_rightZigzag η ε hleftTri hrightIso
      incl_comp_coreflector := hiR
      counitHomotopy := K
      counitHomotopy_zero := hK0
      counitHomotopy_one := hK1
      counitHomotopy_vertex_isCoreflection := hK_corefl }

/-- **Coreflective sub-quasicategory adjoint criterion**: if every vertex `x` of `C` admits a
`P`-coreflection arrow `e : y ⟶ x`, then the full sub-quasicategory inclusion
`fullSubQCatIncl C P : fullSubQCat C P ⟶ C` is a left adjoint (`Bicategory.IsLeftAdjoint`). -/
theorem isLeftAdjoint_fullSubQCatIncl_of_coreflections
    (C : SSet.QCat.{u}) (P : C.obj _⦋0⦌ → Prop)
    (hCorefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge y x),
      IsCoreflectionArrow C P e) :
    Bicategory.IsLeftAdjoint (fullSubQCatIncl C P) :=
  let data := coreflectiveAdjoint_fullSubQCatIncl_of_coreflections C P hCorefl
  ⟨data.coreflector, data.adj⟩

end ReflectiveAndCoreflectiveAdjoints

/-! ## Section 3c: Universal comma and cocomma adjoint corollaries -/

section UniversalCommaCocommaAdjoints

local instance universalCommaHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Extract the canonical edge `x ⟶ (underSliceProjection Q x) u` represented by a vertex
`u : (underSlice Q x) _⦋0⦌`. -/
private noncomputable def edgeOfUnderSliceVertex {Q : SSet.{u}} {x : Q _⦋0⦌}
    (u : (underSlice Q x) _⦋0⦌) :
    SSet.Edge x ((underSliceProjection Q x).app (op ⦋0⦌) u) := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
  let cone :=
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Q)
        (Δ[0] : SSet.{u}) a0) (SSet.yonedaEquiv.symm u)).1
  let eHom : (Δ[1] : SSet.{u}) ⟶ Q := (pointJoinStdSimplexIso 0).inv ≫ cone
  have hleft : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ cone =
      SSet.yonedaEquiv.symm x := by
    exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase' _
  have hLeft0 : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (pointJoinStdSimplexIso 0).hom = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp only [pointJoinStdSimplexIso]
    rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex 0 0]
    have hδ1 : standardJoinLeftOperator 0 0 ≫ (eqToIso (by simp : ⦋0 + 0 + 1⦌ = ⦋1⦌)).hom =
        SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i; rfl
    rw [Functor.mapIso_hom, ← Functor.map_comp, hδ1]; rfl
  have hRight0 : simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (pointJoinStdSimplexIso 0).hom = SSet.stdSimplex.δ (0 : Fin 2) := by
    dsimp only [pointJoinStdSimplexIso]
    rw [Iso.trans_hom, ← Category.assoc, simplicialJoinRightInclusion_stdSimplex 0 0]
    have hδ0 : standardJoinRightOperator 0 0 ≫ (eqToIso (by simp : ⦋0 + 0 + 1⦌ = ⦋1⦌)).hom =
        SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i; rfl
    rw [Functor.mapIso_hom, ← Functor.map_comp, hδ0]; rfl
  have hsrc : Q.δ (1 : Fin 2) (SSet.yonedaEquiv eHom) = x := by
    have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ eHom = SSet.yonedaEquiv.symm x := by
      dsimp only [eHom]
      rw [← hLeft0, Category.assoc, Iso.hom_inv_id_assoc]
      exact hleft
    have h2 : Q.δ (1 : Fin 2) (SSet.yonedaEquiv eHom) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ eHom) := by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ eHom)
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    rw [h2, h1, Equiv.apply_symm_apply]
  have htgt : Q.δ (0 : Fin 2) (SSet.yonedaEquiv eHom) =
      (underSliceProjection Q x).app (op ⦋0⦌) u := by
    have hproj := congrArg SSet.yonedaEquiv
      (underSliceProjection_comp_eq_fixedBaseCone Q x (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm u))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hproj
    rw [hproj]
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ eHom =
        simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ cone := by
      dsimp only [eHom]
      rw [← hRight0, Category.assoc, Iso.hom_inv_id_assoc]
    have h2 : Q.δ (0 : Fin 2) (SSet.yonedaEquiv eHom) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ eHom) := by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ eHom)
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    rw [h2, h1]
  exact SSet.Edge.mk (SSet.yonedaEquiv eHom) hsrc htgt

private lemma underSliceVertexOfEdge_edgeOfUnderSliceVertex {Q : SSet.{u}} {x : Q _⦋0⦌}
    (u : (underSlice Q x) _⦋0⦌) :
    underSliceVertexOfEdge (edgeOfUnderSliceVertex u) = u := by
  apply SSet.yonedaEquiv.symm.injective
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Q)
    (Δ[0] : SSet.{u}) a0).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  unfold underSliceVertexOfEdge edgeOfUnderSliceVertex
  dsimp only [F0, a0]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
  erw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

private lemma underSliceMap_underSliceVertexOfEdge {X Y : SSet.{u}} (f : X ⟶ Y)
    {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (underSliceMap f x).app (op ⦋0⦌) (underSliceVertexOfEdge e) =
      underSliceVertexOfEdge (e.map f) := by
  apply SSet.yonedaEquiv.symm.injective
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x))
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Y)
    (Δ[0] : SSet.{u}) a0).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  have h1 : SSet.yonedaEquiv.symm ((underSliceMap f x).app (op ⦋0⦌) (underSliceVertexOfEdge e)) =
      SSet.yonedaEquiv.symm (underSliceVertexOfEdge e) ≫ underSliceMap f x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h1, underSlice_transpose_comp_underSliceMap]
  unfold underSliceVertexOfEdge
  dsimp only [F0, a0]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val', Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm (e.map f).edge)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private lemma underSliceBasepoint_eq_underSliceVertexOfEdge_id (Q : SSet.{u}) (x : Q _⦋0⦌) :
    underSliceBasepoint Q x = underSliceVertexOfEdge (SSet.Edge.id x) := by
  apply SSet.yonedaEquiv.symm.injective
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Q)
    (Δ[0] : SSet.{u}) a0).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  unfold underSliceBasepoint underSliceSimplexOfCone underSliceVertexOfEdge
  dsimp only [F0, a0]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
    forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
  have hσ0 : SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hc : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    rw [hc, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
    rfl
  rw [hσ0, ← Category.assoc]
  ext U z; rfl

/-- Any two composable edges in a quasicategory have a composite `2`-simplex. -/
private lemma exists_compStruct_of_quasicategory {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₀ x₁ x₂ : Q _⦋0⦌} (e₀₁ : SSet.Edge x₀ x₁) (e₁₂ : SSet.Edge x₁ x₂) :
    ∃ (e₀₂ : SSet.Edge x₀ x₂), Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ Q := SSet.yonedaEquiv.symm e₀₁.edge
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ Q := SSet.yonedaEquiv.symm e₁₂.edge
  have hcompat : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂ := by
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, f₀₁, f₁₂]
    exact e₀₁.tgt_eq.trans e₁₂.src_eq.symm
  let h : (Λ[2, 1] : SSet.{u}) ⟶ Q := SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (by simp) (by simp) h
  let s : Q _⦋2⦌ := SSet.yonedaEquiv σ
  have hd₂ : Q.δ (2 : Fin 3) s = e₀₁.edge := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσ
    have hmap : f₀₁ = SSet.stdSimplex.δ (2 : Fin 3) ≫ σ := by
      simpa [h, ← Category.assoc] using hface
    have h2 : Q.δ (2 : Fin 3) s = SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ) := by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ σ)
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    rw [h2, ← hmap]
    exact Equiv.apply_symm_apply _ _
  have hd₀ : Q.δ (0 : Fin 3) s = e₁₂.edge := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσ
    have hmap : f₁₂ = SSet.stdSimplex.δ (0 : Fin 3) ≫ σ := by
      simpa [h, ← Category.assoc] using hface
    have h0 : Q.δ (0 : Fin 3) s = SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ) := by
      change _ = SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ σ)
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    rw [h0, ← hmap]
    exact Equiv.apply_symm_apply _ _
  let e₀₂ : SSet.Edge x₀ x₂ := SSet.Edge.mk (Q.δ (1 : Fin 3) s) (by
    rw [← e₀₁.src_eq, ← hd₂]
    exact (Q.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm) (by
    rw [← e₁₂.tgt_eq, ← hd₀]
    exact Q.δ_comp_δ_apply (i := 0) (j := 0) le_rfl s)
  exact ⟨e₀₂, ⟨SSet.Edge.CompStruct.mk s hd₂ hd₀ rfl⟩⟩

/-- Any edge between two initial vertices in a quasicategory is an equivalence edge. -/
private lemma edgeIsEquivalence_of_both_initialUnderSlice
    {E : SSet.QCat.{u}} {u₀ u₁ : E.obj _⦋0⦌}
    (hInit₀ :
      haveI : SSet.Quasicategory E.obj := E.property
      haveI : SSet.Quasicategory (underSlice E.obj u₀) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₀)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
          (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E))
    (hInit₁ :
      haveI : SSet.Quasicategory E.obj := E.property
      haveI : SSet.Quasicategory (underSlice E.obj u₁) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₁)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E.obj u₁) :
          (⟨underSlice E.obj u₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ E))
    (α : SSet.Edge u₀ u₁) :
    EdgeIsEquivalence α := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory (underSlice E.obj u₁) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₁)
  have : LeftFibration (ObjectProperty.homMk (underSliceProjection E.obj u₁) :
      (⟨underSlice E.obj u₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ E).hom := by
    change LeftFibration (underSliceProjection E.obj u₁); infer_instance
  have hrlp₁ : (monomorphisms SSet.{u}).rlp (underSliceProjection E.obj u₁) :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj u₁) :
        (⟨underSlice E.obj u₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) hInit₁
  have hsq : CommSq (Limits.initial.to (underSlice E.obj u₁)) (Limits.initial.to (Δ[0] : SSet.{u}))
      (underSliceProjection E.obj u₁) (SSet.yonedaEquiv.symm u₀) :=
    ⟨Limits.initial.hom_ext _ _⟩
  have : hsq.HasLift := (hrlp₁ _ (monomorphisms.infer_property _)).sq_hasLift hsq
  obtain ⟨wLift, hwLift⟩ : ∃ w : (Δ[0] : SSet.{u}) ⟶ underSlice E.obj u₁,
      w ≫ underSliceProjection E.obj u₁ = SSet.yonedaEquiv.symm u₀ :=
    ⟨hsq.lift, hsq.fac_right⟩
  have hwProj : (underSliceProjection E.obj u₁).app (op ⦋0⦌) (SSet.yonedaEquiv wLift) = u₀ := by
    have h := congrArg SSet.yonedaEquiv hwLift
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  let β : SSet.Edge u₁ u₀ :=
    SSet.Edge.castEndpoints rfl hwProj.symm (edgeOfUnderSliceVertex (SSet.yonedaEquiv wLift))
  obtain ⟨αβ, ⟨s₁⟩⟩ := exists_compStruct_of_quasicategory α β
  obtain ⟨βα, ⟨s₂⟩⟩ := exists_compStruct_of_quasicategory β α
  have hαβ : edgeHomotopyClass α ≫ edgeHomotopyClass β = 𝟙 (homotopyObject u₀) := by
    rw [show edgeHomotopyClass α ≫ edgeHomotopyClass β = edgeHomotopyClass αβ from
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk s₁.toTruncated]
    rw [edgeHomotopyClass_eq_of_initialUnderSlice u₀ hInit₀ αβ (SSet.Edge.id u₀)]
    dsimp only [edgeHomotopyClass]
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rfl
  have hβα : edgeHomotopyClass β ≫ edgeHomotopyClass α = 𝟙 (homotopyObject u₁) := by
    rw [show edgeHomotopyClass β ≫ edgeHomotopyClass α = edgeHomotopyClass βα from
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk s₂.toTruncated]
    rw [edgeHomotopyClass_eq_of_initialUnderSlice u₁ hInit₁ βα (SSet.Edge.id u₁)]
    dsimp only [edgeHomotopyClass]
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rfl
  exact ⟨⟨edgeHomotopyClass β, hαβ, hβα⟩⟩

/-- For any edge `e : x ⟶ y` in a quasicategory `B`, there is an edge in `underSlice B.obj x`
from `underSliceBasepoint B.obj x` to `underSliceVertexOfEdge e` projecting to `e`. -/
private lemma exists_underSliceEdge_from_basepoint
    {B : SSet.QCat.{u}} {x y : B.obj _⦋0⦌} (e : SSet.Edge x y) :
    ∃ α : SSet.Edge (underSliceBasepoint B.obj x) (underSliceVertexOfEdge e),
      (underSliceProjection B.obj x).app (op ⦋1⦌) α.edge = e.edge := by
  let σ : (Δ[2] : SSet.{u}) ⟶ B.obj :=
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm e.edge
  have hd₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    rw [show SSet.stdSimplex.δ (2 : Fin 3) = SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
        from rfl, ← Functor.map_comp, hcomp, Functor.map_comp, Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    change B.obj.σ (0 : Fin 1) (B.obj.δ (1 : Fin 2) e.edge) = B.obj.σ (0 : Fin 1) x
    rw [e.src_eq]
  have hd₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [show SSet.stdSimplex.δ (1 : Fin 3) = SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
        from rfl, ← Functor.map_comp, hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
  have hd₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [show SSet.stdSimplex.δ (0 : Fin 3) = SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
        from rfl, ← Functor.map_comp, hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
  let αRaw := underSliceEdgeOfTwoSimplex σ (SSet.Edge.id x) e e hd₂ hd₁ hd₀
  refine ⟨SSet.Edge.castEndpoints (underSliceBasepoint_eq_underSliceVertexOfEdge_id B.obj x) rfl
    αRaw.1, ?_⟩
  rw [castEndpoints_edge_eq_local]
  exact αRaw.2

/-- If `underSliceVertexOfEdge e` is initial in `underSlice B.obj x`, then `e` is an equivalence
edge in `B`. -/
private lemma edgeIsEquivalence_of_initial_underSliceVertexOfEdge
    {B : SSet.QCat.{u}} {x y : B.obj _⦋0⦌} (e : SSet.Edge x y)
    (hInit :
      haveI : SSet.Quasicategory B.obj := B.property
      haveI : SSet.Quasicategory (underSlice B.obj x) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection B.obj x)
      haveI : SSet.Quasicategory (underSlice (underSlice B.obj x) (underSliceVertexOfEdge e)) :=
        SSet.quasicategory_of_innerFibration
          (underSliceProjection (underSlice B.obj x) (underSliceVertexOfEdge e))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (underSliceProjection (underSlice B.obj x) (underSliceVertexOfEdge e)) :
          (⟨underSlice (underSlice B.obj x) (underSliceVertexOfEdge e), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨underSlice B.obj x, inferInstance⟩)) :
    EdgeIsEquivalence e := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory (underSlice B.obj x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection B.obj x)
  let E : SSet.QCat.{u} := ⟨underSlice B.obj x, inferInstance⟩
  let u₀ : E.obj _⦋0⦌ := underSliceBasepoint B.obj x
  let u₁ : E.obj _⦋0⦌ := underSliceVertexOfEdge e
  have hInit₀ :
      haveI : SSet.Quasicategory (underSlice E.obj u₀) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E.obj u₀)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E.obj u₀) :
          (⟨underSlice E.obj u₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) :=
    underSliceBasepoint_initial B.obj x
  obtain ⟨α, hα⟩ := exists_underSliceEdge_from_basepoint e
  have hα_eq : EdgeIsEquivalence α :=
    edgeIsEquivalence_of_both_initialUnderSlice (E := E) hInit₀ hInit α
  have hmap_eq : SSet.Edge.castEndpoints
      (show x = (underSliceProjection B.obj x).app (op ⦋0⦌) u₀ by
        change x = (underSliceProjection B.obj x).app (op ⦋0⦌) (underSliceBasepoint B.obj x)
        rw [underSliceBasepoint_eq_underSliceVertexOfEdge_id,
          underSliceProjection_underSliceVertexOfEdge])
      (show y = (underSliceProjection B.obj x).app (op ⦋0⦌) u₁ by
        exact (underSliceProjection_underSliceVertexOfEdge e).symm)
      (α.map (underSliceProjection B.obj x)) = e := by
    apply SSet.Edge.ext
    rw [castEndpoints_edge_eq_local]
    exact hα
  rw [← hmap_eq]
  exact (hα_eq.map (underSliceProjection B.obj x)).castEndpoints _ _

/-- Given `q : C ⟶ B` and `P : C.obj _⦋0⦌ → Prop` such that `q` induces a bicategorical
equivalence on `endpointFiber`s into every `P`-object and `fullSubQCatIncl C P ≫ q` is a
bicategorical equivalence, the restricted under-slice map
`underSliceRestricted C P v ⟶ underSlice B.obj (q v)` is a bicategorical equivalence for every
vertex `v` of `C`. -/
private theorem underSliceRestrictedMap_isBicategoricalEquivalence
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hUniv : ∀ u : C.obj _⦋0⦌, P u → ∀ v : C.obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap q v u
          (endpointFiber_quasicategory C v u)
          (endpointFiber_quasicategory B
            (q.hom.app (op ⦋0⦌) v) (q.hom.app (op ⦋0⦌) u))))
    (hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q))
    (v : C.obj _⦋0⦌) :
    haveI : SSet.Quasicategory B.obj := B.property
    haveI : SSet.Quasicategory (underSlice B.obj (q.hom.app (op ⦋0⦌) v)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection B.obj (q.hom.app (op ⦋0⦌) v))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        ((fullSubcomplexOnVertices (underSlice C.obj v)
          (fun u ↦ P ((underSliceProjection C.obj v).app (op ⦋0⦌) u))).ι ≫
          underSliceMap q.hom v) :
        underSliceRestricted C P v ⟶
          ⟨underSlice B.obj (q.hom.app (op ⦋0⦌) v), inferInstance⟩) := by
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory (underSlice C.obj v) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection C.obj v)
  let qv : B.obj _⦋0⦌ := q.hom.app (op ⦋0⦌) v
  have : SSet.Quasicategory (underSlice B.obj qv) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection B.obj qv)
  let D : SSet.QCat.{u} := fullSubQCat C P
  have : SSet.Quasicategory D.obj := D.property
  let i : D ⟶ C := fullSubQCatIncl C P
  let p : D ⟶ B := i ≫ q
  let E : SSet.QCat.{u} := underSliceRestricted C P v
  let inclE : E.obj ⟶ underSlice C.obj v :=
    (fullSubcomplexOnVertices (underSlice C.obj v)
      (fun u ↦ P ((underSliceProjection C.obj v).app (op ⦋0⦌) u))).ι
  -- Build the left fibration `projE : E ⟶ D` via pullback of `underSliceProjection C.obj v` along `i`.
  have hprojE_mem : SSet.Subcomplex.range (inclE ≫ underSliceProjection C.obj v) ≤
      fullSubcomplexOnVertices C.obj P := by
    rintro U _ ⟨z, rfl⟩ k
    have hnat : C.obj.map (SimplexCategory.const ⦋0⦌ U.unop k).op
        ((inclE ≫ underSliceProjection C.obj v).app U z) =
        (underSliceProjection C.obj v).app (op ⦋0⦌)
          ((underSlice C.obj v).map (SimplexCategory.const ⦋0⦌ U.unop k).op z.1) :=
      (ConcreteCategory.congr_hom
        ((underSliceProjection C.obj v).naturality (SimplexCategory.const ⦋0⦌ U.unop k).op)
        z.1).symm
    change P (C.obj.map (SimplexCategory.const ⦋0⦌ U.unop k).op _)
    rw [hnat]
    exact z.2 k
  let projEHom : E.obj ⟶ D.obj := SSet.Subcomplex.lift _ hprojE_mem
  have hprojE_comp : projEHom ≫ i.hom = inclE ≫ underSliceProjection C.obj v :=
    SSet.Subcomplex.lift_ι _ _
  have hprojE_pb : IsPullback inclE projEHom (underSliceProjection C.obj v) i.hom := by
    have : Mono i.hom := by
      change Mono (fullSubcomplexOnVertices C.obj P).ι; infer_instance
    refine ⟨⟨hprojE_comp.symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ SSet.Subcomplex.lift s.fst (by
        rintro U _ ⟨z, rfl⟩ k
        have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app s.condition (op ⦋0⦌))
          (s.pt.map (SimplexCategory.const ⦋0⦌ U.unop k).op z)
        have hnat1 : (underSlice C.obj v).map (SimplexCategory.const ⦋0⦌ U.unop k).op
            (s.fst.app U z) =
            s.fst.app (op ⦋0⦌) (s.pt.map (SimplexCategory.const ⦋0⦌ U.unop k).op z) :=
          (ConcreteCategory.congr_hom (s.fst.naturality _) z).symm
        change P ((underSliceProjection C.obj v).app (op ⦋0⦌)
          ((underSlice C.obj v).map (SimplexCategory.const ⦋0⦌ U.unop k).op (s.fst.app U z)))
        rw [hnat1]
        change P ((s.fst ≫ underSliceProjection C.obj v).app (op ⦋0⦌) _)
        rw [hcond]
        exact (mem_fullSubcomplexOnVertices_zero_iff C.obj P _).1
          (s.snd.app (op ⦋0⦌) _).property))
      (fun s ↦ SSet.Subcomplex.lift_ι _ _)
      (fun s ↦ by
        apply (cancel_mono i.hom).1
        dsimp only [projEHom, i, fullSubQCatIncl]
        erw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι, s.condition]
        rfl)
      (fun s m hm1 _ ↦ by
        apply (cancel_mono inclE).1
        rw [hm1, SSet.Subcomplex.lift_ι])⟩⟩
  have : LeftFibration projEHom := leftFibration_of_isPullback hprojE_pb.flip
  -- Factor `ψ = ψ₁ ≫ ψ₂` through `PB := pullback p.hom (underSliceProjection B.obj qv)`.
  let PB := pullback p.hom (underSliceProjection B.obj qv)
  have hpb : IsPullback (pullback.fst p.hom (underSliceProjection B.obj qv))
      (pullback.snd p.hom (underSliceProjection B.obj qv))
      p.hom (underSliceProjection B.obj qv) :=
    IsPullback.of_hasPullback p.hom (underSliceProjection B.obj qv)
  have : LeftFibration (pullback.fst p.hom (underSliceProjection B.obj qv)) :=
    leftFibration_of_isPullback hpb
  have : SSet.Quasicategory PB :=
    SSet.quasicategory_of_innerFibration (pullback.fst p.hom (underSliceProjection B.obj qv))
  let ψ₂ : (⟨PB, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨underSlice B.obj qv, inferInstance⟩ :=
    ObjectProperty.homMk (pullback.snd p.hom (underSliceProjection B.obj qv))
  have hψ₂ : IsBicategoricalEquivalence ψ₂ := by
    have hpb' : IsPullback (underSliceProjection B.obj qv) (𝟙 (underSlice B.obj qv))
        (𝟙 B.obj) (underSliceProjection B.obj qv) := IsPullback.of_id_snd
    have hres := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb hpb' (qcatIsofibration_underSliceProjection B.obj qv)
      p.hom (Category.comp_id p.hom) hp_eq
    have heq : (ObjectProperty.homMk
        (hpb'.lift (pullback.fst p.hom (underSliceProjection B.obj qv) ≫ p.hom)
          (pullback.snd p.hom (underSliceProjection B.obj qv))
          (by rw [Category.assoc, Category.comp_id, hpb.w])) :
        (⟨PB, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨underSlice B.obj qv, inferInstance⟩) = ψ₂ := by
      ext1
      exact hpb'.lift_snd _ _ _
    rw [← heq]
    exact hres
  let ψ₁Hom : E.obj ⟶ PB :=
    pullback.lift projEHom (inclE ≫ underSliceMap q.hom v) (by
      change projEHom ≫ i.hom ≫ q.hom = (inclE ≫ underSliceMap q.hom v) ≫ underSliceProjection B.obj qv
      rw [← Category.assoc projEHom i.hom q.hom, hprojE_comp, Category.assoc, Category.assoc,
        underSliceMap_comp_projection q.hom v])
  let ψ₁ : E ⟶ ⟨PB, inferInstance⟩ := ObjectProperty.homMk ψ₁Hom
  have hψ₁ : IsBicategoricalEquivalence ψ₁ := by
    have : LeftFibration (ObjectProperty.homMk projEHom : E ⟶ D).hom := by
      change LeftFibration projEHom; infer_instance
    have : LeftFibration (ObjectProperty.homMk
        (pullback.fst p.hom (underSliceProjection B.obj qv)) :
        (⟨PB, inferInstance⟩ : SSet.QCat.{u}) ⟶ D).hom := by
      change LeftFibration (pullback.fst p.hom (underSliceProjection B.obj qv)); infer_instance
    refine isBicategoricalEquivalence_of_fiberwise_leftFibration
      (ObjectProperty.homMk projEHom : E ⟶ D)
      (ObjectProperty.homMk (pullback.fst p.hom (underSliceProjection B.obj qv)) :
        (⟨PB, inferInstance⟩ : SSet.QCat.{u}) ⟶ D)
      ψ₁ (pullback.lift_fst _ _ _) ?_
    intro d
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
    have hvd : endpointVertex D.obj d ≫ i.hom = endpointVertex C.obj d.1 := by
      rw [endpointVertex, endpointVertex, SSet.const_comp]; rfl
    have hvdp : endpointVertex D.obj d ≫ p.hom = endpointVertex B.obj (q.hom.app (op ⦋0⦌) d.1) := by
      rw [endpointVertex, endpointVertex, SSet.const_comp]; rfl
    have hpb_L : IsPullback
        (pullback.fst projEHom (endpointVertex D.obj d) ≫ inclE)
        (pullback.snd projEHom (endpointVertex D.obj d))
        (underSliceProjection C.obj v) (endpointVertex C.obj d.1) := by
      have h1 := (IsPullback.of_hasPullback projEHom (endpointVertex D.obj d)).flip
      have h3 := h1.paste_vert hprojE_pb.flip
      simpa only [hvd] using h3.flip
    have hpb_R : IsPullback
        (pullback.fst (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d) ≫
          pullback.snd p.hom (underSliceProjection B.obj qv))
        (pullback.snd (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d))
        (underSliceProjection B.obj qv) (endpointVertex B.obj (q.hom.app (op ⦋0⦌) d.1)) := by
      have h1 := (IsPullback.of_hasPullback
        (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d)).flip
      have h3 := h1.paste_vert hpb
      simpa only [hvdp] using h3.flip
    let eL : pullback projEHom (endpointVertex D.obj d) ≅ leftMappingSpace C.obj v d.1 :=
      hpb_L.isoPullback
    let eR : pullback (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d) ≅
        leftMappingSpace B.obj qv (q.hom.app (op ⦋0⦌) d.1) :=
      hpb_R.isoPullback
    have : LeftFibration (pullback.snd projEHom (endpointVertex D.obj d)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd
        (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex (pullback projEHom (endpointVertex D.obj d)) :=
      kanComplex_of_leftFibration (pullback.snd projEHom (endpointVertex D.obj d))
    have : SSet.KanComplex (pullback
        (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d)) :=
      kanComplex_of_leftFibration
        (pullback.snd (pullback.fst p.hom (underSliceProjection B.obj qv)) (endpointVertex D.obj d))
    let eLQ : (⟨pullback projEHom (endpointVertex D.obj d), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨leftMappingSpace C.obj v d.1, inferInstance⟩ :=
      { hom := ObjectProperty.homMk eL.hom
        inv := ObjectProperty.homMk eL.inv
        hom_inv_id := by ext1; exact eL.hom_inv_id
        inv_hom_id := by ext1; exact eL.inv_hom_id }
    let eRQ : (⟨pullback (pullback.fst p.hom (underSliceProjection B.obj qv))
          (endpointVertex D.obj d), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨leftMappingSpace B.obj qv (q.hom.app (op ⦋0⦌) d.1), inferInstance⟩ :=
      { hom := ObjectProperty.homMk eR.hom
        inv := ObjectProperty.homMk eR.inv
        hom_inv_id := by ext1; exact eR.hom_inv_id
        inv_hom_id := by ext1; exact eR.inv_hom_id }
    have hcomp :
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst projEHom (endpointVertex D.obj d) ≫ ψ₁Hom)
            (pullback.snd projEHom (endpointVertex D.obj d))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback projEHom (endpointVertex D.obj d), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (pullback.fst p.hom (underSliceProjection B.obj qv))
            (endpointVertex D.obj d), inferInstance⟩) ≫ eRQ.hom =
        eLQ.hom ≫ leftMappingSpaceQCatMap q v d.1 := by
      ext1
      apply pullback.hom_ext
      · dsimp only [eRQ, eLQ, eR, eL, leftMappingSpaceQCatMap, leftMappingSpaceMap,
          leftMappingSpaceToUnderSlice, leftMappingSpaceToPoint]
        change (pullback.lift _ _ _ ≫ hpb_R.isoPullback.hom) ≫ _ =
          (hpb_L.isoPullback.hom ≫ pullback.lift _ _ _) ≫ _
        rw [Category.assoc, hpb_R.isoPullback_hom_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_fst, ← Category.assoc hpb_L.isoPullback.hom,
          hpb_L.isoPullback_hom_fst, Category.assoc]
      · dsimp only [eRQ, eLQ, eR, eL, leftMappingSpaceQCatMap, leftMappingSpaceMap,
          leftMappingSpaceToUnderSlice, leftMappingSpaceToPoint]
        change (pullback.lift _ _ _ ≫ hpb_R.isoPullback.hom) ≫ _ =
          (hpb_L.isoPullback.hom ≫ pullback.lift _ _ _) ≫ _
        rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
    have heLQ_eq : IsBicategoricalEquivalence eLQ.hom :=
      ⟨{ hom := eLQ.hom, inv := eLQ.inv,
         unit := eqToIso eLQ.hom_inv_id.symm, counit := eqToIso eLQ.inv_hom_id }, rfl⟩
    have heRQ_eq : IsBicategoricalEquivalence eRQ.hom :=
      ⟨{ hom := eRQ.hom, inv := eRQ.inv,
         unit := eqToIso eRQ.hom_inv_id.symm, counit := eqToIso eRQ.inv_hom_id }, rfl⟩
    have hdP : P d.1 :=
      (mem_fullSubcomplexOnVertices_zero_iff C.obj P d.1).1 d.property
    have hlm : IsBicategoricalEquivalence (leftMappingSpaceQCatMap q v d.1) :=
      (endpointFiberQCatMap_isBicategoricalEquivalence_iff_leftMappingSpace q v d.1).1
        (hUniv d.1 hdP v)
    refine IsBicategoricalEquivalence.of_comp_right heRQ_eq ?_
    change IsBicategoricalEquivalence
      ((ObjectProperty.homMk
          (pullback.lift (pullback.fst projEHom (endpointVertex D.obj d) ≫ ψ₁Hom)
            (pullback.snd projEHom (endpointVertex D.obj d))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback projEHom (endpointVertex D.obj d), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (pullback.fst p.hom (underSliceProjection B.obj qv))
            (endpointVertex D.obj d), inferInstance⟩) ≫ eRQ.hom)
    rw [hcomp]
    exact IsBicategoricalEquivalence.comp heLQ_eq hlm
  have hfac : ψ₁ ≫ ψ₂ =
      (ObjectProperty.homMk (inclE ≫ underSliceMap q.hom v) :
        E ⟶ ⟨underSlice B.obj qv, inferInstance⟩) := by
    ext1
    exact pullback.lift_snd _ _ _
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp hψ₁ hψ₂

/-- From `underSliceRestrictedMap_isBicategoricalEquivalence`, every vertex of `C` admits a
`P`-reflection arrow. -/
private theorem exists_isReflectionArrow_of_pointwiseUniversal
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hUniv : ∀ u : C.obj _⦋0⦌, P u → ∀ v : C.obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap q v u
          (endpointFiber_quasicategory C v u)
          (endpointFiber_quasicategory B
            (q.hom.app (op ⦋0⦌) v) (q.hom.app (op ⦋0⦌) u))))
    (hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q)) :
    ∀ v : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge v y), IsReflectionArrow C P e := by
  intro v
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory (underSlice C.obj v) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection C.obj v)
  have : SSet.Quasicategory (underSlice B.obj (q.hom.app (op ⦋0⦌) v)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection B.obj (q.hom.app (op ⦋0⦌) v))
  obtain ⟨eψ, _⟩ := underSliceRestrictedMap_isBicategoricalEquivalence q P hUniv hp_eq v
  let w : (underSliceRestricted C P v).obj _⦋0⦌ :=
    eψ.inv.hom.app (op ⦋0⦌) (underSliceBasepoint B.obj (q.hom.app (op ⦋0⦌) v))
  have heψ_inv : IsBicategoricalEquivalence eψ.inv :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit eψ.counit.symm eψ.unit.symm, rfl⟩
  have hwInit := (initial_iff_of_isBicategoricalEquivalence eψ.inv heψ_inv
    (underSliceBasepoint B.obj (q.hom.app (op ⦋0⦌) v))).1
    (underSliceBasepoint_initial B.obj (q.hom.app (op ⦋0⦌) v))
  let e := edgeOfUnderSliceVertex w.1
  have hy : P ((underSliceProjection C.obj v).app (op ⦋0⦌) w.1) :=
    (mem_fullSubcomplexOnVertices_zero_iff (underSlice C.obj v)
      (fun u ↦ P ((underSliceProjection C.obj v).app (op ⦋0⦌) u)) w.1).1 w.2
  have hw_eq : underSliceRestrictedVertexOfEdge C P e hy = w := by
    apply Subtype.ext
    exact underSliceVertexOfEdge_edgeOfUnderSliceVertex w.1
  refine ⟨(underSliceProjection C.obj v).app (op ⦋0⦌) w.1, e, hy, ?_⟩
  have : SSet.Quasicategory (underSliceRestricted C P v).obj := (underSliceRestricted C P v).property
  have hwInit' : ∀ (u : (underSliceRestricted C P v).obj _⦋0⦌), u = w →
      haveI : SSet.Quasicategory (underSlice (underSliceRestricted C P v).obj u) :=
        SSet.quasicategory_of_innerFibration
          (underSliceProjection (underSliceRestricted C P v).obj u)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection (underSliceRestricted C P v).obj u) :
          (⟨underSlice (underSliceRestricted C P v).obj u, inferInstance⟩ : SSet.QCat.{u}) ⟶
            underSliceRestricted C P v) := by
    rintro u rfl
    exact hwInit
  exact hwInit' (underSliceRestrictedVertexOfEdge C P e hy) hw_eq

/-- Under the hypotheses of `underSliceRestrictedMap_isBicategoricalEquivalence`, every
`P`-reflection arrow `e` in `C` is mapped by `q` to an equivalence edge in `B`. -/
private theorem edgeIsEquivalence_map_of_isReflectionArrow
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hUniv : ∀ u : C.obj _⦋0⦌, P u → ∀ v : C.obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap q v u
          (endpointFiber_quasicategory C v u)
          (endpointFiber_quasicategory B
            (q.hom.app (op ⦋0⦌) v) (q.hom.app (op ⦋0⦌) u))))
    (hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q))
    {v y : C.obj _⦋0⦌} (e : SSet.Edge v y) (he : IsReflectionArrow C P e) :
    EdgeIsEquivalence (e.map q.hom) := by
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory (underSlice C.obj v) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection C.obj v)
  have : SSet.Quasicategory (underSlice B.obj (q.hom.app (op ⦋0⦌) v)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection B.obj (q.hom.app (op ⦋0⦌) v))
  have hψ := underSliceRestrictedMap_isBicategoricalEquivalence q P hUniv hp_eq v
  have hInitB := (initial_iff_of_isBicategoricalEquivalence _ hψ
    (underSliceRestrictedVertexOfEdge C P e he.1)).1 he.2
  have hval : (ObjectProperty.homMk
      ((fullSubcomplexOnVertices (underSlice C.obj v)
        (fun u ↦ P ((underSliceProjection C.obj v).app (op ⦋0⦌) u))).ι ≫
        underSliceMap q.hom v) :
      underSliceRestricted C P v ⟶
        ⟨underSlice B.obj (q.hom.app (op ⦋0⦌) v), inferInstance⟩).hom.app (op ⦋0⦌)
      (underSliceRestrictedVertexOfEdge C P e he.1) =
      underSliceVertexOfEdge (e.map q.hom) :=
    underSliceMap_underSliceVertexOfEdge q.hom e
  apply edgeIsEquivalence_of_initial_underSliceVertexOfEdge (e.map q.hom)
  rw [← hval]
  exact hInitB

/-- **Shared base-projection reflection theorem**: given `q : C ⟶ B` and a predicate `P` on
vertices of `C` such that `q` induces a bicategorical equivalence on `endpointFiber`s into every
`P`-object and `fullSubQCatIncl C P ≫ q : fullSubQCat C P ⟶ B` is a bicategorical equivalence,
`fullSubQCatIncl C P` admits a reflective left adjoint `r` with `r ≫ (fullSubQCatIncl C P ≫ q) ≅ q`. -/
noncomputable def reflectiveAdjointOverBase_of_pointwiseUniversal
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hUniv : ∀ u : C.obj _⦋0⦌, P u → ∀ v : C.obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap q v u
          (endpointFiber_quasicategory C v u)
          (endpointFiber_quasicategory B
            (q.hom.app (op ⦋0⦌) v) (q.hom.app (op ⦋0⦌) u))))
    (hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q)) :
    { data : ReflectiveAdjointData C P //
      Nonempty (data.reflector ≫ (fullSubQCatIncl C P ≫ q) ≅ q) } := by
  let hRefl := exists_isReflectionArrow_of_pointwiseUniversal q P hUniv hp_eq
  let data := reflectiveAdjoint_fullSubQCatIncl_of_reflections C P hRefl
  let r := data.reflector
  let i := fullSubQCatIncl C P
  let H := data.unitHomotopy
  have hHq0 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      (H ≫ q.hom) = q.hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, data.unitHomotopy_zero]
    exact Category.id_comp q.hom
  have hHq1 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      (H ≫ q.hom) = (r ≫ i ≫ q).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, data.unitHomotopy_one]
    rfl
  have hHq_iso : IsIso (qcatTwoCellOfHomotopy q (r ≫ i ≫ q) (H ≫ q.hom) hHq0 hHq1) := by
    apply isIso_qcatTwoCellOfHomotopy_of_pointwise
    intro v
    have hedge_eq : internalHomEdgeApp (qcatHomotopyEdgeLocal q (r ≫ i ≫ q) (H ≫ q.hom) hHq0 hHq1) v =
        (internalHomEdgeApp (qcatHomotopyEdgeLocal (𝟙 C) (r ≫ i) H
          data.unitHomotopy_zero data.unitHomotopy_one) v).map q.hom := by
      apply SSet.Edge.ext
      rw [internalHomEdgeApp_qcatHomotopyEdgeLocal_edge, SSet.Edge.map_edge,
        internalHomEdgeApp_qcatHomotopyEdgeLocal_edge, ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc]
    rw [hedge_eq]
    exact edgeIsEquivalence_map_of_isReflectionArrow q P hUniv hp_eq _
      (data.unitHomotopy_vertex_isReflection v)
  haveI : IsIso (qcatTwoCellOfHomotopy q (r ≫ i ≫ q) (H ≫ q.hom) hHq0 hHq1) := hHq_iso
  exact ⟨data, ⟨(asIso (qcatTwoCellOfHomotopy q (r ≫ i ≫ q) (H ≫ q.hom) hHq0 hHq1)).symm⟩⟩

/-- **Pointwise universal-comma left-adjoint criterion in `SSet.QCat`**:
if every vertex `b` of `B` admits a universal arrow in `qcatComma L` (up to equivalence in `B`),
then `L : A ⟶ B` is a left adjoint (`Bicategory.IsLeftAdjoint L`). -/
theorem isLeftAdjoint_of_pointwiseUniversalComma
    {A B : SSet.QCat.{u}} (L : A ⟶ B)
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatComma L).obj _⦋0⦌), IsUniversalCommaObject L u ∧
        ∃ e : SSet.Edge ((qcatCommaSnd L).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e) :
    Bicategory.IsLeftAdjoint L := by
  have hp_eq : IsBicategoricalEquivalence (qcatCommaUniversalProj L) :=
    qcatCommaUniversalProj_isBicategoricalEquivalence L hEss
  let res := reflectiveAdjointOverBase_of_pointwiseUniversal
    (qcatCommaSnd L) (IsUniversalCommaObject L) (fun _ hu v ↦ hu v) hp_eq
  exact isLeftAdjoint_of_commaUniversalReflection L res.1.reflector res.1.adj hEss res.2.some

/-- Naturality-friendly simplicial isomorphism `((ihom Δ[1]).obj Q.op).op ≅ (ihom Δ[1]).obj Q`. -/
private noncomputable def ihom1OpSwap (X : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ⊗ X.op).op ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
  CartesianMonoidalCategory.lift
    (SSet.opFunctor.map (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) X.op) ≫
      (SSet.stdSimplex.opIso ⦋1⦌).hom)
    (SSet.opFunctor.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.op) ≫
      (SSet.opFunctorCompOpFunctorIso.app X).hom)

private noncomputable def ihom1OpHomLocal (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.op).op ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  MonoidalClosed.curry
    (unopHom (ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app Q.op))

private lemma ihom1OpHomLocal_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.map f)) ≫
      ihom1OpHomLocal Y =
    ihom1OpHomLocal X ≫ (ihom (Δ[1] : SSet.{u})).map f := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    ihom1OpHomLocal, ihom1OpHomLocal, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_unopHom,
    opFunctor_map_unopHom, Category.assoc,
    show (ihom.ev (Δ[1] : SSet.{u})).app X.op ≫ SSet.opFunctor.map f =
      ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.map f)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app Y.op from
      ((ihom.ev (Δ[1] : SSet.{u})).naturality (SSet.opFunctor.map f)).symm,
    ← Category.assoc, ← Category.assoc]
  congr 1

private lemma stdSimplex1_opIso_involution :
    SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋1⦌).hom ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom =
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom := by
  ext U s
  apply SSet.stdSimplex.ext
  intro i
  change Fin.rev (Fin.rev (s.down.toOrderHom (Fin.rev (Fin.rev i)))) = s.down.toOrderHom i
  rw [Fin.rev_rev, Fin.rev_rev]

private noncomputable def ihom1OpInvLocal (Q : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj Q ⟶ ((ihom (Δ[1] : SSet.{u})).obj Q.op).op :=
  unopHom
    (SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).inv) ≫
      ihom1OpHomLocal Q.op ≫
      (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).inv)

private lemma ihom1OpInvLocal_comp_hom (Q : SSet.{u}) :
    ihom1OpInvLocal Q ≫ ihom1OpHomLocal Q = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
  dsimp only [ihom1OpHomLocal]
  rw [MonoidalClosed.uncurry_curry]
  apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  rw [SSet.opFunctor.map_comp, opFunctor_map_unopHom, ← Category.assoc]
  have hfac : SSet.opFunctor.map ((Δ[1] : SSet.{u}) ◁ ihom1OpInvLocal Q) ≫
      ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) =
      CartesianMonoidalCategory.lift
        (SSet.opFunctor.map (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _) ≫
          (SSet.stdSimplex.opIso ⦋1⦌).hom)
        (SSet.opFunctor.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _) ≫
          SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
            (SSet.opFunctorCompOpFunctorIso.app Q).inv)) ≫
      ((Δ[1] : SSet.{u}) ◁ ihom1OpHomLocal Q.op) := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [ihom1OpSwap]
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
        ← Category.assoc, ← SSet.opFunctor.map_comp, CartesianMonoidalCategory.whiskerLeft_fst]
      rfl
    · dsimp only [ihom1OpSwap]
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc (CartesianMonoidalCategory.lift _ _),
        CartesianMonoidalCategory.lift_snd,
        ← Category.assoc, ← SSet.opFunctor.map_comp, CartesianMonoidalCategory.whiskerLeft_snd,
        SSet.opFunctor.map_comp, Category.assoc, ihom1OpInvLocal, opFunctor_map_unopHom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      rfl
  rw [hfac, Category.assoc]
  have hevQop : ((Δ[1] : SSet.{u}) ◁ ihom1OpHomLocal Q.op) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app Q.op =
      unopHom (ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op.op) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app Q.op.op) := by
    dsimp only [ihom1OpHomLocal]
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [hevQop]
  apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  rw [SSet.opFunctor.map_comp, opFunctor_map_unopHom, ← Category.assoc]
  have hfac2 : SSet.opFunctor.map (CartesianMonoidalCategory.lift
      (SSet.opFunctor.map (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _) ≫
        (SSet.stdSimplex.opIso ⦋1⦌).hom)
      (SSet.opFunctor.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _) ≫
        SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
          (SSet.opFunctorCompOpFunctorIso.app Q).inv))) ≫
      ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op.op) =
      (SSet.opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj Q)).hom ≫
      ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map
        (SSet.opFunctorCompOpFunctorIso.app Q).inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · ext U z
      apply SSet.stdSimplex.ext
      intro i
      change Fin.rev (Fin.rev (z.1.down.toOrderHom (Fin.rev (Fin.rev i)))) = z.1.down.toOrderHom i
      rw [Fin.rev_rev, Fin.rev_rev]
    · ext U z
      rfl
  rw [hfac2, Category.assoc,
    show ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map
          (SSet.opFunctorCompOpFunctorIso.app Q).inv) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app Q.op.op =
      (ihom.ev (Δ[1] : SSet.{u})).app Q ≫ (SSet.opFunctorCompOpFunctorIso.app Q).inv from
      ((ihom.ev (Δ[1] : SSet.{u})).naturality (SSet.opFunctorCompOpFunctorIso.app Q).inv).symm,
    ← Category.assoc]
  have hnat_ev : (SSet.opFunctorCompOpFunctorIso.app
        ((Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj Q)).hom ≫
      (ihom.ev (Δ[1] : SSet.{u})).app Q =
      SSet.opFunctor.map (SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q)) ≫
        (SSet.opFunctorCompOpFunctorIso.app Q).hom :=
    (SSet.opFunctorCompOpFunctorIso.hom.naturality ((ihom.ev (Δ[1] : SSet.{u})).app Q)).symm
  rw [hnat_ev, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma ihom1OpHomLocal_comp_inv (Q : SSet.{u}) :
    ihom1OpHomLocal Q ≫ ihom1OpInvLocal Q = 𝟙 (((ihom (Δ[1] : SSet.{u})).obj Q.op).op) := by
  apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, ihom1OpInvLocal, opFunctor_map_unopHom,
    ← Category.assoc, ← Category.assoc, ← SSet.opFunctor.map_comp]
  have hnatQ : ihom1OpHomLocal Q ≫
      (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).inv =
      SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
        (SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Q).inv)) ≫
      ihom1OpHomLocal Q.op.op :=
    (ihom1OpHomLocal_naturality (SSet.opFunctorCompOpFunctorIso.app Q).inv).symm
  rw [hnatQ]
  have hstep : SSet.opFunctor.map (SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
        (SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Q).inv)) ≫
      ihom1OpHomLocal Q.op.op) =
      (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom ≫
        ihom1OpInvLocal Q.op := by
    apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
      ihom1OpInvLocal, opFunctor_map_unopHom]
    have hop_inv : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Q).inv =
        (SSet.opFunctorCompOpFunctorIso.app Q.op).inv := by
      ext U z; rfl
    have hcan : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app
          ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom =
        (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op).op).hom := by
      ext U z; rfl
    rw [hop_inv, hcan, ← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp]
    rw [← Category.assoc (SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
          (SSet.opFunctorCompOpFunctorIso.app Q.op).inv)) (ihom1OpHomLocal Q.op.op),
      ← Category.assoc (SSet.opFunctorCompOpFunctorIso.app _).hom]
    exact (Iso.eq_comp_inv _).2 (SSet.opFunctorCompOpFunctorIso.hom.naturality _)
  rw [hstep, Category.assoc, Category.assoc,
    ← Category.assoc (ihom1OpInvLocal Q.op) (ihom1OpHomLocal Q.op),
    ihom1OpInvLocal_comp_hom Q.op,
    Category.id_comp, Iso.hom_inv_id]

private noncomputable def endpointFiberOpHomLocal (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ⟶ endpointFiber Q x y :=
  let xOp : Q.op _⦋0⦌ := x
  let yOp : Q.op _⦋0⦌ := y
  pullback.lift
    (CartesianMonoidalCategory.toUnit _)
    (SSet.opFunctor.map (pullback.snd (endpointPoint Q.op yOp xOp)
      (endpointEvaluation Q.op)) ≫ ihom1OpHomLocal Q)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc,
          show endpointPoint Q x y ≫ CartesianMonoidalCategory.fst _ _ =
            MonoidalClosed.curry' (endpointVertex Q x) from CartesianMonoidalCategory.lift_fst _ _,
          show endpointEvaluation Q ≫ CartesianMonoidalCategory.fst _ _ =
            (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q from
            CartesianMonoidalCategory.lift_fst _ _]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          show MonoidalClosed.uncurry (ihom1OpHomLocal Q) =
            unopHom (ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q.op) from by
            dsimp only [ihom1OpHomLocal]; exact MonoidalClosed.uncurry_curry _]
        apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
        change SSet.opFunctor.map _ = SSet.opFunctor.map _
        rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
          SSet.opFunctor.map_comp, opFunctor_map_unopHom, ← Category.assoc, ← Category.assoc]
        have hcond := congrArg (· ≫ CartesianMonoidalCategory.snd _ _)
          (pullback.condition (f := endpointPoint Q.op yOp xOp)
            (g := endpointEvaluation Q.op))
        rw [Category.assoc, Category.assoc,
          show endpointPoint Q.op yOp xOp ≫
            CartesianMonoidalCategory.snd _ _ = MonoidalClosed.curry' (endpointVertex Q.op xOp) from
            CartesianMonoidalCategory.lift_snd _ _,
          show endpointEvaluation Q.op ≫ CartesianMonoidalCategory.snd _ _ =
            (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q.op from
            CartesianMonoidalCategory.lift_snd _ _] at hcond
        have hcond' := congrArg MonoidalClosed.uncurry hcond
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app] at hcond'
        unfold MonoidalClosed.curry' at hcond'
        rw [MonoidalClosed.uncurry_curry] at hcond'
        have hfac : SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ▷
              (endpointFiber Q.op y x).op ≫
              (Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map (pullback.snd (endpointPoint Q.op yOp xOp)
                (endpointEvaluation Q.op))) ≫
            ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) =
            CartesianMonoidalCategory.lift
              (SSet.opFunctor.map (CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) _) ≫
                (SSet.stdSimplex.opIso ⦋0⦌).hom)
              (SSet.opFunctor.map (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) _) ≫
                (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q.op yOp xOp)).hom) ≫
            (SSet.stdSimplex.δ (0 : Fin 2) ▷ endpointFiber Q.op yOp xOp) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointPoint Q.op yOp xOp)
              (endpointEvaluation Q.op)) := by
          apply CartesianMonoidalCategory.hom_ext
          · ext U z
            apply SSet.stdSimplex.ext; intro i
            change Fin.rev ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (z.1.down.toOrderHom (Fin.rev i))) =
              (SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.rev (z.1.down.toOrderHom (Fin.rev i)))
            rw [Fin.eq_zero (z.1.down.toOrderHom (Fin.rev i))]; rfl
          · ext U z; rfl
        rw [← Category.assoc _ (ihom1OpSwap _),
          ← SSet.opFunctor.map_comp (SSet.stdSimplex.δ (1 : Fin 2) ▷ (endpointFiber Q.op y x).op),
          hfac, Category.assoc, Category.assoc, Category.assoc, ← MonoidalClosed.uncurry_eq]
        dsimp only [endpointFiber]
        rw [← hcond']
        ext U z; rfl
      · rw [Category.assoc, Category.assoc, Category.assoc,
          show endpointPoint Q x y ≫ CartesianMonoidalCategory.snd _ _ =
            MonoidalClosed.curry' (endpointVertex Q y) from CartesianMonoidalCategory.lift_snd _ _,
          show endpointEvaluation Q ≫ CartesianMonoidalCategory.snd _ _ =
            (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q from
            CartesianMonoidalCategory.lift_snd _ _]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          show MonoidalClosed.uncurry (ihom1OpHomLocal Q) =
            unopHom (ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q.op) from by
            dsimp only [ihom1OpHomLocal]; exact MonoidalClosed.uncurry_curry _]
        apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
        change SSet.opFunctor.map _ = SSet.opFunctor.map _
        rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp,
          SSet.opFunctor.map_comp, opFunctor_map_unopHom, ← Category.assoc, ← Category.assoc]
        have hcond := congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
          (pullback.condition (f := endpointPoint Q.op yOp xOp)
            (g := endpointEvaluation Q.op))
        rw [Category.assoc, Category.assoc,
          show endpointPoint Q.op yOp xOp ≫
            CartesianMonoidalCategory.fst _ _ = MonoidalClosed.curry' (endpointVertex Q.op yOp) from
            CartesianMonoidalCategory.lift_fst _ _,
          show endpointEvaluation Q.op ≫ CartesianMonoidalCategory.fst _ _ =
            (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q.op from
            CartesianMonoidalCategory.lift_fst _ _] at hcond
        have hcond' := congrArg MonoidalClosed.uncurry hcond
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app] at hcond'
        unfold MonoidalClosed.curry' at hcond'
        rw [MonoidalClosed.uncurry_curry] at hcond'
        have hfac : SSet.opFunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ▷
              (endpointFiber Q.op y x).op ≫
              (Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map (pullback.snd (endpointPoint Q.op yOp xOp)
                (endpointEvaluation Q.op))) ≫
            ihom1OpSwap ((ihom (Δ[1] : SSet.{u})).obj Q.op) =
            CartesianMonoidalCategory.lift
              (SSet.opFunctor.map (CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) _) ≫
                (SSet.stdSimplex.opIso ⦋0⦌).hom)
              (SSet.opFunctor.map (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) _) ≫
                (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q.op yOp xOp)).hom) ≫
            (SSet.stdSimplex.δ (1 : Fin 2) ▷ endpointFiber Q.op yOp xOp) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointPoint Q.op yOp xOp)
              (endpointEvaluation Q.op)) := by
          apply CartesianMonoidalCategory.hom_ext
          · ext U z
            apply SSet.stdSimplex.ext; intro i
            change Fin.rev ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (z.1.down.toOrderHom (Fin.rev i))) =
              (SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.rev (z.1.down.toOrderHom (Fin.rev i)))
            rw [Fin.eq_zero (z.1.down.toOrderHom (Fin.rev i))]; rfl
          · ext U z; rfl
        rw [← Category.assoc _ (ihom1OpSwap _),
          ← SSet.opFunctor.map_comp (SSet.stdSimplex.δ (0 : Fin 2) ▷ (endpointFiber Q.op y x).op),
          hfac, Category.assoc, Category.assoc, Category.assoc, ← MonoidalClosed.uncurry_eq]
        dsimp only [endpointFiber]
        rw [← hcond']
        ext U z; rfl)

private lemma endpointFiberMap_snd {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    endpointFiberMap f x y ≫
      pullback.snd (endpointPoint Y (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
        (endpointEvaluation Y) =
    pullback.snd (endpointPoint X x y) (endpointEvaluation X) ≫
      (ihom (Δ[1] : SSet.{u})).map f :=
  pullback.lift_snd _ _ _

private lemma endpointFiberOpHomLocal_snd (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    endpointFiberOpHomLocal Q x y ≫
      pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) =
    SSet.opFunctor.map (pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
      (endpointEvaluation Q.op)) ≫ ihom1OpHomLocal Q :=
  pullback.lift_snd _ _ _

private noncomputable def endpointFiberOpIsoLocal (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ≅ endpointFiber Q x y where
  hom := endpointFiberOpHomLocal Q x y
  inv :=
    unopHom
      (SSet.opFunctor.map (endpointFiberMap (SSet.opFunctorCompOpFunctorIso.app Q).inv x y) ≫
        endpointFiberOpHomLocal Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) ≫
        (SSet.opFunctorCompOpFunctorIso.app
          (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).inv)
  hom_inv_id := by
    apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, opFunctor_map_unopHom]
    rw [← cancel_mono (SSet.opFunctorCompOpFunctorIso.app
      (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · rw [Category.assoc, Category.assoc, endpointFiberOpHomLocal_snd,
        ← Category.assoc (SSet.opFunctor.map (endpointFiberMap
          (SSet.opFunctorCompOpFunctorIso.app Q).inv x y)),
        ← SSet.opFunctor.map_comp,
        show endpointFiberMap (SSet.opFunctorCompOpFunctorIso.app Q).inv x y ≫
            pullback.snd (endpointPoint Q.op.op x y) (endpointEvaluation Q.op.op) =
          pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
            (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).inv from
          pullback.lift_snd _ _ _,
        ← Category.assoc (SSet.opFunctor.map (endpointFiberOpHomLocal Q x y)),
        ← SSet.opFunctor.map_comp, ← Category.assoc (endpointFiberOpHomLocal Q x y),
        endpointFiberOpHomLocal_snd,
        SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
      have hkey : SSet.opFunctor.map (ihom1OpHomLocal Q) ≫
          SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
            (SSet.opFunctorCompOpFunctorIso.app Q).inv) ≫
          ihom1OpHomLocal Q.op =
          (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom := by
        have h := congrArg (fun φ ↦ SSet.opFunctor.map φ ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom)
          (ihom1OpHomLocal_comp_inv Q)
        rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, ihom1OpInvLocal, opFunctor_map_unopHom,
          Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp] at h
        exact h
      rw [hkey]
      exact SSet.opFunctorCompOpFunctorIso.hom.naturality _
  inv_hom_id := by
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · rw [Category.assoc, endpointFiberOpHomLocal_snd, Category.id_comp]
      have h1 : unopHom
          (SSet.opFunctor.map (endpointFiberMap (SSet.opFunctorCompOpFunctorIso.app Q).inv x y) ≫
            endpointFiberOpHomLocal Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) ≫
            (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q.op y x)).inv) ≫
          SSet.opFunctor.map (pullback.snd (endpointPoint Q.op y x) (endpointEvaluation Q.op)) =
          pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫ ihom1OpInvLocal Q := by
        apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
        change SSet.opFunctor.map _ = SSet.opFunctor.map _
        rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, opFunctor_map_unopHom,
          ihom1OpInvLocal, opFunctor_map_unopHom, Category.assoc, Category.assoc,
          show (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q.op y x)).inv ≫
              SSet.opFunctor.map (SSet.opFunctor.map
                (pullback.snd (endpointPoint Q.op y x) (endpointEvaluation Q.op))) =
            pullback.snd (endpointPoint Q.op y x) (endpointEvaluation Q.op) ≫
              (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).inv from
            (SSet.opFunctorCompOpFunctorIso.inv.naturality _).symm,
          ← Category.assoc (endpointFiberOpHomLocal Q.op y x), endpointFiberOpHomLocal_snd,
          ← Category.assoc,
          ← Category.assoc (SSet.opFunctor.map (endpointFiberMap
            (SSet.opFunctorCompOpFunctorIso.app Q).inv x y)),
          ← SSet.opFunctor.map_comp,
          show endpointFiberMap (SSet.opFunctorCompOpFunctorIso.app Q).inv x y ≫
              pullback.snd (endpointPoint Q.op.op x y) (endpointEvaluation Q.op.op) =
            pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
              (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).inv from
            pullback.lift_snd _ _ _,
          SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
      rw [← Category.assoc, h1, Category.assoc, ihom1OpInvLocal_comp_hom Q, Category.comp_id]

private lemma endpointFiberOpIsoLocal_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    SSet.opFunctor.map (endpointFiberMap (SSet.opFunctor.map f) (y : X.op _⦋0⦌) (x : X.op _⦋0⦌)) ≫
      (endpointFiberOpIsoLocal Y (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
    (endpointFiberOpIsoLocal X x y).hom ≫ endpointFiberMap f x y := by
  apply pullback.hom_ext
  · exact Subsingleton.elim _ _
  · dsimp only [endpointFiberOpIsoLocal]
    rw [Category.assoc, endpointFiberOpHomLocal_snd, ← Category.assoc, ← SSet.opFunctor.map_comp,
      show endpointFiberMap (SSet.opFunctor.map f) (y : X.op _⦋0⦌) (x : X.op _⦋0⦌) ≫
          pullback.snd (endpointPoint Y.op (f.app (op ⦋0⦌) y) (f.app (op ⦋0⦌) x))
            (endpointEvaluation Y.op) =
        pullback.snd (endpointPoint X.op y x) (endpointEvaluation X.op) ≫
          (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.map f) from pullback.lift_snd _ _ _,
      SSet.opFunctor.map_comp, Category.assoc, ihom1OpHomLocal_naturality f,
      Category.assoc, endpointFiberMap_snd f x y,
      ← Category.assoc (endpointFiberOpHomLocal X x y), endpointFiberOpHomLocal_snd, Category.assoc]

/-- Taking simplicial opposites preserves bicategorical equivalences on `endpointFiber`s. -/
private theorem isBicategoricalEquivalence_endpointFiberQCatMap_op
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (u v : C.obj _⦋0⦌)
    (h : IsBicategoricalEquivalence
      (endpointFiberQCatMap q u v
        (endpointFiber_quasicategory C u v)
        (endpointFiber_quasicategory B
          (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)))) :
    IsBicategoricalEquivalence
      (endpointFiberQCatMap (opQCatMap q) (v : (opQCat C).obj _⦋0⦌) (u : (opQCat C).obj _⦋0⦌)
        (endpointFiber_quasicategory (opQCat C) v u)
        (endpointFiber_quasicategory (opQCat B)
          ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u))) := by
  let fOp := endpointFiberQCatMap (opQCatMap q) (v : (opQCat C).obj _⦋0⦌) (u : (opQCat C).obj _⦋0⦌)
    (endpointFiber_quasicategory (opQCat C) v u)
    (endpointFiber_quasicategory (opQCat B)
      ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u))
  let eC : opQCat (endpointFiberQCat (opQCat C).obj v u
        (endpointFiber_quasicategory (opQCat C) v u)) ≅
      endpointFiberQCat C.obj u v (endpointFiber_quasicategory C u v) :=
    { hom := ObjectProperty.homMk (endpointFiberOpIsoLocal C.obj u v).hom
      inv := ObjectProperty.homMk (endpointFiberOpIsoLocal C.obj u v).inv
      hom_inv_id := by ext1; exact (endpointFiberOpIsoLocal C.obj u v).hom_inv_id
      inv_hom_id := by ext1; exact (endpointFiberOpIsoLocal C.obj u v).inv_hom_id }
  let eB : opQCat (endpointFiberQCat (opQCat B).obj
        ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u)
        (endpointFiber_quasicategory (opQCat B)
          ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u))) ≅
      endpointFiberQCat B.obj (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)
        (endpointFiber_quasicategory B (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)) :=
    { hom := ObjectProperty.homMk (endpointFiberOpIsoLocal B.obj
        (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)).hom
      inv := ObjectProperty.homMk (endpointFiberOpIsoLocal B.obj
        (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)).inv
      hom_inv_id := by ext1; exact (endpointFiberOpIsoLocal B.obj _ _).hom_inv_id
      inv_hom_id := by ext1; exact (endpointFiberOpIsoLocal B.obj _ _).inv_hom_id }
  have heC : IsBicategoricalEquivalence eC.hom :=
    ⟨{ hom := eC.hom, inv := eC.inv,
       unit := eqToIso eC.hom_inv_id.symm, counit := eqToIso eC.inv_hom_id }, rfl⟩
  have heB : IsBicategoricalEquivalence eB.hom :=
    ⟨{ hom := eB.hom, inv := eB.inv,
       unit := eqToIso eB.hom_inv_id.symm, counit := eqToIso eB.inv_hom_id }, rfl⟩
  have hnat : opQCatMap fOp ≫ eB.hom =
      eC.hom ≫ endpointFiberQCatMap q u v
        (endpointFiber_quasicategory C u v)
        (endpointFiber_quasicategory B (q.hom.app (op ⦋0⦌) u) (q.hom.app (op ⦋0⦌) v)) := by
    ext1
    exact endpointFiberOpIsoLocal_naturality q.hom u v
  have hop_eq : IsBicategoricalEquivalence (opQCatMap fOp) :=
    IsBicategoricalEquivalence.of_comp_right heB
      (by rw [hnat]; exact IsBicategoricalEquivalence.comp heC h)
  have hop2_eq : IsBicategoricalEquivalence (opQCatMap (opQCatMap fOp)) :=
    isBicategoricalEquivalence_opQCatMap hop_eq
  let iso1 : opQCat (opQCat (endpointFiberQCat (opQCat C).obj v u
        (endpointFiber_quasicategory (opQCat C) v u))) ≅
      endpointFiberQCat (opQCat C).obj v u (endpointFiber_quasicategory (opQCat C) v u) :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).hom
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).inv
      hom_inv_id := by ext1; exact (SSet.opFunctorCompOpFunctorIso.app _).hom_inv_id
      inv_hom_id := by ext1; exact (SSet.opFunctorCompOpFunctorIso.app _).inv_hom_id }
  let iso2 : opQCat (opQCat (endpointFiberQCat (opQCat B).obj
        ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u)
        (endpointFiber_quasicategory (opQCat B)
          ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u)))) ≅
      endpointFiberQCat (opQCat B).obj
        ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u)
        (endpointFiber_quasicategory (opQCat B)
          ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u)) :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).hom
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).inv
      hom_inv_id := by ext1; exact (SSet.opFunctorCompOpFunctorIso.app _).hom_inv_id
      inv_hom_id := by ext1; exact (SSet.opFunctorCompOpFunctorIso.app _).inv_hom_id }
  have hiso1 : IsBicategoricalEquivalence iso1.inv :=
    ⟨{ hom := iso1.inv, inv := iso1.hom,
       unit := eqToIso iso1.inv_hom_id.symm, counit := eqToIso iso1.hom_inv_id }, rfl⟩
  have hiso2 : IsBicategoricalEquivalence iso2.hom :=
    ⟨{ hom := iso2.hom, inv := iso2.inv,
       unit := eqToIso iso2.hom_inv_id.symm, counit := eqToIso iso2.inv_hom_id }, rfl⟩
  have hconj : iso1.inv ≫ opQCatMap (opQCatMap fOp) ≫ iso2.hom = fOp := by
    ext1
    ext U z; rfl
  change IsBicategoricalEquivalence fOp
  rw [← hconj]
  exact IsBicategoricalEquivalence.comp hiso1 (IsBicategoricalEquivalence.comp hop2_eq hiso2)

/-- Helper for `isRightAdjoint_of_pointwiseUniversalCocomma`: given a `CoreflectiveAdjointData`
for `P` in `C` and the opposite-universal hypotheses on `q : C ⟶ B`, the whiskered counit
homotopy `data.counitHomotopy ≫ q.hom` defines a `2`-cell isomorphism
`data.coreflector ≫ (fullSubQCatIncl C P ≫ q) ≅ q`. -/
private noncomputable def coreflectorCompIso_of_pointwiseUniversal
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hUnivOp : ∀ u : (opQCat C).obj _⦋0⦌, P u → ∀ v : (opQCat C).obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap (opQCatMap q) v u
          (endpointFiber_quasicategory (opQCat C) v u)
          (endpointFiber_quasicategory (opQCat B)
            ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u))))
    (hp_op_eq : IsBicategoricalEquivalence (fullSubQCatIncl (opQCat C) P ≫ opQCatMap q))
    (data : CoreflectiveAdjointData C P) :
    data.coreflector ≫ (fullSubQCatIncl C P ≫ q) ≅ q := by
  let l := data.coreflector
  let i := fullSubQCatIncl C P
  let K := data.counitHomotopy
  have hKq0 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      (K ≫ q.hom) = (l ≫ (i ≫ q)).hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, data.counitHomotopy_zero]
    rfl
  have hKq1 : (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      (K ≫ q.hom) = q.hom := by
    rw [← Category.assoc (C.obj ◁ _), ← Category.assoc (ρ_ C.obj).inv, data.counitHomotopy_one]
    exact Category.id_comp q.hom
  have hKq_iso : IsIso (qcatTwoCellOfHomotopy (l ≫ (i ≫ q)) q (K ≫ q.hom) hKq0 hKq1) := by
    apply isIso_qcatTwoCellOfHomotopy_of_pointwise
    intro x
    have hedge_eq : internalHomEdgeApp
        (qcatHomotopyEdgeLocal (l ≫ (i ≫ q)) q (K ≫ q.hom) hKq0 hKq1) x =
        (internalHomEdgeApp (qcatHomotopyEdgeLocal (l ≫ i) (𝟙 C) K
          data.counitHomotopy_zero data.counitHomotopy_one) x).map q.hom := by
      apply SSet.Edge.ext
      rw [internalHomEdgeApp_qcatHomotopyEdgeLocal_edge (f := l ≫ (i ≫ q)) (g := q),
        SSet.Edge.map_edge,
        internalHomEdgeApp_qcatHomotopyEdgeLocal_edge (f := l ≫ i) (g := 𝟙 C),
        ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc]
    rw [hedge_eq]
    have hcorefl_x := data.counitHomotopy_vertex_isCoreflection x
    have hop_eqv : EdgeIsEquivalence
        ((edgeOp (internalHomEdgeApp (qcatHomotopyEdgeLocal (l ≫ i) (𝟙 C) K
          data.counitHomotopy_zero data.counitHomotopy_one) x)).map (opQCatMap q).hom) :=
      edgeIsEquivalence_map_of_isReflectionArrow (opQCatMap q) P hUnivOp hp_op_eq _ hcorefl_x
    have : SSet.Quasicategory (opQCat B).obj := (opQCat B).property
    have hrev := hop_eqv.op.map (SSet.opFunctorCompOpFunctorIso.app B.obj).hom
    have hback : (internalHomEdgeApp (qcatHomotopyEdgeLocal (l ≫ i) (𝟙 C) K
          data.counitHomotopy_zero data.counitHomotopy_one) x).map q.hom =
        (edgeOp ((edgeOp (internalHomEdgeApp (qcatHomotopyEdgeLocal (l ≫ i) (𝟙 C) K
          data.counitHomotopy_zero data.counitHomotopy_one) x)).map (opQCatMap q).hom)).map
          (SSet.opFunctorCompOpFunctorIso.app B.obj).hom := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.map_edge, edgeOp_edge]
      rfl
    rw [hback]
    exact hrev
  exact asIso (qcatTwoCellOfHomotopy (l ≫ (i ≫ q)) q (K ≫ q.hom) hKq0 hKq1)

/-- Helper: if `fullSubQCatIncl C P ≫ q` is a bicategorical equivalence, then so is
`fullSubQCatIncl (opQCat C) P ≫ opQCatMap q`. -/
private lemma op_fullSubQCatIncl_comp_isBicategoricalEquivalence
    {C B : SSet.QCat.{u}} (q : C ⟶ B) (P : C.obj _⦋0⦌ → Prop)
    (hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q)) :
    IsBicategoricalEquivalence (fullSubQCatIncl (opQCat C) P ≫ opQCatMap q) := by
  let opIso := opFullSubcomplexIso C.obj P
  let eSub : fullSubQCat (opQCat C) P ≅ opQCat (fullSubQCat C P) :=
    { hom := ObjectProperty.homMk opIso.inv
      inv := ObjectProperty.homMk opIso.hom
      hom_inv_id := by ext1; exact opIso.inv_hom_id
      inv_hom_id := by ext1; exact opIso.hom_inv_id }
  have heSub : IsBicategoricalEquivalence eSub.hom :=
    ⟨{ hom := eSub.hom, inv := eSub.inv,
       unit := eqToIso eSub.hom_inv_id.symm, counit := eqToIso eSub.inv_hom_id }, rfl⟩
  have hfac : eSub.hom ≫ opQCatMap (fullSubQCatIncl C P ≫ q) =
      fullSubQCatIncl (opQCat C) P ≫ opQCatMap q := by
    ext1
    ext U z; rfl
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp heSub (isBicategoricalEquivalence_opQCatMap hp_eq)

/-- **Pointwise universal-cocomma right-adjoint criterion in `SSet.QCat`**:
if every vertex `b` of `B` admits a universal cocomma arrow in `qcatCocomma R` (up to equivalence
in `B`), then `R : A ⟶ B` is a right adjoint (`Bicategory.IsRightAdjoint R`). -/
theorem isRightAdjoint_of_pointwiseUniversalCocomma
    {A B : SSet.QCat.{u}} (R : A ⟶ B)
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatCocomma R).obj _⦋0⦌), IsUniversalCocommaObject R u ∧
        ∃ e : SSet.Edge ((qcatCocommaFst R).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e) :
    Bicategory.IsRightAdjoint R := by
  let C : SSet.QCat.{u} := qcatCocomma R
  let q : C ⟶ B := qcatCocommaFst R
  let P : C.obj _⦋0⦌ → Prop := IsUniversalCocommaObject R
  have hp_eq : IsBicategoricalEquivalence (fullSubQCatIncl C P ≫ q) :=
    qcatCocommaUniversalProj_isBicategoricalEquivalence R hEss
  -- Transport universal cocomma hypotheses to `opQCat C`.
  have hUnivOp : ∀ u : (opQCat C).obj _⦋0⦌, P u → ∀ v : (opQCat C).obj _⦋0⦌,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap (opQCatMap q) v u
          (endpointFiber_quasicategory (opQCat C) v u)
          (endpointFiber_quasicategory (opQCat B)
            ((opQCatMap q).hom.app (op ⦋0⦌) v) ((opQCatMap q).hom.app (op ⦋0⦌) u))) := by
    intro u hu v
    exact isBicategoricalEquivalence_endpointFiberQCatMap_op q u v (hu v)
  have hp_op_eq : IsBicategoricalEquivalence (fullSubQCatIncl (opQCat C) P ≫ opQCatMap q) :=
    op_fullSubQCatIncl_comp_isBicategoricalEquivalence q P hp_eq
  have hReflOp := exists_isReflectionArrow_of_pointwiseUniversal (opQCatMap q) P hUnivOp hp_op_eq
  have hCorefl : ∀ x : C.obj _⦋0⦌, ∃ (y : C.obj _⦋0⦌) (e : SSet.Edge y x),
      IsCoreflectionArrow C P e := by
    intro x
    obtain ⟨yOp, eOp, heOp⟩ := hReflOp x
    let y : C.obj _⦋0⦌ := yOp
    let e : SSet.Edge y x :=
      SSet.Edge.castEndpoints rfl rfl
        ((edgeOp eOp).map (SSet.opFunctorCompOpFunctorIso.app C.obj).hom)
    have hedge : edgeOp e = eOp := by
      apply SSet.Edge.ext
      rw [edgeOp_edge, castEndpoints_edge_eq_local, SSet.Edge.map_edge, edgeOp_edge]
      rfl
    refine ⟨y, e, ?_⟩
    rw [IsCoreflectionArrow, hedge]
    exact heOp
  obtain ⟨data, ⟨hTri⟩⟩ : ∃ data : CoreflectiveAdjointData C P,
      Nonempty (data.coreflector ≫ (fullSubQCatIncl C P ≫ q) ≅ q) :=
    let data := coreflectiveAdjoint_fullSubQCatIncl_of_coreflections C P hCorefl
    ⟨data, ⟨coreflectorCompIso_of_pointwiseUniversal q P hUnivOp hp_op_eq data⟩⟩
  exact isRightAdjoint_of_cocommaUniversalCoreflection R data.coreflector data.adj hEss hTri

end UniversalCommaCocommaAdjoints

end LeanLCAExactChallenge.Infinity
