/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingCubeEquivalence
import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientMappingComparison

/-! # Unconditional coherent-nerve mapping-space comparison bridge

This module combines the unconditional coherent-nerve right-mapping-space equivalence
`CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence`
with the cone-collapse equivalences between right mapping spaces, endpoint fibers, and left
mapping spaces:

1. **Simplicial reversal on `SSet.QCat`**: proves that simplicial reversal `opQCatMap` preserves
   `IsBicategoricalEquivalence` by transporting internal-hom equivalence edges along
   `ihomOpHom : ((ihom A).obj B).op ⟶ (ihom A.op).obj B.op`.
2. **Right mapping space to endpoint fiber**: identifies `rightMappingSpaceToEndpointFiber Q x y`
   with the simplicial opposite of `leftMappingSpaceToEndpointFiber Q.op y x`, proving
   `rightMappingSpaceToEndpointFiber_isBicategoricalEquivalence` unconditionally for every
   quasicategory `Q` and vertices `x, y`.
3. **Coherent-nerve comparison bridge**: for every Kan-enriched simplicial category `C` and
   objects `X, Y : C`, establishes unconditional bicategorical equivalences
   - `coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence`:
     `(X ⟶[SSet] Y) ⟶ endpointFiber (SimplicialNerve C) X Y`,
   - `coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence`:
     `(X ⟶[SSet] Y) ⟶ leftMappingSpace (SimplicialNerve C) X Y`.
4. **Metrizable DG specializations**: specializes these unconditional bicategorical equivalences
   to `DirectDGSimplicialCategory`, `OriginalCoefficientDGSimplicialCategory`, and
   `CorrectedQuotientDGSimplicialCategory`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Simplicial reversal preserves bicategorical equivalences in `SSet.QCat` -/

/-- Simplicial opposite of an object in `SSet.QCat`. -/
def opQCat (X : SSet.QCat.{u}) : SSet.QCat.{u} :=
  haveI : SSet.Quasicategory X.obj := X.property
  ⟨X.obj.op, inferInstance⟩

/-- Simplicial opposite of a morphism in `SSet.QCat`. -/
def opQCatMap {X Y : SSet.QCat.{u}} (f : X ⟶ Y) : opQCat X ⟶ opQCat Y :=
  ObjectProperty.homMk (SSet.opFunctor.map f.hom)

lemma opQCatMap_id (X : SSet.QCat.{u}) :
    opQCatMap (𝟙 X) = 𝟙 (opQCat X) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact SSet.opFunctor.map_id X.obj

lemma opQCatMap_comp {X Y Z : SSet.QCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    opQCatMap (f ≫ g) = opQCatMap f ≫ opQCatMap g := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact SSet.opFunctor.map_comp f.hom g.hom

/-- Canonical comparison `((ihom A).obj B).op ⟶ (ihom A.op).obj B.op` for simplicial sets. -/
def ihomOpHom (A B : SSet.{u}) :
    ((ihom A).obj B).op ⟶ (ihom A.op).obj B.op :=
  MonoidalClosed.curry
    ((tensorOpIso A ((ihom A).obj B)).inv ≫ SSet.opFunctor.map ((ihom.ev A).app B))

private lemma opObjEquiv_unitHomEquiv_symm {Z : SSet.{u}} (v : Z _⦋0⦌)
    (U : SimplexCategoryᵒᵖ) (t : (𝟙_ SSet.{u}).obj U) :
    SSet.opObjEquiv
        (((SSet.unitHomEquiv Z.op).symm (SSet.opObjEquiv.symm v)).app U t) =
      ((SSet.unitHomEquiv Z).symm v).app U t := by
  rcases U with ⟨m⟩
  let t₀ : (𝟙_ SSet.{u}).obj (op ⦋0⦌) := PUnit.unit
  have hL := NatTrans.naturality_apply
    ((SSet.unitHomEquiv Z.op).symm (SSet.opObjEquiv.symm v))
    (SimplexCategory.const m ⦋0⦌ 0).op t₀
  have hR := NatTrans.naturality_apply
    ((SSet.unitHomEquiv Z).symm v)
    (SimplexCategory.const m ⦋0⦌ 0).op t₀
  have hstd : (𝟙_ SSet.{u}).map (SimplexCategory.const m ⦋0⦌ 0).op t₀ = t := rfl
  rw [hstd] at hL hR
  rw [hL, hR]
  have hrev : SimplexCategory.rev.map (SimplexCategory.const m ⦋0⦌ 0) =
      SimplexCategory.const m ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  change Z.map (SimplexCategory.rev.map (SimplexCategory.const m ⦋0⦌ 0)).op
      (SSet.opObjEquiv (((SSet.unitHomEquiv Z.op).symm (SSet.opObjEquiv.symm v)).app (op ⦋0⦌) t₀)) =
    Z.map (SimplexCategory.const m ⦋0⦌ 0).op
      (((SSet.unitHomEquiv Z).symm v).app (op ⦋0⦌) t₀)
  rw [hrev]
  congr 1

lemma ihomOpHom_vertex {A B : SSet.{u}} (f : A ⟶ B) :
    (ihomOpHom A B).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' f))) =
      SSet.unitHomEquiv ((ihom A.op).obj B.op) (MonoidalClosed.curry' (SSet.opFunctor.map f)) := by
  apply (SSet.unitHomEquiv ((ihom A.op).obj B.op)).symm.injective
  rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural]
  apply MonoidalClosed.uncurry'_injective
  rw [MonoidalClosed.uncurry'_curry']
  dsimp only [ihomOpHom]
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext U a
  have hpoint := opObjEquiv_unitHomEquiv_symm
    (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' f))
    U PUnit.unit
  have hf_eq : ((ihom.ev A).app B).app U
      (SSet.opObjEquiv a,
        ((SSet.unitHomEquiv ((ihom A).obj B)).symm
          (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' f))).app U PUnit.unit) =
      f.app U (SSet.opObjEquiv a) := by
    rw [Equiv.symm_apply_apply]
    have h := congrFun (congrArg (fun φ ↦ φ.app U) (MonoidalClosed.uncurry'_curry' f))
      (SSet.opObjEquiv a)
    exact h
  change SSet.opObjEquiv.symm
      (((ihom.ev A).app B).app U
        (SSet.opObjEquiv a,
          SSet.opObjEquiv
            (((SSet.unitHomEquiv ((ihom A).obj B).op).symm
              (SSet.opObjEquiv.symm
                (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' f)))).app U PUnit.unit))) =
    SSet.opObjEquiv.symm (f.app U (SSet.opObjEquiv a))
  rw [hpoint, hf_eq]
  rfl

/-- Simplicial reversal transports `2`-isomorphisms in `SSet.QCat`. -/
def twoIsoOp {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (i : @Iso (X ⟶ Y) (SSet.QCat.bicategory.homCategory X Y) f g) :
    @Iso (opQCat X ⟶ opQCat Y) (SSet.QCat.bicategory.homCategory (opQCat X) (opQCat Y))
      (opQCatMap f) (opQCatMap g) := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let _ : SSet.Quasicategory ((ihom X.obj).obj Y.obj) :=
    @quasicategory_ihom X.obj Y.obj Y.property
  let _ : SSet.Quasicategory ((ihom X.obj.op).obj Y.obj.op) :=
    @quasicategory_ihom X.obj.op Y.obj.op inferInstance
  let e := internalHomEdgeOfTwoIso i
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence i
  let eOp := (edgeOp e).map (ihomOpHom X.obj Y.obj)
  have heOp : EdgeIsEquivalence eOp := (he.op).map (ihomOpHom X.obj Y.obj)
  let eCast : SSet.Edge
      (SSet.unitHomEquiv ((ihom (opQCat X).obj).obj (opQCat Y).obj)
        (MonoidalClosed.curry' (opQCatMap g).hom))
      (SSet.unitHomEquiv ((ihom (opQCat X).obj).obj (opQCat Y).obj)
        (MonoidalClosed.curry' (opQCatMap f).hom)) :=
    SSet.Edge.castEndpoints (ihomOpHom_vertex g.hom) (ihomOpHom_vertex f.hom) eOp
  have heCast : EdgeIsEquivalence eCast := by
    exact heOp.castEndpoints (ihomOpHom_vertex g.hom) (ihomOpHom_vertex f.hom)
  exact (twoIsoOfInternalHomEquivalenceEdge eCast heCast).symm

/-- Simplicial reversal preserves bicategorical equivalences in `SSet.QCat`. -/
theorem isBicategoricalEquivalence_opQCatMap {X Y : SSet.QCat.{u}} {f : X ⟶ Y}
    (hf : IsBicategoricalEquivalence f) :
    IsBicategoricalEquivalence (opQCatMap f) := by
  obtain ⟨e, rfl⟩ := hf
  let _ : Category (opQCat X ⟶ opQCat X) :=
    SSet.QCat.bicategory.homCategory (opQCat X) (opQCat X)
  let _ : Category (opQCat Y ⟶ opQCat Y) :=
    SSet.QCat.bicategory.homCategory (opQCat Y) (opQCat Y)
  let unit : 𝟙 (opQCat X) ≅ opQCatMap e.hom ≫ opQCatMap e.inv :=
    (eqToIso (opQCatMap_id X)).symm ≪≫ twoIsoOp e.unit ≪≫
      eqToIso (opQCatMap_comp e.hom e.inv)
  let counit : opQCatMap e.inv ≫ opQCatMap e.hom ≅ 𝟙 (opQCat Y) :=
    (eqToIso (opQCatMap_comp e.inv e.hom)).symm ≪≫ twoIsoOp e.counit ≪≫
      eqToIso (opQCatMap_id Y)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-! ## Section 2: `rightMappingSpaceToEndpointFiber` is a bicategorical equivalence -/

private lemma endpointVertex_op_eq (Q : SSet.{u}) (x : Q _⦋0⦌) (U : SimplexCategoryᵒᵖ)
    (t : (Δ[0] : SSet.{u}).obj U) :
    ((SSet.opFunctorCompOpFunctorIso.app Q).hom).app U
        ((SSet.opFunctor.map (endpointVertex Q.op (x : Q.op _⦋0⦌))).app U
          (SSet.opObjEquiv.symm t)) =
      (endpointVertex Q x).app U t := by
  rcases U with ⟨m⟩
  have hrev : SimplexCategory.rev.map (SimplexCategory.const m ⦋0⦌ 0) =
      SimplexCategory.const m ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  change Q.map (SimplexCategory.rev.map (SimplexCategory.const m ⦋0⦌ 0)).op x =
    Q.map (SimplexCategory.const m ⦋0⦌ 0).op x
  rw [hrev]
  rfl

private def rightMappingSpaceOpHom (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ⟶ rightMappingSpace Q x y :=
  pullback.lift
    (SSet.opFunctor.map (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)))
    (toDeltaZero _)
    (by
      dsimp only [overSliceProjection]
      rw [← Category.assoc, ← SSet.opFunctor.map_comp, leftMappingSpace_condition,
        SSet.opFunctor.map_comp, Category.assoc]
      ext U z
      exact endpointVertex_op_eq Q x U
        ((leftMappingSpaceToPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).app U
          (SSet.opObjEquiv z)))

private def rightMappingSpaceOpInvCore (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (rightMappingSpace Q x y).op ⟶ leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) :=
  pullback.lift
    (SSet.opFunctor.map (rightMappingSpaceToOverSlice Q x y) ≫
      (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom)
    (toDeltaZero _)
    (by
      have hnat : SSet.opFunctor.map (SSet.opFunctor.map
            (underSliceProjection Q.op (y : Q.op _⦋0⦌))) ≫
            (SSet.opFunctorCompOpFunctorIso.app Q.op).hom =
          (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom ≫
            underSliceProjection Q.op (y : Q.op _⦋0⦌) :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality
          (underSliceProjection Q.op (y : Q.op _⦋0⦌))
      rw [Category.assoc, ← hnat, ← Category.assoc, ← SSet.opFunctor.map_comp]
      have hcond : rightMappingSpaceToOverSlice Q x y ≫
          SSet.opFunctor.map (underSliceProjection Q.op (y : Q.op _⦋0⦌)) =
          rightMappingSpaceToPoint Q x y ≫ endpointVertex Q x ≫
            (SSet.opFunctorCompOpFunctorIso.app Q).inv := by
        rw [← Category.assoc, ← rightMappingSpace_condition Q x y]
        dsimp only [overSliceProjection]
        rw [Category.assoc (rightMappingSpaceToOverSlice Q x y),
          Category.assoc (SSet.opFunctor.map _), Iso.hom_inv_id, Category.comp_id]
      rw [hcond, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc,
        Category.assoc]
      ext U z
      have hrev : SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0) =
          SimplexCategory.const U.unop ⦋0⦌ 0 := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change SSet.opObjEquiv.symm (Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x) =
        SSet.opObjEquiv.symm
          (Q.map (SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0)).op x)
      rw [hrev]
      rfl)

/-- Simplicial isomorphism `(leftMappingSpace Q.op y x).op ≅ rightMappingSpace Q x y`. -/
def rightMappingSpaceOpIso (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ≅
      rightMappingSpace Q x y where
  hom := rightMappingSpaceOpHom Q x y
  inv :=
    (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y)).inv ≫
      SSet.opFunctor.map (rightMappingSpaceOpInvCore Q x y)
  hom_inv_id := by
    apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id]
    rw [← cancel_epi (SSet.opFunctorCompOpFunctorIso.app
      (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).inv]
    rw [← cancel_mono (SSet.opFunctorCompOpFunctorIso.app
      (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom]
    have hrhs : ((SSet.opFunctorCompOpFunctorIso.app
            (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).inv ≫
          𝟙 _) ≫
        (SSet.opFunctorCompOpFunctorIso.app
          (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom = 𝟙 _ := by
      rw [Category.assoc, Category.id_comp, Iso.inv_hom_id]
    refine Eq.trans ?_ hrhs.symm
    apply pullback.hom_ext
    · have hnat_inv : SSet.opFunctor.map (SSet.opFunctor.map (rightMappingSpaceOpInvCore Q x y)) ≫
            (SSet.opFunctorCompOpFunctorIso.app
              (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom =
          (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y).op).hom ≫
            rightMappingSpaceOpInvCore Q x y :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality (rightMappingSpaceOpInvCore Q x y)
      have hcancel : SSet.opFunctor.map
            (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y)).inv ≫
          (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y).op).hom = 𝟙 _ := by
        ext U z; rfl
      have hfst1 : rightMappingSpaceOpInvCore Q x y ≫
            leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) =
          SSet.opFunctor.map (rightMappingSpaceToOverSlice Q x y) ≫
            (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom :=
        pullback.lift_fst _ _ _
      have hfst2 : rightMappingSpaceOpHom Q x y ≫ rightMappingSpaceToOverSlice Q x y =
          SSet.opFunctor.map
            (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) :=
        pullback.lift_fst _ _ _
      have hnat : SSet.opFunctor.map (SSet.opFunctor.map
            (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))) ≫
            (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom =
          (SSet.opFunctorCompOpFunctorIso.app
            (leftMappingSpace Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom ≫
            leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality
          (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
      simp only [Category.assoc, SSet.opFunctor.map_comp, Category.id_comp]
      rw [← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map (rightMappingSpaceOpInvCore Q x y))),
        hnat_inv, Category.assoc, ← Category.assoc (SSet.opFunctor.map
          (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y)).inv),
        hcancel, Category.id_comp]
      change (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
          SSet.opFunctor.map (rightMappingSpaceOpHom Q x y) ≫
          rightMappingSpaceOpInvCore Q x y ≫
          leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) = _
      rw [hfst1, ← SSet.opFunctor.map_comp_assoc, hfst2, hnat, Iso.inv_hom_id_assoc]
      rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  inv_hom_id := by
    apply pullback.hom_ext
    · have hfst1 : rightMappingSpaceOpHom Q x y ≫ rightMappingSpaceToOverSlice Q x y =
          SSet.opFunctor.map
            (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) :=
        pullback.lift_fst _ _ _
      have hfst2 : rightMappingSpaceOpInvCore Q x y ≫
            leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) =
          SSet.opFunctor.map (rightMappingSpaceToOverSlice Q x y) ≫
            (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom :=
        pullback.lift_fst _ _ _
      have hnat : (rightMappingSpaceToOverSlice Q x y) ≫
            (SSet.opFunctorCompOpFunctorIso.app (overSlice Q y)).inv =
          (SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y)).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map (rightMappingSpaceToOverSlice Q x y)) :=
        SSet.opFunctorCompOpFunctorIso.inv.naturality (rightMappingSpaceToOverSlice Q x y)
      have hcancel : (SSet.opFunctorCompOpFunctorIso.app (overSlice Q y)).inv ≫
          SSet.opFunctor.map
            (SSet.opFunctorCompOpFunctorIso.app (underSlice Q.op (y : Q.op _⦋0⦌))).hom = 𝟙 _ := by
        ext U z; rfl
      change ((SSet.opFunctorCompOpFunctorIso.app (rightMappingSpace Q x y)).inv ≫
            SSet.opFunctor.map (rightMappingSpaceOpInvCore Q x y)) ≫
          rightMappingSpaceOpHom Q x y ≫ rightMappingSpaceToOverSlice Q x y =
        𝟙 (rightMappingSpace Q x y) ≫ rightMappingSpaceToOverSlice Q x y
      rw [hfst1, Category.assoc, ← SSet.opFunctor.map_comp, hfst2, SSet.opFunctor.map_comp,
        ← Category.assoc, ← hnat, Category.assoc, hcancel]
      dsimp only [Functor.id_obj]
      rw [Category.comp_id, Category.id_comp]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- Simplicial isomorphism `((ihom Δ[1]).obj Q.op).op ≅ (ihom Δ[1]).obj Q`. -/
def ihomDelta1OpToDirectIso (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.op).op ≅ (ihom (Δ[1] : SSet.{u})).obj Q :=
  ihomDelta1OpIso Q.op ≪≫
    (ihom (Δ[1] : SSet.{u})).mapIso (SSet.opFunctorCompOpFunctorIso.app Q)

private lemma ihomDelta1OpHom_comp_eval1 (Q : SSet.{u}) :
    ihomDelta1OpHom Q ≫ internalHomEdgeEval₁ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₀ Q) := by
  ext U x
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (ihomDelta1OpHom Q).app U x) = _
  have h1 := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry
      (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
          ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (ihomDelta1OpHom Q).app U x) = _ at h1
  rw [h1]
  change SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)),
         SSet.opObjEquiv x)) =
    SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
         SSet.opObjEquiv x))
  congr 2

private lemma ihomDelta1OpToDirectIso_hom_eval0 (Q : SSet.{u}) :
    (ihomDelta1OpToDirectIso Q).hom ≫ internalHomEdgeEval₀ Q =
      SSet.opFunctor.map (internalHomEdgeEval₁ Q.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app Q).hom := by
  dsimp only [ihomDelta1OpToDirectIso, Iso.trans_hom, Functor.mapIso_hom, ihomDelta1OpIso]
  rw [Category.assoc]
  have hnat : (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom ≫
      internalHomEdgeEval₀ Q =
      internalHomEdgeEval₀ Q.op.op ≫ (SSet.opFunctorCompOpFunctorIso.app Q).hom := by
    ext U x; rfl
  rw [hnat, ← Category.assoc, ihomDelta1OpHom_comp_eval0 Q.op]

private lemma ihomDelta1OpToDirectIso_hom_eval1 (Q : SSet.{u}) :
    (ihomDelta1OpToDirectIso Q).hom ≫ internalHomEdgeEval₁ Q =
      SSet.opFunctor.map (internalHomEdgeEval₀ Q.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app Q).hom := by
  dsimp only [ihomDelta1OpToDirectIso, Iso.trans_hom, Functor.mapIso_hom, ihomDelta1OpIso]
  rw [Category.assoc]
  have hnat : (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom ≫
      internalHomEdgeEval₁ Q =
      internalHomEdgeEval₁ Q.op.op ≫ (SSet.opFunctorCompOpFunctorIso.app Q).hom := by
    ext U x; rfl
  rw [hnat, ← Category.assoc, ihomDelta1OpHom_comp_eval1 Q.op]

private lemma pre_delta1_uncurry (Q : SSet.{u}) (A : SSet.{u}) (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    MonoidalClosed.uncurry (f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q) =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) A ≫ f ≫ internalHomEdgeEval₀ Q := by
  rw [MonoidalClosed.uncurry_pre_app]
  ext U z
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, f.app U z.2) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        f.app U z.2)
  congr 2
  apply SSet.stdSimplex.ext; intro i
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) =
    (0 : Fin 2)
  rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)]
  rfl

private lemma pre_delta0_uncurry (Q : SSet.{u}) (A : SSet.{u}) (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    MonoidalClosed.uncurry (f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) A ≫ f ≫ internalHomEdgeEval₁ Q := by
  rw [MonoidalClosed.uncurry_pre_app]
  ext U z
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, f.app U z.2) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        f.app U z.2)
  congr 2
  apply SSet.stdSimplex.ext; intro i
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) =
    (1 : Fin 2)
  rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)]
  rfl

private lemma endpointFiber_snd_eval0 (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫ internalHomEdgeEval₀ Q =
      toDeltaZero (endpointFiber Q x y) ≫ endpointVertex Q x := by
  have h := congrArg (fun φ ↦ MonoidalClosed.uncurry
    (φ ≫ CartesianMonoidalCategory.fst ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q)))
    (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
  have h1 : endpointPoint Q x y ≫ CartesianMonoidalCategory.fst ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q) = MonoidalClosed.curry' (endpointVertex Q x) :=
    CartesianMonoidalCategory.lift_fst _ _
  have h2 : endpointEvaluation Q ≫ CartesianMonoidalCategory.fst ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q) = (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q :=
    CartesianMonoidalCategory.lift_fst _ _
  rw [Category.assoc, Category.assoc, h1, h2, MonoidalClosed.uncurry_natural_left] at h
  unfold MonoidalClosed.curry' at h
  rw [MonoidalClosed.uncurry_curry, pre_delta1_uncurry] at h
  ext U z
  have hz := congrFun (congrArg (fun φ ↦ φ.app U) h)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), z)
  exact hz.symm

private lemma endpointFiber_snd_eval1 (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫ internalHomEdgeEval₁ Q =
      toDeltaZero (endpointFiber Q x y) ≫ endpointVertex Q y := by
  have h := congrArg (fun φ ↦ MonoidalClosed.uncurry
    (φ ≫ CartesianMonoidalCategory.snd ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q)))
    (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
  have h1 : endpointPoint Q x y ≫ CartesianMonoidalCategory.snd ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q) = MonoidalClosed.curry' (endpointVertex Q y) :=
    CartesianMonoidalCategory.lift_snd _ _
  have h2 : endpointEvaluation Q ≫ CartesianMonoidalCategory.snd ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihom (Δ[0] : SSet.{u})).obj Q) = (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q :=
    CartesianMonoidalCategory.lift_snd _ _
  rw [Category.assoc, Category.assoc, h1, h2, MonoidalClosed.uncurry_natural_left] at h
  unfold MonoidalClosed.curry' at h
  rw [MonoidalClosed.uncurry_curry, pre_delta0_uncurry] at h
  ext U z
  have hz := congrFun (congrArg (fun φ ↦ φ.app U) h)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), z)
  exact hz.symm

private def endpointFiberOpHom (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ⟶ endpointFiber Q x y :=
  pullback.lift
    (CartesianMonoidalCategory.toUnit _)
    (SSet.opFunctor.map (pullback.snd _ _) ≫ (ihomDelta1OpToDirectIso Q).hom)
    (by
        apply CartesianMonoidalCategory.hom_ext
        · have h1 : endpointPoint Q x y ≫ CartesianMonoidalCategory.fst
              ((ihom (Δ[0] : SSet.{u})).obj Q) ((ihom (Δ[0] : SSet.{u})).obj Q) =
              MonoidalClosed.curry' (endpointVertex Q x) :=
            CartesianMonoidalCategory.lift_fst _ _
          have h2 : endpointEvaluation Q ≫ CartesianMonoidalCategory.fst
              ((ihom (Δ[0] : SSet.{u})).obj Q) ((ihom (Δ[0] : SSet.{u})).obj Q) =
              (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q :=
            CartesianMonoidalCategory.lift_fst _ _
          rw [Category.assoc, Category.assoc, Category.assoc, h1, h2]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          rw [← Category.assoc (SSet.opFunctor.map _) (ihomDelta1OpToDirectIso Q).hom,
            pre_delta1_uncurry, Category.assoc, ihomDelta1OpToDirectIso_hom_eval0]
          rw [← SSet.opFunctor.map_comp_assoc]
          rw [endpointFiber_snd_eval1 Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌),
            SSet.opFunctor.map_comp, Category.assoc]
          ext U z
          exact (endpointVertex_op_eq Q x U _).symm
        · have h1 : endpointPoint Q x y ≫ CartesianMonoidalCategory.snd
              ((ihom (Δ[0] : SSet.{u})).obj Q) ((ihom (Δ[0] : SSet.{u})).obj Q) =
              MonoidalClosed.curry' (endpointVertex Q y) :=
            CartesianMonoidalCategory.lift_snd _ _
          have h2 : endpointEvaluation Q ≫ CartesianMonoidalCategory.snd
              ((ihom (Δ[0] : SSet.{u})).obj Q) ((ihom (Δ[0] : SSet.{u})).obj Q) =
              (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q :=
            CartesianMonoidalCategory.lift_snd _ _
          rw [Category.assoc, Category.assoc, Category.assoc, h1, h2]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          rw [← Category.assoc (SSet.opFunctor.map _) (ihomDelta1OpToDirectIso Q).hom,
            pre_delta0_uncurry, Category.assoc, ihomDelta1OpToDirectIso_hom_eval1]
          rw [← SSet.opFunctor.map_comp_assoc]
          rw [endpointFiber_snd_eval0 Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌),
            SSet.opFunctor.map_comp, Category.assoc]
          ext U z
          exact (endpointVertex_op_eq Q y U _).symm)

private def endpointFiberOpInvCore (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (endpointFiber Q x y).op ⟶ endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) :=
  pullback.lift
    (CartesianMonoidalCategory.toUnit _)
    (SSet.opFunctor.map (pullback.snd _ _ ≫ (ihomDelta1OpToDirectIso Q).inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom)
    (by
            apply CartesianMonoidalCategory.hom_ext
            · have h1 : endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) ≫
                  CartesianMonoidalCategory.fst ((ihom (Δ[0] : SSet.{u})).obj Q.op)
                    ((ihom (Δ[0] : SSet.{u})).obj Q.op) =
                  MonoidalClosed.curry' (endpointVertex Q.op (y : Q.op _⦋0⦌)) :=
                CartesianMonoidalCategory.lift_fst _ _
              have h2 : endpointEvaluation Q.op ≫
                  CartesianMonoidalCategory.fst ((ihom (Δ[0] : SSet.{u})).obj Q.op)
                    ((ihom (Δ[0] : SSet.{u})).obj Q.op) =
                  (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q.op :=
                CartesianMonoidalCategory.lift_fst _ _
              rw [Category.assoc, Category.assoc, Category.assoc, h1, h2]
              apply MonoidalClosed.uncurry_injective
              rw [MonoidalClosed.uncurry_natural_left]
              unfold MonoidalClosed.curry'
              rw [MonoidalClosed.uncurry_curry]
              rw [← Category.assoc (SSet.opFunctor.map _)
                  (SSet.opFunctorCompOpFunctorIso.app _).hom,
                pre_delta1_uncurry, Category.assoc]
              have hnat : SSet.opFunctor.map (SSet.opFunctor.map (internalHomEdgeEval₀ Q.op)) ≫
                    (SSet.opFunctorCompOpFunctorIso.app Q.op).hom =
                  (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom ≫
                    internalHomEdgeEval₀ Q.op :=
                SSet.opFunctorCompOpFunctorIso.hom.naturality (internalHomEdgeEval₀ Q.op)
              rw [← hnat, ← SSet.opFunctor.map_comp_assoc]
              have hev : (ihomDelta1OpToDirectIso Q).inv ≫
                  SSet.opFunctor.map (internalHomEdgeEval₀ Q.op) =
                  internalHomEdgeEval₁ Q ≫ (SSet.opFunctorCompOpFunctorIso.app Q).inv := by
                rw [← cancel_epi (ihomDelta1OpToDirectIso Q).hom, Iso.hom_inv_id_assoc,
                  ← Category.assoc, ihomDelta1OpToDirectIso_hom_eval1, Category.assoc,
                  Iso.hom_inv_id, Category.comp_id]
              rw [Category.assoc, hev,
                ← Category.assoc (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
                  (internalHomEdgeEval₁ Q),
                endpointFiber_snd_eval1 Q x y,
                SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
              ext U z
              have hrev : SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0) =
                  SimplexCategory.const U.unop ⦋0⦌ 0 := by
                apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
                exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
              change SSet.opObjEquiv.symm
                  (Q.map (SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0)).op y) =
                SSet.opObjEquiv.symm (Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y)
              rw [hrev]
              rfl
            · have h1 : endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌) ≫
                  CartesianMonoidalCategory.snd ((ihom (Δ[0] : SSet.{u})).obj Q.op)
                    ((ihom (Δ[0] : SSet.{u})).obj Q.op) =
                  MonoidalClosed.curry' (endpointVertex Q.op (x : Q.op _⦋0⦌)) :=
                CartesianMonoidalCategory.lift_snd _ _
              have h2 : endpointEvaluation Q.op ≫
                  CartesianMonoidalCategory.snd ((ihom (Δ[0] : SSet.{u})).obj Q.op)
                    ((ihom (Δ[0] : SSet.{u})).obj Q.op) =
                  (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q.op :=
                CartesianMonoidalCategory.lift_snd _ _
              rw [Category.assoc, Category.assoc, Category.assoc, h1, h2]
              apply MonoidalClosed.uncurry_injective
              rw [MonoidalClosed.uncurry_natural_left]
              unfold MonoidalClosed.curry'
              rw [MonoidalClosed.uncurry_curry]
              rw [← Category.assoc (SSet.opFunctor.map _)
                  (SSet.opFunctorCompOpFunctorIso.app _).hom,
                pre_delta0_uncurry, Category.assoc]
              have hnat : SSet.opFunctor.map (SSet.opFunctor.map (internalHomEdgeEval₁ Q.op)) ≫
                    (SSet.opFunctorCompOpFunctorIso.app Q.op).hom =
                  (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom ≫
                    internalHomEdgeEval₁ Q.op :=
                SSet.opFunctorCompOpFunctorIso.hom.naturality (internalHomEdgeEval₁ Q.op)
              rw [← hnat, ← SSet.opFunctor.map_comp_assoc]
              have hev : (ihomDelta1OpToDirectIso Q).inv ≫
                  SSet.opFunctor.map (internalHomEdgeEval₁ Q.op) =
                  internalHomEdgeEval₀ Q ≫ (SSet.opFunctorCompOpFunctorIso.app Q).inv := by
                rw [← cancel_epi (ihomDelta1OpToDirectIso Q).hom, Iso.hom_inv_id_assoc,
                  ← Category.assoc, ihomDelta1OpToDirectIso_hom_eval0, Category.assoc,
                  Iso.hom_inv_id, Category.comp_id]
              rw [Category.assoc, hev,
                ← Category.assoc (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
                  (internalHomEdgeEval₀ Q),
                endpointFiber_snd_eval0 Q x y,
                SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
              ext U z
              have hrev : SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0) =
                  SimplexCategory.const U.unop ⦋0⦌ 0 := by
                apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
                exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
              change SSet.opObjEquiv.symm
                  (Q.map (SimplexCategory.rev.map (SimplexCategory.const U.unop ⦋0⦌ 0)).op x) =
                SSet.opObjEquiv.symm (Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x)
              rw [hrev]
              rfl)

/-- Simplicial isomorphism `(endpointFiber Q.op y x).op ≅ endpointFiber Q x y`. -/
def endpointFiberOpIso (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).op ≅
      endpointFiber Q x y where
  hom := endpointFiberOpHom Q x y
  inv :=
    (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y)).inv ≫
      SSet.opFunctor.map (endpointFiberOpInvCore Q x y)
  hom_inv_id := by
    apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id]
    rw [← cancel_epi (SSet.opFunctorCompOpFunctorIso.app
      (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).inv]
    rw [← cancel_mono (SSet.opFunctorCompOpFunctorIso.app
      (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom]
    have hrhs : ((SSet.opFunctorCompOpFunctorIso.app
            (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).inv ≫
          𝟙 _) ≫
        (SSet.opFunctorCompOpFunctorIso.app
          (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom = 𝟙 _ := by
      rw [Category.assoc, Category.id_comp, Iso.inv_hom_id]
    refine Eq.trans ?_ hrhs.symm
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · have hnat_inv : SSet.opFunctor.map (SSet.opFunctor.map (endpointFiberOpInvCore Q x y)) ≫
            (SSet.opFunctorCompOpFunctorIso.app
              (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom =
          (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y).op).hom ≫
            endpointFiberOpInvCore Q x y :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality (endpointFiberOpInvCore Q x y)
      have hcancel : SSet.opFunctor.map
            (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y)).inv ≫
          (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y).op).hom = 𝟙 _ := by
        ext U z; rfl
      have hsnd1 : endpointFiberOpInvCore Q x y ≫
            pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
              (endpointEvaluation Q.op) =
          SSet.opFunctor.map (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
            (ihomDelta1OpToDirectIso Q).inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom :=
        pullback.lift_snd _ _ _
      have hsnd2 : endpointFiberOpHom Q x y ≫
            pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) =
          SSet.opFunctor.map (pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
            (endpointEvaluation Q.op)) ≫ (ihomDelta1OpToDirectIso Q).hom :=
        pullback.lift_snd _ _ _
      have hnat : SSet.opFunctor.map (SSet.opFunctor.map
            (pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
              (endpointEvaluation Q.op))) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom =
          (SSet.opFunctorCompOpFunctorIso.app
            (endpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))).hom ≫
            pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
              (endpointEvaluation Q.op) :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality
          (pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
            (endpointEvaluation Q.op))
      simp only [Category.assoc, SSet.opFunctor.map_comp, Category.id_comp]
      rw [← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map (endpointFiberOpInvCore Q x y))),
        hnat_inv, Category.assoc, ← Category.assoc (SSet.opFunctor.map
          (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y)).inv),
        hcancel, Category.id_comp]
      change (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
          SSet.opFunctor.map (endpointFiberOpHom Q x y) ≫
          endpointFiberOpInvCore Q x y ≫
          pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
            (endpointEvaluation Q.op) = _
      rw [hsnd1, ← SSet.opFunctor.map_comp_assoc, ← Category.assoc (endpointFiberOpHom Q x y),
        hsnd2, Category.assoc, Iso.hom_inv_id, Category.comp_id, hnat, Iso.inv_hom_id_assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · have hsnd1 : endpointFiberOpHom Q x y ≫
            pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) =
          SSet.opFunctor.map (pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
            (endpointEvaluation Q.op)) ≫ (ihomDelta1OpToDirectIso Q).hom :=
        pullback.lift_snd _ _ _
      have hsnd2 : endpointFiberOpInvCore Q x y ≫
            pullback.snd (endpointPoint Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌))
              (endpointEvaluation Q.op) =
          SSet.opFunctor.map (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
            (ihomDelta1OpToDirectIso Q).inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom :=
        pullback.lift_snd _ _ _
      have hnat : (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
              (ihomDelta1OpToDirectIso Q).inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op).op).inv =
          (SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y)).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map
              (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
                (ihomDelta1OpToDirectIso Q).inv)) :=
        SSet.opFunctorCompOpFunctorIso.inv.naturality
          (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) ≫
            (ihomDelta1OpToDirectIso Q).inv)
      have hcancel : (SSet.opFunctorCompOpFunctorIso.app
            ((ihom (Δ[1] : SSet.{u})).obj Q.op).op).inv ≫
          SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app
            ((ihom (Δ[1] : SSet.{u})).obj Q.op)).hom = 𝟙 _ := by
        ext U z; rfl
      change ((SSet.opFunctorCompOpFunctorIso.app (endpointFiber Q x y)).inv ≫
            SSet.opFunctor.map (endpointFiberOpInvCore Q x y)) ≫
          endpointFiberOpHom Q x y ≫
          pullback.snd (endpointPoint Q x y) (endpointEvaluation Q) =
        𝟙 (endpointFiber Q x y) ≫ pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)
      rw [hsnd1, Category.assoc, ← SSet.opFunctor.map_comp_assoc, hsnd2,
        SSet.opFunctor.map_comp_assoc, ← Category.assoc, ← Category.assoc, ← hnat,
        Category.assoc, Category.assoc, ← Category.assoc (SSet.opFunctorCompOpFunctorIso.app _).inv,
        hcancel, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]

private lemma rightMappingSpaceToEndpointFiber_op_comm (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    SSet.opFunctor.map
        (leftMappingSpaceToEndpointFiber Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) ≫
      (endpointFiberOpIso Q x y).hom =
    (rightMappingSpaceOpIso Q x y).hom ≫ rightMappingSpaceToEndpointFiber Q x y := by
  apply pullback.hom_ext
  · exact Subsingleton.elim _ _
  · dsimp only [endpointFiberOpIso, rightMappingSpaceToEndpointFiber,
      leftMappingSpaceToEndpointFiber, endpointFiberOpHom]
    simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, ← SSet.opFunctor.map_comp, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    dsimp only [ihomDelta1OpToDirectIso, Iso.trans_hom, Functor.mapIso_hom,
      ihomDelta1OpIso, ihomDelta1OpHom]
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc (MonoidalCategory.whiskerLeft (Δ[1] : SSet.{u})
        (rightMappingSpaceOpIso Q x y).hom),
      ← MonoidalCategory.whiskerLeft_comp]
    have hlift : (rightMappingSpaceOpIso Q x y).hom ≫ rightMappingSpaceToOverSlice Q x y =
        SSet.opFunctor.map (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) :=
      pullback.lift_fst _ _ _
    rw [hlift]
    ext U z
    rcases U with ⟨m⟩
    rcases z with ⟨t, w⟩
    let u : (underSlice Q.op (y : Q.op _⦋0⦌)).obj (op m) :=
      (leftMappingSpaceToUnderSlice Q.op (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)).app
        (op m) (SSet.opObjEquiv w)
    have hL := congrFun (congrArg (fun φ ↦ φ.app (op m))
      (MonoidalClosed.uncurry_curry
        (((Δ[1] : SSet.{u}) ◁ leftMappingSpaceToUnderSlice Q.op
            (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) ≫
          underSliceConeCollapsePrism Q.op (y : Q.op _⦋0⦌))))
      (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op m) t),
        SSet.opObjEquiv w)
    change ((SSet.opFunctorCompOpFunctorIso.app Q).hom).app (op m)
        (SSet.opObjEquiv.symm
          ((MonoidalClosed.uncurry
              (MonoidalClosed.curry
                (((Δ[1] : SSet.{u}) ◁ leftMappingSpaceToUnderSlice Q.op
                    (y : Q.op _⦋0⦌) (x : Q.op _⦋0⦌)) ≫
                  underSliceConeCollapsePrism Q.op (y : Q.op _⦋0⦌)))).app (op m)
            (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op m) t),
              SSet.opObjEquiv w))) = _
    rw [hL]
    have h_app : ∀ (Z : SSet.{u}) {k : ℕ} (φ : (Δ[k] : SSet.{u}) ⟶ Z)
        (s : (Δ[k] : SSet.{u}).obj (op m)),
        φ.app (op m) s = Z.map (SSet.stdSimplex.objEquiv s).op (SSet.yonedaEquiv φ) := by
      intro Z k φ s
      have hnat := NatTrans.naturality_apply φ (SSet.stdSimplex.objEquiv s).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))
      have hs : (Δ[k] : SSet.{u}).map (SSet.stdSimplex.objEquiv s).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = s := by
        apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
      rw [hs] at hnat
      exact hnat
    change ((SSet.opFunctorCompOpFunctorIso.app Q).hom).app (op m)
        (SSet.opObjEquiv.symm
          ((underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u).app (op m)
            ((leftConeCollapseMap m.len).app (op m)
              (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op m) t),
                SSet.stdSimplex.objEquiv.symm (𝟙 m))))) =
      (overSliceSimplexToCone Q y (SSet.opObjEquiv.symm u)).app (op m)
        ((rightConeCollapseMap m.len).app (op m) (t, SSet.stdSimplex.objEquiv.symm (𝟙 m)))
    rw [h_app Q.op (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u),
      h_app Q (overSliceSimplexToCone Q y (SSet.opObjEquiv.symm u))]
    have h_yoneda : SSet.yonedaEquiv (overSliceSimplexToCone Q y (SSet.opObjEquiv.symm u)) =
        SSet.opObjEquiv (SSet.yonedaEquiv
          (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u)) := by
      unfold overSliceSimplexToCone
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h_yoneda]
    change Q.map (SimplexCategory.rev.map
        (SSet.stdSimplex.objEquiv
          ((leftConeCollapseMap m.len).app (op m)
            (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op m) t),
              SSet.stdSimplex.objEquiv.symm (𝟙 m))))).op
        (SSet.opObjEquiv (SSet.yonedaEquiv
          (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u))) =
      Q.map (SSet.stdSimplex.objEquiv
          ((rightConeCollapseMap m.len).app (op m)
            (t, SSet.stdSimplex.objEquiv.symm (𝟙 m)))).op
        (SSet.opObjEquiv (SSet.yonedaEquiv
          (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u)))
    apply congrArg (fun f : m ⟶ ⦋m.len + 1⦌ ↦
      Q.map f.op (SSet.opObjEquiv (SSet.yonedaEquiv
        (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u))))
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    change (if ((SSet.stdSimplex.objEquiv t).toOrderHom i.rev.rev).rev = 0
        then (0 : Fin (m.len + 2)) else i.rev.succ).rev =
      if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0
        then i.castSucc else Fin.last (m.len + 1)
    rw [Fin.rev_rev]
    by_cases h0 : (SSet.stdSimplex.objEquiv t).toOrderHom i = 0
    · simp [h0, Fin.rev_succ]
    · have h1 : (SSet.stdSimplex.objEquiv t).toOrderHom i = 1 := by
        generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = j at h0 ⊢
        fin_cases j <;> simp_all
      simp [h1, Fin.rev_zero]

/-- The cone-collapse comparison `rightMappingSpace Q x y ⟶ endpointFiber Q x y` is a
bicategorical equivalence for every quasicategory `Q` and vertices `x, y`. -/
theorem rightMappingSpaceToEndpointFiber_isBicategoricalEquivalence
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x y : Q _⦋0⦌)
    (hQ : SSet.Quasicategory (endpointFiber Q x y)) :
    IsBicategoricalEquivalence (rightMappingSpaceToEndpointFiberQCat Q x y hQ) := by
  let xOp : Q.op _⦋0⦌ := x
  let yOp : Q.op _⦋0⦌ := y
  have hQop : SSet.Quasicategory (endpointFiber Q.op yOp xOp) :=
    endpointFiber_quasicategory (opQCat ⟨Q, inferInstance⟩) yOp xOp
  have hLeft : IsBicategoricalEquivalence
      (leftMappingSpaceToEndpointFiberQCat Q.op yOp xOp hQop) :=
    leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence Q.op yOp xOp hQop
  have hLeftOp : IsBicategoricalEquivalence
      (opQCatMap (leftMappingSpaceToEndpointFiberQCat Q.op yOp xOp hQop)) :=
    isBicategoricalEquivalence_opQCatMap hLeft
  let eR : opQCat (leftMappingSpaceQCat Q.op yOp xOp) ≅ rightMappingSpaceQCat Q x y :=
    { hom := ObjectProperty.homMk (rightMappingSpaceOpIso Q x y).hom
      inv := ObjectProperty.homMk (rightMappingSpaceOpIso Q x y).inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (rightMappingSpaceOpIso Q x y).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (rightMappingSpaceOpIso Q x y).inv_hom_id }
  let eE : opQCat (endpointFiberQCat Q.op yOp xOp hQop) ≅ endpointFiberQCat Q x y hQ :=
    { hom := ObjectProperty.homMk (endpointFiberOpIso Q x y).hom
      inv := ObjectProperty.homMk (endpointFiberOpIso Q x y).inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (endpointFiberOpIso Q x y).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (endpointFiberOpIso Q x y).inv_hom_id }
  let _ : Category (rightMappingSpaceQCat Q x y ⟶ rightMappingSpaceQCat Q x y) :=
    SSet.QCat.bicategory.homCategory _ _
  let _ : Category (opQCat (leftMappingSpaceQCat Q.op yOp xOp) ⟶
      opQCat (leftMappingSpaceQCat Q.op yOp xOp)) :=
    SSet.QCat.bicategory.homCategory _ _
  let _ : Category (endpointFiberQCat Q x y hQ ⟶ endpointFiberQCat Q x y hQ) :=
    SSet.QCat.bicategory.homCategory _ _
  let _ : Category (opQCat (endpointFiberQCat Q.op yOp xOp hQop) ⟶
      opQCat (endpointFiberQCat Q.op yOp xOp hQop)) :=
    SSet.QCat.bicategory.homCategory _ _
  have heR_inv : IsBicategoricalEquivalence eR.inv :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso eR.inv_hom_id.symm) (eqToIso eR.hom_inv_id), rfl⟩
  have heE_hom : IsBicategoricalEquivalence eE.hom :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso eE.hom_inv_id.symm) (eqToIso eE.inv_hom_id), rfl⟩
  have hfac : eR.inv ≫ opQCatMap (leftMappingSpaceToEndpointFiberQCat Q.op yOp xOp hQop) ≫
      eE.hom = rightMappingSpaceToEndpointFiberQCat Q x y hQ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (rightMappingSpaceOpIso Q x y).inv ≫
        SSet.opFunctor.map (leftMappingSpaceToEndpointFiber Q.op yOp xOp) ≫
        (endpointFiberOpIso Q x y).hom =
      rightMappingSpaceToEndpointFiber Q x y
    rw [rightMappingSpaceToEndpointFiber_op_comm Q x y, Iso.inv_hom_id_assoc]
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp heR_inv
    (IsBicategoricalEquivalence.comp hLeftOp heE_hom)

/-! ## Section 3: Unconditional coherent-nerve endpoint-fiber and left-mapping-space bridge -/

section CoherentNerveBridge

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
variable [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)]

/-- The endpoint fiber of `SimplicialNerve C` between `X` and `Y` bundled as an object of `QCat`. -/
def coherentEndpointFiberQCat (X Y : C) : SSet.QCat.{u} :=
  endpointFiberQCat (CategoryTheory.SimplicialNerve C)
    (CoherentNerveMappingComparison.coherentNerveVertex C X)
    (CoherentNerveMappingComparison.coherentNerveVertex C Y)
    (endpointFiber_quasicategory
      ⟨CategoryTheory.SimplicialNerve C, inferInstance⟩
      (CoherentNerveMappingComparison.coherentNerveVertex C X)
      (CoherentNerveMappingComparison.coherentNerveVertex C Y))

/-- Canonical comparison `(X ⟶[SSet] Y) ⟶ endpointFiber (SimplicialNerve C) X Y` in `QCat`. -/
def coherentArrowEndpointFiberQCatMap (X Y : C) :
    CoherentNerveMappingComparison.coherentHomQCat C X Y ⟶ coherentEndpointFiberQCat C X Y :=
  CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap C X Y ≫
    rightMappingSpaceToEndpointFiberQCat (CategoryTheory.SimplicialNerve C)
      (CoherentNerveMappingComparison.coherentNerveVertex C X)
      (CoherentNerveMappingComparison.coherentNerveVertex C Y)
      (endpointFiber_quasicategory
        ⟨CategoryTheory.SimplicialNerve C, inferInstance⟩
        (CoherentNerveMappingComparison.coherentNerveVertex C X)
        (CoherentNerveMappingComparison.coherentNerveVertex C Y))

/-- For every Kan-enriched simplicial category `C` and objects `X, Y : C`, the canonical
comparison `(X ⟶[SSet] Y) ⟶ endpointFiber (SimplicialNerve C) X Y` is a bicategorical
equivalence. -/
theorem coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence (X Y : C) :
    IsBicategoricalEquivalence (coherentArrowEndpointFiberQCatMap C X Y) :=
  IsBicategoricalEquivalence.comp
    (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
      C X Y)
    (rightMappingSpaceToEndpointFiber_isBicategoricalEquivalence
      (CategoryTheory.SimplicialNerve C)
      (CoherentNerveMappingComparison.coherentNerveVertex C X)
      (CoherentNerveMappingComparison.coherentNerveVertex C Y)
      (endpointFiber_quasicategory
        ⟨CategoryTheory.SimplicialNerve C, inferInstance⟩
        (CoherentNerveMappingComparison.coherentNerveVertex C X)
        (CoherentNerveMappingComparison.coherentNerveVertex C Y)))

/-- Chosen quasi-inverse `endpointFiber (SimplicialNerve C) X Y ⟶ leftMappingSpace (SimplicialNerve C) X Y`
from `leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence`. -/
def coherentEndpointFiberToLeftMappingSpaceQCatMap (X Y : C) :
    coherentEndpointFiberQCat C X Y ⟶
      CoherentNerveMappingComparison.coherentLeftMappingSpaceQCat C X Y :=
  (leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence
    (CategoryTheory.SimplicialNerve C)
    (CoherentNerveMappingComparison.coherentNerveVertex C X)
    (CoherentNerveMappingComparison.coherentNerveVertex C Y)
    (endpointFiber_quasicategory
      ⟨CategoryTheory.SimplicialNerve C, inferInstance⟩
      (CoherentNerveMappingComparison.coherentNerveVertex C X)
      (CoherentNerveMappingComparison.coherentNerveVertex C Y))).choose.inv

/-- Canonical comparison `(X ⟶[SSet] Y) ⟶ leftMappingSpace (SimplicialNerve C) X Y` in `QCat`. -/
def coherentArrowLeftMappingSpaceQCatMap (X Y : C) :
    CoherentNerveMappingComparison.coherentHomQCat C X Y ⟶
      CoherentNerveMappingComparison.coherentLeftMappingSpaceQCat C X Y :=
  coherentArrowEndpointFiberQCatMap C X Y ≫
    coherentEndpointFiberToLeftMappingSpaceQCatMap C X Y

/-- For every Kan-enriched simplicial category `C` and objects `X, Y : C`, the canonical
comparison `(X ⟶[SSet] Y) ⟶ leftMappingSpace (SimplicialNerve C) X Y` is a bicategorical
equivalence. -/
theorem coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence (X Y : C) :
    IsBicategoricalEquivalence (coherentArrowLeftMappingSpaceQCatMap C X Y) := by
  let hL := leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence
    (CategoryTheory.SimplicialNerve C)
    (CoherentNerveMappingComparison.coherentNerveVertex C X)
    (CoherentNerveMappingComparison.coherentNerveVertex C Y)
    (endpointFiber_quasicategory
      ⟨CategoryTheory.SimplicialNerve C, inferInstance⟩
      (CoherentNerveMappingComparison.coherentNerveVertex C X)
      (CoherentNerveMappingComparison.coherentNerveVertex C Y))
  have hInv : IsBicategoricalEquivalence (coherentEndpointFiberToLeftMappingSpaceQCatMap C X Y) :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hL.choose.counit.symm hL.choose.unit.symm, rfl⟩
  exact IsBicategoricalEquivalence.comp
    (coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence C X Y) hInv

end CoherentNerveBridge

/-! ## Section 4: Specializations to metrizable DG simplicial categories -/

namespace MetrizableBoundedComplexes

namespace DrinfeldWord

/-- Unconditional bicategorical equivalence between the coefficient-changed original enriched hom
Kan complex and the right mapping space of `originalCoefficientDGQCat`. -/
theorem originalCoefficientDG_enrichedHom_rightMapping_isBicategoricalEquivalence_unconditional
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap
        OriginalCoefficientDGSimplicialCategory
        (originalCoefficientDGObject K) (originalCoefficientDGObject L)) :=
  CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
    OriginalCoefficientDGSimplicialCategory
    (originalCoefficientDGObject K) (originalCoefficientDGObject L)

/-- Unconditional bicategorical equivalence between the coefficient-changed original enriched hom
Kan complex and the endpoint fiber of `originalCoefficientDGQCat`. -/
theorem originalCoefficientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowEndpointFiberQCatMap
        OriginalCoefficientDGSimplicialCategory
        (originalCoefficientDGObject K) (originalCoefficientDGObject L)) :=
  coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence
    OriginalCoefficientDGSimplicialCategory
    (originalCoefficientDGObject K) (originalCoefficientDGObject L)

/-- Unconditional bicategorical equivalence between the coefficient-changed original enriched hom
Kan complex and the left mapping space of `originalCoefficientDGQCat`. -/
theorem originalCoefficientDG_enrichedHom_leftMapping_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowLeftMappingSpaceQCatMap
        OriginalCoefficientDGSimplicialCategory
        (originalCoefficientDGObject K) (originalCoefficientDGObject L)) :=
  coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence
    OriginalCoefficientDGSimplicialCategory
    (originalCoefficientDGObject K) (originalCoefficientDGObject L)

/-- Unconditional bicategorical equivalence between the corrected Drinfeld quotient enriched hom
Kan complex and the right mapping space of `correctedQuotientDGQCat`. -/
theorem correctedQuotientDG_enrichedHom_rightMapping_isBicategoricalEquivalence_unconditional
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap
        CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L)) :=
  CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGObject K) (correctedQuotientDGObject L)

/-- Unconditional bicategorical equivalence between the corrected Drinfeld quotient enriched hom
Kan complex and the endpoint fiber of `correctedQuotientDGQCat`. -/
theorem correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowEndpointFiberQCatMap
        CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L)) :=
  coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGObject K) (correctedQuotientDGObject L)

/-- Unconditional bicategorical equivalence between the corrected Drinfeld quotient enriched hom
Kan complex and the left mapping space of `correctedQuotientDGQCat`. -/
theorem correctedQuotientDG_enrichedHom_leftMapping_isBicategoricalEquivalence
    (K L : ComplexCategory) :
    IsBicategoricalEquivalence
      (coherentArrowLeftMappingSpaceQCatMap
        CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L)) :=
  coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGObject K) (correctedQuotientDGObject L)

end DrinfeldWord

end MetrizableBoundedComplexes

end LeanLCAExactChallenge.Infinity
