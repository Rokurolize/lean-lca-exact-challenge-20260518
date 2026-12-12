/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesContractible
import LeanLCAExactChallenge.Infinity.CoherentNerveHomotopyInverse
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeMappingEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGDoldKanEdge
import LeanLCAExactChallenge.Infinity.MetrizableDGStableSquareInput

/-!
# Replete full-subcomplex restriction and direct-DG relative precomposition reductions

This module provides unconditional reductions and comparisons toward
`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` (Obligation A):

1. **Replete full-subcomplex restriction of bicategorical equivalences**:
   Proves that any bicategorical equivalence `f : X ⟶ Y` in `SSet.QCat` restricts to a
   bicategorical equivalence on full subcomplexes spanned by any replete vertex predicate `P`
   on `Y` (closed under equivalences in `Y`). Proves that `InvertsMarkedEdges W` is replete
   in `ihom A Q`.
2. **Chain-homotopy localization reduction (Lurie HA 1.3.4.5)**:
   Defines `chainHomotopyEquivalenceEdgeMarking` on `nerve ComplexCategory`, proves that every
   chain homotopy equivalence is both a generated corrected weak equivalence and an equivalence
   edge in `directDGHomotopyCoherentNerve`, and reduces
   `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` (and hence
   `MetrizableDirectDGMappingLocalizationProperty`) unconditionally to
   `MappingQuasicategoryLocalizationProperty chainHomotopyEquivalenceEdgeMarking
   metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Replete full-subcomplex restriction of bicategorical equivalences -/

/-- The canonical non-degenerate `n`-simplex `id_[n]` of `Δ[n]`. -/
private abbrev stdSimplexId (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)

private lemma yonedaEquiv_eq_app {X : SSet.{u}} {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv f = f.app (op ⦋n⦌) (stdSimplexId n) := rfl

private lemma yonedaEquiv_symm_app_id {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋n⦌) (stdSimplexId n) = x :=
  Equiv.apply_symm_apply SSet.yonedaEquiv x

private lemma delta_yonedaEquiv {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ f) := by
  change X.map (SimplexCategory.δ i).op (f.app (op ⦋n + 1⦌) (stdSimplexId (n + 1))) = _
  rw [← NatTrans.naturality_apply]
  rfl

private lemma internalHomEvaluationAtVertex_apply_vertex
    {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (internalHomEvaluationAtVertex X Y x).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) =
      f.app (op ⦋0⦌) x := by
  apply (SSet.unitHomEquiv Y).symm.injective
  rw [unitHomEquiv_symm_natural, Equiv.symm_apply_apply]
  change MonoidalClosed.curry' f ≫ internalHomEvaluationAtVertex X Y x =
    (SSet.unitHomEquiv Y).symm (f.app (op ⦋0⦌) x)
  rw [unitHomEquiv_symm_natural]
  let p := (SSet.unitHomEquiv X).symm x
  change MonoidalClosed.curry' f ≫ (MonoidalCategory.leftUnitor _).inv ≫
      (p ⊗ₘ 𝟙 _) ≫ (ihom.ev X).app Y = p ≫ f
  calc
    _ = p ≫ (MonoidalCategory.rightUnitor X).inv ≫
        (X ◁ MonoidalClosed.curry' f) ≫ (ihom.ev X).app Y := by
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
      rw [MonoidalCategory.whisker_exchange_assoc]
      monoidal
    _ = p ≫ (MonoidalCategory.rightUnitor X).inv ≫
        (MonoidalCategory.rightUnitor X).hom ≫ f := by
      rw [MonoidalClosed.whiskerLeft_curry'_ihom_ev_app]
    _ = p ≫ f := by simp

/-- A vertex predicate on a simplicial set is replete when it is invariant under equivalence
edges. -/
def IsRepleteVertexPredicate {X : SSet.{u}} (P : X _⦋0⦌ → Prop) : Prop :=
  ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), EdgeIsEquivalence e → (P x ↔ P y)

/-- A full subcomplex on vertices bundled as an object of `SSet.QCat`. -/
def fullSubcomplexOnVerticesQCat (X : SSet.QCat.{u}) (P : X.obj _⦋0⦌ → Prop) :
    SSet.QCat.{u} :=
  haveI : SSet.Quasicategory X.obj := X.property
  ⟨(fullSubcomplexOnVertices X.obj P : SSet.{u}),
    fullSubcomplexOnVertices_quasicategory X.obj P⟩

/-- An edge in a full subcomplex on vertices of a quasicategory is an equivalence if and only
if its image in the ambient quasicategory is an equivalence. -/
theorem fullSubcomplexOnVertices_edgeIsEquivalence_iff
    {X : SSet.{u}} [SSet.Quasicategory X] (P : X _⦋0⦌ → Prop)
    {x y : (fullSubcomplexOnVertices X P : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge x y) :
    EdgeIsEquivalence e ↔
      EdgeIsEquivalence (e.map (fullSubcomplexOnVertices X P).ι) := by
  constructor
  · intro he
    exact he.map (fullSubcomplexOnVertices X P).ι
  · intro he
    let A := fullSubcomplexOnVertices X P
    have hxP : P x.val := (mem_fullSubcomplexOnVertices_zero_iff X P x.val).1 x.property
    have hyP : P y.val := (mem_fullSubcomplexOnVertices_zero_iff X P y.val).1 y.property
    let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence (e.map A.ι) he
    have hrange : SSet.Subcomplex.range ext.map ≤ A := by
      rintro U _ ⟨s, rfl⟩ i
      rw [← NatTrans.naturality_apply]
      let v := (CategoryTheory.nerve EquivalenceInterval.{u}).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op s
      have hv : CategoryTheory.nerveEquiv v = EquivalenceInterval.zero ∨
          CategoryTheory.nerveEquiv v = EquivalenceInterval.one := by
        cases h : CategoryTheory.nerveEquiv v with
        | zero => exact Or.inl rfl
        | one => exact Or.inr rfl
      have hv_eq : v = CategoryTheory.nerveEquiv.symm (CategoryTheory.nerveEquiv v) :=
        (CategoryTheory.nerveEquiv.symm_apply_apply v).symm
      rcases hv with hl | hr
      · have h0 : ext.map.app (op ⦋0⦌) v = x.val := by
          rw [hv_eq, hl]
          have hres := congrArg (fun φ ↦ φ.app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).δ 1 (stdSimplexId 1))) ext.restrict
          have hsrc : (SSet.yonedaEquiv.symm (e.map A.ι).edge).app (op ⦋0⦌)
              ((Δ[1] : SSet.{u}).δ 1 (stdSimplexId 1)) = x.val := by
            change (SSet.yonedaEquiv.symm (e.map A.ι).edge).app (op ⦋0⦌)
                ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplexId 1)) = _
            rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
            exact (e.map A.ι).src_eq
          have hl_eq : equivalenceIntervalInclusion.app (op ⦋0⦌)
              ((Δ[1] : SSet.{u}).δ 1 (stdSimplexId 1)) =
              CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero := by
            unfold equivalenceIntervalInclusion
            change (SSet.yonedaEquiv.symm
                (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge).app (op ⦋0⦌)
                ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplexId 1)) = _
            rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
            exact (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).src_eq
          rw [← hl_eq]
          exact hres.trans hsrc
        change P (ext.map.app (op ⦋0⦌) v)
        rw [h0]
        exact hxP
      · have h1 : ext.map.app (op ⦋0⦌) v = y.val := by
          rw [hv_eq, hr]
          have hres := congrArg (fun φ ↦ φ.app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).δ 0 (stdSimplexId 1))) ext.restrict
          have htgt : (SSet.yonedaEquiv.symm (e.map A.ι).edge).app (op ⦋0⦌)
              ((Δ[1] : SSet.{u}).δ 0 (stdSimplexId 1)) = y.val := by
            change (SSet.yonedaEquiv.symm (e.map A.ι).edge).app (op ⦋0⦌)
                ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplexId 1)) = _
            rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
            exact (e.map A.ι).tgt_eq
          have hr_eq : equivalenceIntervalInclusion.app (op ⦋0⦌)
              ((Δ[1] : SSet.{u}).δ 0 (stdSimplexId 1)) =
              CategoryTheory.nerveEquiv.symm EquivalenceInterval.one := by
            unfold equivalenceIntervalInclusion
            change (SSet.yonedaEquiv.symm
                (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge).app (op ⦋0⦌)
                ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplexId 1)) = _
            rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
            exact (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).tgt_eq
          rw [← hr_eq]
          exact hres.trans htgt
        change P (ext.map.app (op ⦋0⦌) v)
        rw [h1]
        exact hyP
    let ext' : EquivalenceIntervalExtension e :=
      { map := SSet.Subcomplex.lift ext.map hrange
        restrict := by
          apply (cancel_mono A.ι).1
          rw [Category.assoc, SSet.Subcomplex.lift_ι, ext.restrict]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl }
    exact ext'.edgeIsEquivalence

/-- Restrict a `2`-isomorphism in `SSet.QCat` to full subcomplexes on vertices. -/
noncomputable def fullSubcomplexOnVertices_twoIso
    {X Y : SSet.QCat.{u}} (PX : X.obj _⦋0⦌ → Prop) (PY : Y.obj _⦋0⦌ → Prop)
    {f g : fullSubcomplexOnVerticesQCat X PX ⟶ fullSubcomplexOnVerticesQCat Y PY}
    (i : @Iso (fullSubcomplexOnVerticesQCat X PX ⟶ Y)
      (SSet.QCat.bicategory.homCategory (fullSubcomplexOnVerticesQCat X PX) Y)
      (f ≫ ObjectProperty.homMk (fullSubcomplexOnVertices Y.obj PY).ι)
      (g ≫ ObjectProperty.homMk (fullSubcomplexOnVertices Y.obj PY).ι)) :
    @Iso (fullSubcomplexOnVerticesQCat X PX ⟶ fullSubcomplexOnVerticesQCat Y PY)
      (SSet.QCat.bicategory.homCategory
        (fullSubcomplexOnVerticesQCat X PX) (fullSubcomplexOnVerticesQCat Y PY))
      f g := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let X' := fullSubcomplexOnVerticesQCat X PX
  let Y' := fullSubcomplexOnVerticesQCat Y PY
  let ιY : Y' ⟶ Y := ObjectProperty.homMk (fullSubcomplexOnVertices Y.obj PY).ι
  let e := internalHomEdgeOfTwoIso i
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence i
  let H : X'.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  have hH_range : SSet.Subcomplex.range H ≤ fullSubcomplexOnVertices Y.obj PY := by
    rintro U _ ⟨p, rfl⟩ k
    rcases p with ⟨x, t⟩
    rw [← NatTrans.naturality_apply]
    let x₀ : X'.obj _⦋0⦌ := X'.obj.map (SimplexCategory.const ⦋0⦌ U.unop k).op x
    let t₀ : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop k).op t
    change PY (H.app (op ⦋0⦌) (x₀, t₀))
    have ht₀ : t₀ = (Δ[1] : SSet.{u}).δ 1 (stdSimplexId 1) ∨
        t₀ = (Δ[1] : SSet.{u}).δ 0 (stdSimplexId 1) := by
      have hfin : (SSet.stdSimplex.objEquiv t₀).toOrderHom 0 = 0 ∨
          (SSet.stdSimplex.objEquiv t₀).toOrderHom 0 = 1 := by
        generalize (SSet.stdSimplex.objEquiv t₀).toOrderHom 0 = a
        fin_cases a <;> simp
      rcases hfin with h0 | h1
      · left
        apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j; exact congrArg Fin.val h0
      · right
        apply SSet.stdSimplex.objEquiv.injective
        ext j; fin_cases j; exact congrArg Fin.val h1
    have heval : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌),
        H.app (op ⦋0⦌) (x₀, c) =
          (internalHomVertexMap X'.obj Y.obj
            ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) c)).app (op ⦋0⦌) x₀ := by
      intro c
      let v := (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) c
      have hv : ((SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj)).symm v).app (op ⦋0⦌) PUnit.unit =
          v := by
        simp [SSet.unitHomEquiv]
      have h1 : H.app (op ⦋0⦌) (x₀, c) = ((ihom.ev X'.obj).app Y.obj).app (op ⦋0⦌) (x₀, v) := by
        dsimp only [H, v]
        rw [MonoidalClosed.uncurry_eq]
        rfl
      have h2 : (internalHomVertexMap X'.obj Y.obj v).app (op ⦋0⦌) x₀ =
          ((ihom.ev X'.obj).app Y.obj).app (op ⦋0⦌) (x₀, v) := by
        dsimp only [internalHomVertexMap]
        rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_eq]
        change ((ihom.ev X'.obj).app Y.obj).app (op ⦋0⦌)
            (x₀, ((SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj)).symm v).app (op ⦋0⦌) PUnit.unit) = _
        rw [hv]
      exact h1.trans h2.symm
    rw [heval]
    rcases ht₀ with h0 | h1
    · rw [h0]
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).δ 1 (stdSimplexId 1)) =
          SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj)
            (MonoidalClosed.curry' (f ≫ ιY).hom) := by
        change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
              (stdSimplexId 1)) = _
        rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
        exact e.src_eq
      rw [hsrc]
      have hmap : internalHomVertexMap X'.obj Y.obj
          (SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj) (MonoidalClosed.curry' (f ≫ ιY).hom)) =
          (f ≫ ιY).hom := by
        unfold internalHomVertexMap
        rw [Equiv.symm_apply_apply]
        exact MonoidalClosed.uncurry'_curry' _
      rw [hmap]
      exact (mem_fullSubcomplexOnVertices_zero_iff Y.obj PY _).1
        (f.hom.app (op ⦋0⦌) x₀).property
    · rw [h1]
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).δ 0 (stdSimplexId 1)) =
          SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj)
            (MonoidalClosed.curry' (g ≫ ιY).hom) := by
        change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
            ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
              (stdSimplexId 1)) = _
        rw [NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
        exact e.tgt_eq
      rw [htgt]
      have hmap : internalHomVertexMap X'.obj Y.obj
          (SSet.unitHomEquiv ((ihom X'.obj).obj Y.obj) (MonoidalClosed.curry' (g ≫ ιY).hom)) =
          (g ≫ ιY).hom := by
        unfold internalHomVertexMap
        rw [Equiv.symm_apply_apply]
        exact MonoidalClosed.uncurry'_curry' _
      rw [hmap]
      exact (mem_fullSubcomplexOnVertices_zero_iff Y.obj PY _).1
        (g.hom.app (op ⦋0⦌) x₀).property
  let H' : X'.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y'.obj := SSet.Subcomplex.lift H hH_range
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom X'.obj).obj Y'.obj := MonoidalClosed.curry H'
  have hedgeMap_post : edgeMap ≫ ((ihom X'.obj).map ιY.hom) = SSet.yonedaEquiv.symm e.edge := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact SSet.Subcomplex.lift_ι H hH_range
  have hsrc' : ((ihom X'.obj).obj Y'.obj).δ 1 (SSet.yonedaEquiv edgeMap) =
      SSet.unitHomEquiv ((ihom X'.obj).obj Y'.obj) (MonoidalClosed.curry' f.hom) := by
    apply EnrichedMappingCylinder.internalHomVertexMap_injective
    have _ : Mono ιY.hom := show Mono (fullSubcomplexOnVertices Y.obj PY).ι by infer_instance
    apply (cancel_mono ιY.hom).1
    have hL : internalHomVertexMap X'.obj Y'.obj
          (((ihom X'.obj).obj Y'.obj).δ 1 (SSet.yonedaEquiv edgeMap)) ≫ ιY.hom =
        internalHomVertexMap X'.obj Y.obj
          (((ihom X'.obj).map ιY.hom).app (op ⦋0⦌)
            (((ihom X'.obj).obj Y'.obj).δ 1 (SSet.yonedaEquiv edgeMap))) := by
      unfold internalHomVertexMap
      rw [unitHomEquiv_symm_natural]
      simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_right]
    rw [hL]
    change internalHomVertexMap X'.obj Y.obj
        ((((ihom X'.obj).map ιY.hom).app (op ⦋0⦌))
          (((ihom X'.obj).obj Y'.obj).map (SimplexCategory.δ (1 : Fin 2)).op
            (SSet.yonedaEquiv edgeMap))) = _
    rw [NatTrans.naturality_apply]
    have hyon : ((ihom X'.obj).map ιY.hom).app (op ⦋1⦌) (SSet.yonedaEquiv edgeMap) = e.edge := by
      have h := congrArg SSet.yonedaEquiv hedgeMap_post
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    rw [hyon]
    change internalHomVertexMap X'.obj Y.obj (((ihom X'.obj).obj Y.obj).δ 1 e.edge) = _
    rw [e.src_eq]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      MonoidalClosed.uncurry'_curry', MonoidalClosed.uncurry'_curry']
    rfl
  have htgt' : ((ihom X'.obj).obj Y'.obj).δ 0 (SSet.yonedaEquiv edgeMap) =
      SSet.unitHomEquiv ((ihom X'.obj).obj Y'.obj) (MonoidalClosed.curry' g.hom) := by
    apply EnrichedMappingCylinder.internalHomVertexMap_injective
    have _ : Mono ιY.hom := show Mono (fullSubcomplexOnVertices Y.obj PY).ι by infer_instance
    apply (cancel_mono ιY.hom).1
    have hL : internalHomVertexMap X'.obj Y'.obj
          (((ihom X'.obj).obj Y'.obj).δ 0 (SSet.yonedaEquiv edgeMap)) ≫ ιY.hom =
        internalHomVertexMap X'.obj Y.obj
          (((ihom X'.obj).map ιY.hom).app (op ⦋0⦌)
            (((ihom X'.obj).obj Y'.obj).δ 0 (SSet.yonedaEquiv edgeMap))) := by
      unfold internalHomVertexMap
      rw [unitHomEquiv_symm_natural]
      simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_right]
    rw [hL]
    change internalHomVertexMap X'.obj Y.obj
        ((((ihom X'.obj).map ιY.hom).app (op ⦋0⦌))
          (((ihom X'.obj).obj Y'.obj).map (SimplexCategory.δ (0 : Fin 2)).op
            (SSet.yonedaEquiv edgeMap))) = _
    rw [NatTrans.naturality_apply]
    have hyon : ((ihom X'.obj).map ιY.hom).app (op ⦋1⦌) (SSet.yonedaEquiv edgeMap) = e.edge := by
      have h := congrArg SSet.yonedaEquiv hedgeMap_post
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    rw [hyon]
    change internalHomVertexMap X'.obj Y.obj (((ihom X'.obj).obj Y.obj).δ 0 e.edge) = _
    rw [e.tgt_eq]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      MonoidalClosed.uncurry'_curry', MonoidalClosed.uncurry'_curry']
    rfl
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom X'.obj).obj Y'.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom X'.obj).obj Y'.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk (SSet.yonedaEquiv edgeMap) hsrc' htgt'
  refine twoIsoOfInternalHomPointwiseEquivalence e' fun x ↦ ?_
  rw [fullSubcomplexOnVertices_edgeIsEquivalence_iff PY]
  have happ_eq : ((internalHomEdgeApp e' x).map ιY.hom).edge = (internalHomEdgeApp e x).edge := by
    have hnat_ev : internalHomEvaluationAtVertex X'.obj Y'.obj x ≫ ιY.hom =
        ((ihom X'.obj).map ιY.hom) ≫ internalHomEvaluationAtVertex X'.obj Y.obj x := by
      unfold internalHomEvaluationAtVertex
      have hnat : (ihom.ev X'.obj).app Y'.obj ≫ ιY.hom =
          (X'.obj ◁ (ihom X'.obj).map ιY.hom) ≫ (ihom.ev X'.obj).app Y.obj := by
        exact ((ihom.ev X'.obj).naturality ιY.hom).symm
      rw [Category.assoc, Category.assoc, hnat]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
      rw [MonoidalCategory.whisker_exchange_assoc]
    have hyon : ((ihom X'.obj).map ιY.hom).app (op ⦋1⦌) e'.edge = e.edge := by
      have h := congrArg SSet.yonedaEquiv hedgeMap_post
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    simp only [internalHomEdgeApp, SSet.Edge.map_edge, SSet.Edge.castEndpoints_edge]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hnat_ev (op ⦋1⦌)) e'.edge
    simpa [hyon] using h1
  have he_x : EdgeIsEquivalence (internalHomEdgeApp e x) :=
    internalHomEdgeApp_isEquivalence e he x
  have hx1 : (f.hom.app (op ⦋0⦌) x).val = (f ≫ ιY).hom.app (op ⦋0⦌) x := rfl
  have hx2 : (g.hom.app (op ⦋0⦌) x).val = (g ≫ ιY).hom.app (op ⦋0⦌) x := rfl
  have hedge : (internalHomEdgeApp e' x).map ιY.hom =
      SSet.Edge.castEndpoints hx1.symm hx2.symm (internalHomEdgeApp e x) := by
    apply SSet.Edge.ext
    simpa using happ_eq
  change EdgeIsEquivalence ((internalHomEdgeApp e' x).map ιY.hom)
  rw [hedge]
  exact he_x.castEndpoints hx1.symm hx2.symm

/-- **Replete full-subcomplex restriction**: a bicategorical equivalence `f : X ⟶ Y` between
quasicategories restricts to a bicategorical equivalence between full subcomplexes spanned by
a replete vertex predicate `P` on `Y` and its preimage `P ∘ f₀` on `X`. -/
theorem fullSubcomplexOnVertices_isBicategoricalEquivalence_of_replete
    {X Y : SSet.QCat.{u}} (f : X ⟶ Y) (hf : IsBicategoricalEquivalence f)
    (P : Y.obj _⦋0⦌ → Prop) (hP : IsRepleteVertexPredicate P) :
    let PX : X.obj _⦋0⦌ → Prop := fun x ↦ P (f.hom.app (op ⦋0⦌) x)
    have hf_range : SSet.Subcomplex.range ((fullSubcomplexOnVertices X.obj PX).ι ≫ f.hom) ≤
        fullSubcomplexOnVertices Y.obj P := by
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      change P (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.hom.app U s))
      rw [← NatTrans.naturality_apply]
      exact hs i
    let f' : fullSubcomplexOnVerticesQCat X PX ⟶ fullSubcomplexOnVerticesQCat Y P :=
      ObjectProperty.homMk
        (SSet.Subcomplex.lift ((fullSubcomplexOnVertices X.obj PX).ι ≫ f.hom) hf_range)
    IsBicategoricalEquivalence f' := by
  intro PX hf_range f'
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  obtain ⟨e, rfl⟩ := hf
  let X' := fullSubcomplexOnVerticesQCat X PX
  let Y' := fullSubcomplexOnVerticesQCat Y P
  let ιX : X' ⟶ X := ObjectProperty.homMk (fullSubcomplexOnVertices X.obj PX).ι
  let ιY : Y' ⟶ Y := ObjectProperty.homMk (fullSubcomplexOnVertices Y.obj P).ι
  have hf'_ι : f' ≫ ιY = ιX ≫ e.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.Subcomplex.lift_ι ((fullSubcomplexOnVertices X.obj PX).ι ≫ e.hom.hom) hf_range
  have hinv_range : SSet.Subcomplex.range (ιY.hom ≫ e.inv.hom) ≤
      fullSubcomplexOnVertices X.obj PX := by
    rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
    change P (e.hom.hom.app (op ⦋0⦌)
      (X.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (e.inv.hom.app U s)))
    rw [← NatTrans.naturality_apply]
    let y₀ : Y.obj _⦋0⦌ := Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op s
    have hy₀ : P y₀ := hs i
    let ec := internalHomEdgeOfTwoIso e.counit
    have hec : EdgeIsEquivalence ec := internalHomEdgeOfTwoIso_isEquivalence e.counit
    have hec_y : EdgeIsEquivalence (internalHomEdgeApp ec y₀) :=
      internalHomEdgeApp_isEquivalence ec hec y₀
    exact (hP (internalHomEdgeApp ec y₀) hec_y).2 hy₀
  let g' : Y' ⟶ X' :=
    ObjectProperty.homMk (SSet.Subcomplex.lift (ιY.hom ≫ e.inv.hom) hinv_range)
  have hg'_ι : g' ≫ ιX = ιY ≫ e.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.Subcomplex.lift_ι (ιY.hom ≫ e.inv.hom) hinv_range
  let _ : Category (X' ⟶ X) := SSet.QCat.bicategory.homCategory X' X
  let _ : Category (Y' ⟶ Y) := SSet.QCat.bicategory.homCategory Y' Y
  let _ : Category (X' ⟶ X') := SSet.QCat.bicategory.homCategory X' X'
  let _ : Category (Y' ⟶ Y') := SSet.QCat.bicategory.homCategory Y' Y'
  have hunit_eq : (f' ≫ g') ≫ ιX = ιX ≫ (e.hom ≫ e.inv) := by
    rw [Category.assoc, hg'_ι, ← Category.assoc, hf'_ι, Category.assoc]
  have hcounit_eq : (g' ≫ f') ≫ ιY = ιY ≫ (e.inv ≫ e.hom) := by
    rw [Category.assoc, hf'_ι, ← Category.assoc, hg'_ι, Category.assoc]
  let unitAmb : 𝟙 X' ≫ ιX ≅ (f' ≫ g') ≫ ιX :=
    (Bicategory.leftUnitor ιX) ≪≫ (Bicategory.rightUnitor ιX).symm ≪≫
      Bicategory.whiskerLeftIso ιX e.unit ≪≫ (eqToIso hunit_eq).symm
  let counitAmb : (g' ≫ f') ≫ ιY ≅ 𝟙 Y' ≫ ιY :=
    eqToIso hcounit_eq ≪≫ Bicategory.whiskerLeftIso ιY e.counit ≪≫
      (Bicategory.rightUnitor ιY) ≪≫ (Bicategory.leftUnitor ιY).symm
  let unit : 𝟙 X' ≅ f' ≫ g' := fullSubcomplexOnVertices_twoIso PX PX unitAmb
  let counit : g' ≫ f' ≅ 𝟙 Y' := fullSubcomplexOnVertices_twoIso P P counitAmb
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- `InvertsMarkedEdges W` is a replete vertex predicate on `ihom A Q`. -/
theorem invertsMarkedEdges_isReplete
    {A : SSet.{u}} (W : EdgeMarking A) (Q : SSet.QCat.{u}) :
    IsRepleteVertexPredicate (X := (ihom A).obj Q.obj)
      fun v ↦ InvertsMarkedEdges W (internalHomVertexMap A Q.obj v) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom A).obj Q.obj) := quasicategory_ihom
  intro v₁ v₂ e he
  let F₁ : A ⟶ Q.obj := internalHomVertexMap A Q.obj v₁
  let F₂ : A ⟶ Q.obj := internalHomVertexMap A Q.obj v₂
  have hsrc : v₁ = SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F₁) := by
    unfold F₁ internalHomVertexMap
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have htgt : v₂ = SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F₂) := by
    unfold F₂ internalHomVertexMap
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F₁))
      (SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F₂)) :=
    SSet.Edge.castEndpoints hsrc.symm htgt.symm e
  have he' : EdgeIsEquivalence e' := he.castEndpoints hsrc.symm htgt.symm
  have hnat_ho : ∀ (a : A _⦋1⦌),
      IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F₁)) ↔
        IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F₂)) := by
    intro a
    let H : A ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e'.edge)
    let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫ H
    let m001 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
      SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩
    let m011 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
      SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩
    let ι₀ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift
        (SSet.stdSimplex.map m001)
        (SSet.stdSimplex.map m011)
    let ι₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift
        (SSet.stdSimplex.map m011)
        (SSet.stdSimplex.map m001)
    let x := A.δ 1 a
    let y := A.δ 0 a
    let ex : SSet.Edge (F₁.app (op ⦋0⦌) x) (F₂.app (op ⦋0⦌) x) :=
      SSet.Edge.castEndpoints
        (internalHomEvaluationAtVertex_apply_vertex F₁ x).symm
        (internalHomEvaluationAtVertex_apply_vertex F₂ x).symm
        (e'.map (internalHomEvaluationAtVertex A Q.obj x))
    let ey : SSet.Edge (F₁.app (op ⦋0⦌) y) (F₂.app (op ⦋0⦌) y) :=
      SSet.Edge.castEndpoints
        (internalHomEvaluationAtVertex_apply_vertex F₁ y).symm
        (internalHomEvaluationAtVertex_apply_vertex F₂ y).symm
        (e'.map (internalHomEvaluationAtVertex A Q.obj y))
    have hex : EdgeIsEquivalence ex :=
      (he'.map (internalHomEvaluationAtVertex A Q.obj x)).castEndpoints _ _
    have hey : EdgeIsEquivalence ey :=
      (he'.map (internalHomEvaluationAtVertex A Q.obj y)).castEndpoints _ _
    have hface_const : ∀ (i : Fin 2),
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ i) ≫
            SSet.yonedaEquiv.symm a =
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) ≫
            (SSet.unitHomEquiv A).symm (A.δ i a) := by
      intro i
      have h1 : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.yonedaEquiv.symm a =
          SSet.yonedaEquiv.symm (A.δ i a) := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h2 : SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
            SSet.yonedaEquiv.symm (A.δ i a) =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv A).symm (A.δ i a) := by
        ext U u
        change (SSet.yonedaEquiv.symm (A.δ i a)).app U
            ((SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U u) =
          ((SSet.unitHomEquiv A).symm (A.δ i a)).app U PUnit.unit
        have hconst : (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U u =
            (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (stdSimplexId 0) :=
          Subsingleton.elim _ _
        have hunit : (PUnit.unit : (𝟙_ SSet.{u}).obj U) =
            (𝟙_ SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op PUnit.unit := rfl
        rw [hconst, NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
        rw [hunit, NatTrans.naturality_apply]
        have hv : ((SSet.unitHomEquiv A).symm (A.δ i a)).app (op ⦋0⦌) PUnit.unit = A.δ i a := by
          simp [SSet.unitHomEquiv]
        rw [hv]
      rw [Functor.map_comp, Category.assoc, h1, h2]
    have hface_e_const : ∀ (i : Fin 2) (F : A ⟶ Q.obj),
        ((ihom A).obj Q.obj).δ i e'.edge =
          SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F) →
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ i) ≫
            SSet.yonedaEquiv.symm e'.edge =
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) ≫ MonoidalClosed.curry' F := by
      intro i F hF
      have h1 : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.yonedaEquiv.symm e'.edge =
          SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F)) := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
      have h2 : SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
            SSet.yonedaEquiv.symm
              (SSet.unitHomEquiv ((ihom A).obj Q.obj) (MonoidalClosed.curry' F)) =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' F := by
        ext U u
        have hconst : (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U u =
            (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (stdSimplexId 0) :=
          Subsingleton.elim _ _
        have hunit : (PUnit.unit : (𝟙_ SSet.{u}).obj U) =
            (𝟙_ SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op PUnit.unit := rfl
        change (SSet.yonedaEquiv.symm _).app U
            ((SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U u) =
          (MonoidalClosed.curry' F).app U PUnit.unit
        rw [hconst, NatTrans.naturality_apply, yonedaEquiv_symm_app_id]
        rw [hunit, NatTrans.naturality_apply]
        rfl
      rw [Functor.map_comp, Category.assoc, h1, h2]
    have hι0_d0 : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₀ ≫ sq =
        SSet.yonedaEquiv.symm a ≫ F₂ := by
      have hc1 : SimplexCategory.δ (0 : Fin 3) ≫ m001 = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      have hc2 : SimplexCategory.δ (0 : Fin 3) ≫ m011 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      dsimp only [sq, H]
      rw [MonoidalClosed.uncurry_eq]
      have hlift : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₀ ≫
            (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
            (A ◁ SSet.yonedaEquiv.symm e'.edge) =
          SSet.yonedaEquiv.symm a ≫ (MonoidalCategory.rightUnitor A).inv ≫
            (A ◁ MonoidalClosed.curry' F₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [ι₀, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.rightUnitor_inv_fst, Category.comp_id]
          rw [← CategoryTheory.Functor.map_comp_assoc, hc1, CategoryTheory.Functor.map_id,
            Category.id_comp]
        · simp only [ι₀, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
            CartesianMonoidalCategory.rightUnitor_inv_snd_assoc,
            SemiCartesianMonoidalCategory.comp_toUnit_assoc]
          rw [← Functor.map_comp_assoc, hc2, hface_e_const (0 : Fin 2) F₂ e'.tgt_eq]
      calc
        _ = (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₀ ≫
              (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
              (A ◁ SSet.yonedaEquiv.symm e'.edge)) ≫ (ihom.ev A).app Q.obj := by
          simp [Category.assoc]
        _ = SSet.yonedaEquiv.symm a ≫ (MonoidalCategory.rightUnitor A).inv ≫
              (A ◁ MonoidalClosed.curry' F₂) ≫ (ihom.ev A).app Q.obj := by
          rw [hlift]; simp [Category.assoc]
        _ = SSet.yonedaEquiv.symm a ≫ F₂ := by
          rw [MonoidalClosed.whiskerLeft_curry'_ihom_ev_app]; simp
    have hι1_d2 : SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₁ ≫ sq =
        SSet.yonedaEquiv.symm a ≫ F₁ := by
      have hc1 : SimplexCategory.δ (2 : Fin 3) ≫ m011 = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      have hc2 : SimplexCategory.δ (2 : Fin 3) ≫ m001 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      dsimp only [sq, H]
      rw [MonoidalClosed.uncurry_eq]
      have hlift : SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₁ ≫
            (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
            (A ◁ SSet.yonedaEquiv.symm e'.edge) =
          SSet.yonedaEquiv.symm a ≫ (MonoidalCategory.rightUnitor A).inv ≫
            (A ◁ MonoidalClosed.curry' F₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.rightUnitor_inv_fst, Category.comp_id]
          rw [← CategoryTheory.Functor.map_comp_assoc, hc1, CategoryTheory.Functor.map_id,
            Category.id_comp]
        · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
            CartesianMonoidalCategory.rightUnitor_inv_snd_assoc,
            SemiCartesianMonoidalCategory.comp_toUnit_assoc]
          rw [← Functor.map_comp_assoc, hc2, hface_e_const (1 : Fin 2) F₁ e'.src_eq]
      calc
        _ = (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₁ ≫
              (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
              (A ◁ SSet.yonedaEquiv.symm e'.edge)) ≫ (ihom.ev A).app Q.obj := by
          simp [Category.assoc]
        _ = SSet.yonedaEquiv.symm a ≫ (MonoidalCategory.rightUnitor A).inv ≫
              (A ◁ MonoidalClosed.curry' F₁) ≫ (ihom.ev A).app Q.obj := by
          rw [hlift]; simp [Category.assoc]
        _ = SSet.yonedaEquiv.symm a ≫ F₁ := by
          rw [MonoidalClosed.whiskerLeft_curry'_ihom_ev_app]; simp
    have hι1_d0 : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₁ ≫ sq =
        SSet.yonedaEquiv.symm e'.edge ≫ internalHomEvaluationAtVertex A Q.obj y := by
      have hc1 : SimplexCategory.δ (0 : Fin 3) ≫ m011 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      have hc2 : SimplexCategory.δ (0 : Fin 3) ≫ m001 = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      dsimp only [sq, H, internalHomEvaluationAtVertex]
      rw [MonoidalClosed.uncurry_eq]
      have hlift : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₁ ≫
            (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
            (A ◁ SSet.yonedaEquiv.symm e'.edge) =
          SSet.yonedaEquiv.symm e'.edge ≫ (MonoidalCategory.leftUnitor _).inv ≫
            ((SSet.unitHomEquiv A).symm y ⊗ₘ 𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.leftUnitor_inv_fst_assoc,
            SemiCartesianMonoidalCategory.comp_toUnit_assoc]
          rw [← Functor.map_comp_assoc, hc1, hface_const (0 : Fin 2)]
        · simp only [ι₁, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
            CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.leftUnitor_inv_snd,
            Category.comp_id]
          rw [← CategoryTheory.Functor.map_comp_assoc, hc2, CategoryTheory.Functor.map_id,
            Category.id_comp]
      calc
        _ = (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ ι₁ ≫
              (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
              (A ◁ SSet.yonedaEquiv.symm e'.edge)) ≫ (ihom.ev A).app Q.obj := by
          simp [Category.assoc]
        _ = _ := by rw [hlift]; simp [Category.assoc]
    have hι0_d2' : SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₀ ≫ sq =
        SSet.yonedaEquiv.symm e'.edge ≫ internalHomEvaluationAtVertex A Q.obj x := by
      have hc1 : SimplexCategory.δ (2 : Fin 3) ≫ m001 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      have hc2 : SimplexCategory.δ (2 : Fin 3) ≫ m011 = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      dsimp only [sq, H, internalHomEvaluationAtVertex]
      rw [MonoidalClosed.uncurry_eq]
      have hlift : SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₀ ≫
            (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
            (A ◁ SSet.yonedaEquiv.symm e'.edge) =
          SSet.yonedaEquiv.symm e'.edge ≫ (MonoidalCategory.leftUnitor _).inv ≫
            ((SSet.unitHomEquiv A).symm x ⊗ₘ 𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [ι₀, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.leftUnitor_inv_fst_assoc,
            SemiCartesianMonoidalCategory.comp_toUnit_assoc]
          rw [← Functor.map_comp_assoc, hc1, hface_const (1 : Fin 2)]
        · simp only [ι₀, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
            CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.leftUnitor_inv_snd,
            Category.comp_id]
          rw [← CategoryTheory.Functor.map_comp_assoc, hc2, CategoryTheory.Functor.map_id,
            Category.id_comp]
      calc
        _ = (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ ι₀ ≫
              (SSet.yonedaEquiv.symm a ▷ (Δ[1] : SSet.{u})) ≫
              (A ◁ SSet.yonedaEquiv.symm e'.edge)) ≫ (ihom.ev A).app Q.obj := by
          simp [Category.assoc]
        _ = _ := by rw [hlift]; simp [Category.assoc]
    let diag : SSet.Edge (F₁.app (op ⦋0⦌) x) (F₂.app (op ⦋0⦌) y) :=
      SSet.Edge.mk (SSet.yonedaEquiv (ι₀ ≫ sq) |> Q.obj.δ 1) (by
        have hδ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← Functor.map_comp,
          hδ, Functor.map_comp, Category.assoc, hι0_d2', ← delta_yonedaEquiv]
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        simpa [ex] using ex.src_eq)
      (by
        have hδ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i; rfl
        rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← Functor.map_comp,
          hδ, Functor.map_comp, Category.assoc, hι0_d0, ← delta_yonedaEquiv]
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact ((SSet.Edge.mk' a).map F₂).tgt_eq)
    have hdiag_eq : Q.obj.δ 1 (SSet.yonedaEquiv (ι₁ ≫ sq)) = diag.edge := by
      change Q.obj.δ 1 (SSet.yonedaEquiv (ι₁ ≫ sq)) = Q.obj.δ 1 (SSet.yonedaEquiv (ι₀ ≫ sq))
      have hδ : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ ι₁ =
          SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, ι₀, ι₁, CartesianMonoidalCategory.lift_fst, ← Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        · simp only [Category.assoc, ι₀, ι₁, CartesianMonoidalCategory.lift_snd, ← Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
      rw [delta_yonedaEquiv, delta_yonedaEquiv]
      congr 1
      rw [← Category.assoc, hδ, Category.assoc]
    have hs₀ : SSet.Edge.CompStruct ex ((SSet.Edge.mk' a).map F₂) diag := by
      refine SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (ι₀ ≫ sq)) ?_ ?_ rfl
      · rw [delta_yonedaEquiv, hι0_d2', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        simp [ex]
      · rw [delta_yonedaEquiv, hι0_d0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
    have hs₁ : SSet.Edge.CompStruct ((SSet.Edge.mk' a).map F₁) ey diag := by
      refine SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (ι₁ ≫ sq)) ?_ ?_ hdiag_eq
      · rw [delta_yonedaEquiv, hι1_d2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      · rw [delta_yonedaEquiv, hι1_d0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        simp [ey]
    have heq_ho :
        edgeHomotopyClass ex ≫ edgeHomotopyClass ((SSet.Edge.mk' a).map F₂) =
          edgeHomotopyClass ((SSet.Edge.mk' a).map F₁) ≫ edgeHomotopyClass ey :=
      (SSet.Truncated.HomotopyCategory.homMk_comp_homMk hs₀.toTruncated).trans
        (SSet.Truncated.HomotopyCategory.homMk_comp_homMk hs₁.toTruncated).symm
    let _ : IsIso (edgeHomotopyClass ex) := hex
    let _ : IsIso (edgeHomotopyClass ey) := hey
    constructor
    · intro h1
      let _ : IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F₁)) := h1
      have hcomp : IsIso (edgeHomotopyClass ex ≫ edgeHomotopyClass ((SSet.Edge.mk' a).map F₂)) := by
        rw [heq_ho]; infer_instance
      exact IsIso.of_isIso_comp_left (edgeHomotopyClass ex) _
    · intro h2
      let _ : IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F₂)) := h2
      have hcomp : IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F₁) ≫ edgeHomotopyClass ey) := by
        rw [← heq_ho]; infer_instance
      exact IsIso.of_isIso_comp_right _ (edgeHomotopyClass ey)
  constructor
  · intro h1 a ha
    exact (hnat_ho a).1 (h1 a ha)
  · intro h2 a ha
    exact (hnat_ho a).2 (h2 a ha)

/-! ## Section 2: Submarking localization transfer and Lurie HA 1.3.4.5 reduction -/

/-- Any strict isomorphism in `SSet.QCat` is a bicategorical equivalence. -/
private theorem isBicategoricalEquivalence_of_iso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory X X
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-- **Submarking localization transfer**: if `ell : A ⟶ B` is a mapping-quasicategory
localization at a submarking `W₀ ≤ W`, and `WB` is the corresponding marking on `B`
(so `G : B ⟶ Q` inverts `WB` iff `ell ≫ G` inverts `W`), then precomposition along `ell`
induces a bicategorical equivalence from `WB`-inverting functors to `W`-inverting functors. -/
theorem relativeInternalHomPrecomp_isBicategoricalEquivalence_of_submarking
    {A B : SSet.QCat.{u}} (W₀ W : EdgeMarking A.obj) (WB : EdgeMarking B.obj)
    (ell : A ⟶ B)
    (hW₀ : ∀ e, W₀.marked e → W.marked e)
    (hloc : MappingQuasicategoryLocalizationProperty W₀ ell)
    (Q : SSet.QCat.{u})
    (hWB_iff : ∀ (G : B.obj ⟶ Q.obj),
      InvertsMarkedEdges WB G ↔ InvertsMarkedEdges W (ell.hom ≫ G)) :
    have hrange : SSet.Subcomplex.range
        ((relativeInternalHom WB Q.obj).ι ≫ internalHomPrecomp ell.hom Q.obj) ≤
        relativeInternalHom W Q.obj := by
      have _ : SSet.Quasicategory Q.obj := Q.property
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      change InvertsMarkedEdges W (internalHomVertexMap A.obj Q.obj
        (((ihom A.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((internalHomPrecomp ell.hom Q.obj).app U s)))
      rw [← NatTrans.naturality_apply, internalHomVertexMap_precomp]
      exact (hWB_iff _).1 (hs i)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (SSet.Subcomplex.lift
          ((relativeInternalHom WB Q.obj).ι ≫ internalHomPrecomp ell.hom Q.obj) hrange) :
        relativeInternalHomQCat WB Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB) ⟶
          relativeInternalHomQCat W Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) := by
  intro hrange
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom B.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨loc⟩ := hloc.universal Q
  let X : SSet.QCat.{u} := internalHomQCat B.obj Q.obj loc.sourceQuasicategory
  let Y : SSet.QCat.{u} := relativeInternalHomQCat W₀ Q.obj loc.targetQuasicategory
  let f : X ⟶ Y := ObjectProperty.homMk loc.comparison
  have hf : IsBicategoricalEquivalence f := loc.isEquivalence
  let P : Y.obj _⦋0⦌ → Prop :=
    fun v ↦ InvertsMarkedEdges W (internalHomVertexMap A.obj Q.obj v.val)
  have hP : IsRepleteVertexPredicate P := by
    intro v₁ v₂ e he
    exact invertsMarkedEdges_isReplete W Q
      (e.map (relativeInternalHom W₀ Q.obj).ι)
      (he.map (relativeInternalHom W₀ Q.obj).ι)
  let PX : X.obj _⦋0⦌ → Prop := fun x ↦ P (f.hom.app (op ⦋0⦌) x)
  have hPX_iff : ∀ x : ((ihom B.obj).obj Q.obj) _⦋0⦌,
      PX x ↔ InvertsMarkedEdges WB (internalHomVertexMap B.obj Q.obj x) := by
    intro x
    have hval : (loc.comparison.app (op ⦋0⦌) x).val =
        (internalHomPrecomp ell.hom Q.obj).app (op ⦋0⦌) x := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app loc.comparison_comp_inclusion (op ⦋0⦌)) x
      simpa using h
    change InvertsMarkedEdges W (internalHomVertexMap A.obj Q.obj (loc.comparison.app (op ⦋0⦌) x).val) ↔ _
    rw [hval, internalHomVertexMap_precomp]
    exact (hWB_iff _).symm
  have hf_range : SSet.Subcomplex.range ((fullSubcomplexOnVertices X.obj PX).ι ≫ f.hom) ≤
      fullSubcomplexOnVertices Y.obj P := by
    rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
    change P (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.hom.app U s))
    rw [← NatTrans.naturality_apply]
    exact hs i
  let f' : fullSubcomplexOnVerticesQCat X PX ⟶ fullSubcomplexOnVerticesQCat Y P :=
    ObjectProperty.homMk
      (SSet.Subcomplex.lift ((fullSubcomplexOnVertices X.obj PX).ι ≫ f.hom) hf_range)
  have hf' : IsBicategoricalEquivalence f' :=
    fullSubcomplexOnVertices_isBicategoricalEquivalence_of_replete f hf P hP
  let XB : SSet.QCat.{u} :=
    relativeInternalHomQCat WB Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)
  let YA : SSet.QCat.{u} :=
    relativeInternalHomQCat W Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)
  have hX_sub : relativeInternalHom WB Q.obj = fullSubcomplexOnVertices X.obj PX := by
    apply le_antisymm
    · rintro U s hs i
      exact (hPX_iff _).2 (hs i)
    · rintro U s hs i
      exact (hPX_iff _).1 (hs i)
  let eX : XB ≅ fullSubcomplexOnVerticesQCat X PX :=
    { hom := ObjectProperty.homMk (SSet.Subcomplex.homOfLE (le_of_eq hX_sub))
      inv := ObjectProperty.homMk (SSet.Subcomplex.homOfLE (le_of_eq hX_sub.symm))
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
        simp
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices X.obj PX).ι).1
        simp }
  have hW_le_W₀ : relativeInternalHom W Q.obj ≤ relativeInternalHom W₀ Q.obj := by
    rintro U s hs i e he
    exact hs i e (hW₀ e he)
  let eY_hom : (fullSubcomplexOnVertices Y.obj P : SSet.{u}) ⟶ (relativeInternalHom W Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift
      ((fullSubcomplexOnVertices Y.obj P).ι ≫ (relativeInternalHom W₀ Q.obj).ι) (by
        rintro U _ ⟨⟨⟨s, hs₀⟩, hs⟩, rfl⟩ i
        exact hs i)
  let eY_inv : (relativeInternalHom W Q.obj : SSet.{u}) ⟶ (fullSubcomplexOnVertices Y.obj P : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hW_le_W₀) (by
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      exact hs i)
  let eY : fullSubcomplexOnVerticesQCat Y P ≅ YA :=
    { hom := ObjectProperty.homMk eY_hom
      inv := ObjectProperty.homMk eY_inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices Y.obj P).ι).1
        apply (cancel_mono (relativeInternalHom W₀ Q.obj).ι).1
        simp [eY_hom, eY_inv]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        simp [eY_hom, eY_inv] }
  have hfac : eX.hom ≫ f' ≫ eY.hom =
      (ObjectProperty.homMk
        (SSet.Subcomplex.lift
          ((relativeInternalHom WB Q.obj).ι ≫ internalHomPrecomp ell.hom Q.obj) hrange) :
        XB ⟶ YA) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    change (SSet.Subcomplex.homOfLE (le_of_eq hX_sub) ≫
      SSet.Subcomplex.lift
        ((fullSubcomplexOnVertices X.obj PX).ι ≫ f.hom) hf_range ≫
      eY_hom) ≫ (relativeInternalHom W Q.obj).ι = _
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι,
      ← Category.assoc (SSet.Subcomplex.lift _ hf_range), SSet.Subcomplex.lift_ι,
      ← Category.assoc, SSet.Subcomplex.homOfLE_ι_assoc]
    change (relativeInternalHom WB Q.obj).ι ≫
        loc.comparison ≫ (relativeInternalHom W₀ Q.obj).ι =
      SSet.Subcomplex.lift
        ((relativeInternalHom WB Q.obj).ι ≫ internalHomPrecomp ell.hom Q.obj) hrange ≫
        (relativeInternalHom W Q.obj).ι
    rw [loc.comparison_comp_inclusion, SSet.Subcomplex.lift_ι]
  rw [← hfac]
  exact (isBicategoricalEquivalence_of_iso eX).comp
    (hf'.comp (isBicategoricalEquivalence_of_iso eY))

namespace MetrizableBoundedComplexes

/-- The edge marking on `nerve ComplexCategory` consisting of chain homotopy equivalences. -/
def chainHomotopyEquivalenceEdgeMarking :
    EdgeMarking (CategoryTheory.nerve ComplexCategory) where
  marked e := ∃ (K L : ComplexCategory) (f : K ⟶ L),
    HomologicalComplex.homotopyEquivalences MetrizableLCA (ComplexShape.up ℤ)
      ((BoundedComplexCategory.ι MetrizableLCA).map f) ∧
    e = (CategoryTheory.nerve.edgeMk f).edge
  id_marked x := by
    refine ⟨CategoryTheory.nerveEquiv x, CategoryTheory.nerveEquiv x, 𝟙 _,
      ⟨HomotopyEquiv.refl _, by simp⟩, ?_⟩
    rw [CategoryTheory.nerve.edgeMk_id]
    exact congrArg (fun z ↦ (SSet.Edge.id z).edge)
      (CategoryTheory.nerveEquiv.symm_apply_apply x).symm

/-- Every chain homotopy equivalence edge is marked in `relativeNerveEdgeMarking relativeCategory`. -/
theorem chainHomotopyEquivalenceEdgeMarking_le_relativeNerveEdgeMarking :
    ∀ e, chainHomotopyEquivalenceEdgeMarking.marked e →
      (relativeNerveEdgeMarking relativeCategory).marked e := by
  rintro e ⟨K, L, f, hf, rfl⟩
  refine ⟨K, L, f, ?_, rfl⟩
  exact correctedWeakEquivalence_le_generated _
    (boundedExactWeakEquivalenceWithCycles_of_homotopyEquiv (C := MetrizableLCA) hf)

/-- Construct an edge in the direct-DG mapping simplicial set from a chain homotopy between
two morphisms of bounded complexes. -/
noncomputable def directDGMappingEdgeOfHomotopy
    {X Y : DirectDGSimplicialCategory} {a b : X ⟶ Y}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA).map (directDGToComplexFunctor.map b))
      ((BoundedComplexCategory.ι MetrizableLCA).map (directDGToComplexFunctor.map a))) :
    SSet.Edge
      (SimplicialCategory.homEquiv' X Y a)
      (SimplicialCategory.homEquiv' X Y b) := by
  let K : ComplexCategory := directDGObjectEquiv.symm X
  let L : ComplexCategory := directDGObjectEquiv.symm Y
  let a₀ : K ⟶ L := directDGToComplexFunctor.map a
  let b₀ : K ⟶ L := directDGToComplexFunctor.map b
  let T := dgMappingDirectZModuleChainComplex K L
  let xa : T.X 0 := (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L).symm a₀
  let c :=
    CochainComplex.HomComplex.Cochain.equivHomotopy
      ((BoundedComplexCategory.ι MetrizableLCA).map b₀)
      ((BoundedComplexCategory.ι MetrizableLCA).map a₀) H
  have hc_eq : CochainComplex.HomComplex.Cochain.ofHom
        ((BoundedComplexCategory.ι MetrizableLCA).map b₀) =
      CochainComplex.HomComplex.δ (-1) 0 c.1 +
        CochainComplex.HomComplex.Cochain.ofHom
          ((BoundedComplexCategory.ι MetrizableLCA).map a₀) := c.2
  have hn : ¬ ComplexShape.embeddingDownNat.BoundaryLE 1 := by
    rw [show ComplexShape.embeddingDownNat.BoundaryLE 1 ↔ (1 : ℕ) = 0 by
      simpa [ComplexShape.embeddingDownNat, ComplexShape.embeddingUpIntLE] using
        ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 1]
    omega
  let h1 : T.X 1 :=
    ((dgHomZModuleCochainComplex K L).truncLE'XIso
      ComplexShape.embeddingDownNat rfl hn).inv.hom c.1
  have hh1_toRes :
      (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
        ComplexShape.embeddingDownNat).f 1).hom h1 = c.1 := by
    let HC := dgHomZModuleCochainComplex K L
    have hn' : ¬ ComplexShape.embeddingDownNat.op.BoundaryGE 1 := by simpa using hn
    change ((HC.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 1).hom
        ((HC.truncLE'XIso ComplexShape.embeddingDownNat rfl hn).inv.hom c.1) = c.1
    rw [show (HC.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 1 =
        (HC.truncLE'XIso ComplexShape.embeddingDownNat rfl hn).hom by
      dsimp [HomologicalComplex.truncLE'ToRestriction]
      rw [(HC.op).restrictionToTruncGE'_f_eq_iso_hom_iso_inv
        ComplexShape.embeddingDownNat.op rfl hn']
      dsimp [HomologicalComplex.restrictionXIso, HomologicalComplex.truncLE'XIso]
      simp]
    exact ConcreteCategory.congr_hom
      (Iso.inv_hom_id_assoc (HC.truncLE'XIso ComplexShape.embeddingDownNat rfl hn) (𝟙 _)) c.1
  have hdh1_res : (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
      ComplexShape.embeddingDownNat).f 0).hom ((T.d 1 0).hom h1) =
      CochainComplex.HomComplex.δ (-1) 0 c.1 := by
    have hcomm := ((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
      ComplexShape.embeddingDownNat).comm 1 0
    have happ := ConcreteCategory.congr_hom hcomm h1
    have happ' : (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
        ComplexShape.embeddingDownNat).f 0).hom ((T.d 1 0).hom h1) =
        (((dgHomZModuleCochainComplex K L).restriction
          ComplexShape.embeddingDownNat).d 1 0).hom
        ((((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
          ComplexShape.embeddingDownNat).f 1).hom h1) := by
      exact happ.symm
    rw [happ', hh1_toRes]
    rfl
  have hxa_res : (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
      ComplexShape.embeddingDownNat).f 0).hom xa =
      CochainComplex.HomComplex.Cochain.ofHom
        ((BoundedComplexCategory.ι MetrizableLCA).map a₀) := by
    let x' := (dgMappingZModuleChainComplexIsoDirect K L).inv.f 0 xa
    have hx' : (dgMappingZModuleChainComplexIsoDirect K L).hom.f 0 x' = xa :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom
          (dgMappingZModuleChainComplexIsoDirect K L).inv_hom_id 0) xa
    have hval : dgMappingZModuleChainComplexZeroEquivBoundedHom K L x' = a₀ :=
      Equiv.apply_symm_apply (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L) a₀
    rw [← hx']
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    change p + 0 = q at hpq
    have hq : p = q := by omega
    subst hq
    have hz := dgMappingZModuleZeroCochain_f_eq_boundedHom K L x' p
    rw [hval] at hz
    exact hz
  let s1 : (SimplicialCategory.sHom X Y) _⦋1⦌ :=
    doldKanGammaOneSimplex T xa h1
  refine SSet.Edge.mk s1 ?_ ?_
  · apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).injective
    change dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
        (((AlgebraicTopology.DoldKan.Γ₀.obj T).δ 1).hom (doldKanGammaOneSimplex T xa h1)) = _
    rw [doldKanGammaOneSimplex_delta_one,
      dgMappingDirectZModuleVerticesEquivBoundedMorphisms_splitting_zero]
    have ha1 : dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L xa = a₀ :=
      Equiv.apply_symm_apply _ _
    exact ha1
  · apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).injective
    change dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
        (((AlgebraicTopology.DoldKan.Γ₀.obj T).δ 0).hom (doldKanGammaOneSimplex T xa h1)) = _
    rw [doldKanGammaOneSimplex_delta_zero,
      dgMappingDirectZModuleVerticesEquivBoundedMorphisms_splitting_zero]
    apply dgMappingDirectZModuleChainComplexZeroEquivBoundedHom_eq_of_toRestriction_eq
    rw [map_add, hxa_res, hdh1_res, add_comm]
    exact hc_eq.symm

/-- Every chain homotopy equivalence becomes an equivalence edge in
`directDGHomotopyCoherentNerve`. -/
theorem metrizableComplexNerveToDirectDGHomotopyCoherentNerve_invertsChainHomotopyEquivalences :
    InvertsMarkedEdges chainHomotopyEquivalenceEdgeMarking
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve := by
  rintro e ⟨K, L, f, ⟨heq, hf_eq⟩, rfl⟩
  let invF : L ⟶ K := (BoundedComplexCategory.ι MetrizableLCA).preimage heq.inv
  have hinv_map : (BoundedComplexCategory.ι MetrizableLCA).map invF = heq.inv :=
    (BoundedComplexCategory.ι MetrizableLCA).map_preimage heq.inv
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let F := E.inverse
  let X := F.obj K
  let Y := F.obj L
  let f' : X ⟶ Y := F.map f
  let g' : Y ⟶ X := F.map invF
  let ι := BoundedComplexCategory.ι MetrizableLCA
  let εK : directDGToComplexFunctor.obj X ≅ K := E.counitIso.app K
  let εL : directDGToComplexFunctor.obj Y ≅ L := E.counitIso.app L
  have hright_conj :
      directDGToComplexFunctor.map (f' ≫ g') = εK.hom ≫ (f ≫ invF) ≫ εK.inv := by
    have h1 : directDGToComplexFunctor.map (F.map (f ≫ invF)) ≫ εK.hom =
        εK.hom ≫ (f ≫ invF) := E.counitIso.hom.naturality (f ≫ invF)
    have hcomp : f' ≫ g' = F.map (f ≫ invF) := (F.map_comp f invF).symm
    rw [hcomp]
    calc
      directDGToComplexFunctor.map (F.map (f ≫ invF))
          = directDGToComplexFunctor.map (F.map (f ≫ invF)) ≫ (εK.hom ≫ εK.inv) := by
              rw [εK.hom_inv_id, Category.comp_id]
      _ = (directDGToComplexFunctor.map (F.map (f ≫ invF)) ≫ εK.hom) ≫ εK.inv :=
            (Category.assoc _ _ _).symm
      _ = (εK.hom ≫ (f ≫ invF)) ≫ εK.inv := congrArg (· ≫ εK.inv) h1
      _ = εK.hom ≫ (f ≫ invF) ≫ εK.inv := Category.assoc _ _ _
  have hleft_conj :
      directDGToComplexFunctor.map (g' ≫ f') = εL.hom ≫ (invF ≫ f) ≫ εL.inv := by
    have h1 : directDGToComplexFunctor.map (F.map (invF ≫ f)) ≫ εL.hom =
        εL.hom ≫ (invF ≫ f) := E.counitIso.hom.naturality (invF ≫ f)
    have hcomp : g' ≫ f' = F.map (invF ≫ f) := (F.map_comp invF f).symm
    rw [hcomp]
    calc
      directDGToComplexFunctor.map (F.map (invF ≫ f))
          = directDGToComplexFunctor.map (F.map (invF ≫ f)) ≫ (εL.hom ≫ εL.inv) := by
              rw [εL.hom_inv_id, Category.comp_id]
      _ = (directDGToComplexFunctor.map (F.map (invF ≫ f)) ≫ εL.hom) ≫ εL.inv :=
            (Category.assoc _ _ _).symm
      _ = (εL.hom ≫ (invF ≫ f)) ≫ εL.inv := congrArg (· ≫ εL.inv) h1
      _ = εL.hom ≫ (invF ≫ f) ≫ εL.inv := Category.assoc _ _ _
  have hH_right : Homotopy
      (ι.map (directDGToComplexFunctor.map (f' ≫ g')))
      (ι.map (directDGToComplexFunctor.map (𝟙 X))) := by
    rw [hright_conj, directDGToComplexFunctor.map_id, ι.map_comp, ι.map_comp, ι.map_comp,
      ι.map_id, ← hf_eq, hinv_map]
    have h1 : Homotopy (ι.map εK.hom ≫ (heq.hom ≫ heq.inv) ≫ ι.map εK.inv)
        (ι.map εK.hom ≫ 𝟙 _ ≫ ι.map εK.inv) :=
      (heq.homotopyHomInvId.compRight (ι.map εK.inv)).compLeft (ι.map εK.hom)
    refine h1.trans (Homotopy.ofEq ?_)
    rw [Category.id_comp, ← ι.map_comp, εK.hom_inv_id, ι.map_id]
  have hH_left : Homotopy
      (ι.map (directDGToComplexFunctor.map (g' ≫ f')))
      (ι.map (directDGToComplexFunctor.map (𝟙 Y))) := by
    rw [hleft_conj, directDGToComplexFunctor.map_id, ι.map_comp, ι.map_comp, ι.map_comp,
      ι.map_id, ← hf_eq, hinv_map]
    have h1 : Homotopy (ι.map εL.hom ≫ (heq.inv ≫ heq.hom) ≫ ι.map εL.inv)
        (ι.map εL.hom ≫ 𝟙 _ ≫ ι.map εL.inv) :=
      (heq.homotopyInvHomId.compRight (ι.map εL.inv)).compLeft (ι.map εL.hom)
    refine h1.trans (Homotopy.ofEq ?_)
    rw [Category.id_comp, ← ι.map_comp, εL.hom_inv_id, ι.map_id]
  let d : CoherentNerveHomotopyInverse.HomotopyInverseData DirectDGSimplicialCategory f' :=
    { inverse := g'
      rightPath := directDGMappingEdgeOfHomotopy (a := 𝟙 X) (b := f' ≫ g') hH_right
      leftPath := directDGMappingEdgeOfHomotopy (a := 𝟙 Y) (b := g' ≫ f') hH_left }
  have heq_edge : EdgeIsEquivalence
      (CoherentNerveHomotopyInverse.TriangleData.coherentEdge DirectDGSimplicialCategory f') :=
    CoherentNerveHomotopyInverse.coherentEdge_isEquivalence_of_homotopyInverse
      DirectDGSimplicialCategory f' d
  refine edgeIsEquivalence_of_edge_eq _ _ ?_ heq_edge
  change (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋1⦌))
      (CategoryTheory.nerve.edgeMk f).edge =
    (CoherentNerveHomotopyInverse.TriangleData.coherentEdge DirectDGSimplicialCategory f').edge
  change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
      ((CategoryTheory.nerveMap F).app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f).edge) =
    (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
      (CategoryTheory.nerve.edgeMk
        (CategoryTheory.ForgetEnrichment.homOf SSet (CategoryTheory.eHomEquiv SSet f'))).edge
  congr 1
  refine CategoryTheory.ComposableArrows.ext₁ rfl rfl ?_
  simp [f', CategoryTheory.nerve.edgeMk]
  rfl

/-- **Lurie HA 1.3.4.5 reduction (relative precomposition)**: if the canonical comparison
`nerve ComplexCategory ⟶ directDGHomotopyCoherentNerve` is the mapping-quasicategory
localization at chain homotopy equivalences, then `directDGRelativeInternalHomPrecompQCat Q`
is a bicategorical equivalence for every target quasicategory `Q`. -/
theorem directDGRelativeInternalHomPrecomp_isBicategoricalEquivalence_of_chainHomotopyLocalization
    (hloc : MappingQuasicategoryLocalizationProperty
      chainHomotopyEquivalenceEdgeMarking
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap)
    (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have hsub := relativeInternalHomPrecomp_isBicategoricalEquivalence_of_submarking
    (A := metrizableComplexNerveQCat)
    (B := directDGHomotopyCoherentNerveQCat)
    chainHomotopyEquivalenceEdgeMarking
    (relativeNerveEdgeMarking relativeCategory)
    directDGCoherentNerveEdgeMarking
    metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap
    chainHomotopyEquivalenceEdgeMarking_le_relativeNerveEdgeMarking
    hloc Q
    (fun G ↦ invertsMarkedEdges_directDGCoherentNerve_iff G)
  exact hsub

/-- **Lurie HA 1.3.4.5 reduction (Obligation A)**: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`
follows unconditionally from `MappingQuasicategoryLocalizationProperty` of
`nerve ComplexCategory ⟶ directDGHomotopyCoherentNerve` at chain homotopy equivalences
(completely eliminating `MetrizableLCA`'s exact structure and `CorrectedWeakEquivalence`). -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_chainHomotopyLocalization
    (hloc : MappingQuasicategoryLocalizationProperty
      chainHomotopyEquivalenceEdgeMarking
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp.2
    (directDGRelativeInternalHomPrecomp_isBicategoricalEquivalence_of_chainHomotopyLocalization
      hloc)

/-- **Lurie HA 1.3.4.5 reduction (mapping localization)**: `MetrizableDirectDGMappingLocalizationProperty`
follows unconditionally from chain-homotopy localization of `nerve ComplexCategory ⟶
directDGHomotopyCoherentNerve`. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_chainHomotopyLocalization
    (hloc : MappingQuasicategoryLocalizationProperty
      chainHomotopyEquivalenceEdgeMarking
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_baseChange
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_chainHomotopyLocalization hloc)

end MetrizableBoundedComplexes

end LeanLCAExactChallenge.Infinity
