import LeanLCAExactChallenge.Infinity.MetrizableDGRoofFiberGroupoidification
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofFibration

/-!
# Direct-DG Roof Fiber Groupoidification & Smooth Base-Change Reduction for `hfib`

This module builds the non-circular Cisinski 7.2.8 over-`A` / over-`L` fibrant-replacement and
smooth base-change infrastructure for the fiberwise groupoidification obligation `hfib` of both:
- **Group 1 (Left-roof / under-slice)**: `underSliceLeftRoof(A, W_sat, x)_b ⟶ Map_L(ell x, ell b)`
- **Group 2 (Right-roof / over-slice)**: `overSliceRightRoof(A, W_sat, x)_b ⟶ Map_L(ell b, ell x)`
-/

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory Simplicial

namespace LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv

open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.LeftRoofFiberLocalization
open LeanLCAExactChallenge.Infinity.RoofFiberGroupoidification

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

private lemma edgeIsEquivalence_of_edge_eq_drfe {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂)
    (h : e₁.edge = e₂.edge)
    (he₂ : EdgeIsEquivalence e₂) : EdgeIsEquivalence e₁ := by
  have hx : x₁ = x₂ := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hy : y₁ = y₂ := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst hx; subst hy
  exact (SSet.Edge.ext h).symm ▸ he₂

private lemma isBicategoricalEquivalence_relativePrecomp_of_marking_eq
    {X Y : SSet.{u}} {WX₁ WX₂ : EdgeMarking X} {WY₁ WY₂ : EdgeMarking Y}
    (hX : WX₁ = WX₂) (hY : WY₁ = WY₂) (f : X ⟶ Y)
    (hf₁ : ∀ e, WX₁.marked e → WY₁.marked (f.app (op ⦋1⦌) e))
    (hf₂ : ∀ e, WX₂.marked e → WY₂.marked (f.app (op ⦋1⦌) e)) (Q : SSet.QCat.{u})
    (h : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking f hf₁ Q)) :
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking f hf₂ Q) := by
  subst hX; subst hY; exact h

private lemma isBicategoricalEquivalence_of_opQCatMap_drfe {X Y : SSet.QCat.{u}} {f : X ⟶ Y}
    (hOp : IsBicategoricalEquivalence (opQCatMap f)) : IsBicategoricalEquivalence f := by
  have hOpOp : IsBicategoricalEquivalence (opQCatMap (opQCatMap f)) :=
    isBicategoricalEquivalence_opQCatMap hOp
  let eX : opQCat (opQCat X) ≅ X :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.hom.app X.obj)
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.inv.app X.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (SSet.opFunctorCompOpFunctorIso.app X.obj).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (SSet.opFunctorCompOpFunctorIso.app X.obj).inv_hom_id }
  let eY : opQCat (opQCat Y) ≅ Y :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.hom.app Y.obj)
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.inv.app Y.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (SSet.opFunctorCompOpFunctorIso.app Y.obj).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (SSet.opFunctorCompOpFunctorIso.app Y.obj).inv_hom_id }
  have hf : f = eX.inv ≫ opQCatMap (opQCatMap f) ≫ eY.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change f.hom = SSet.opFunctorCompOpFunctorIso.inv.app X.obj ≫
      SSet.opFunctor.map (SSet.opFunctor.map f.hom) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app Y.obj
    have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality f.hom
    have h1 := congrArg (SSet.opFunctorCompOpFunctorIso.inv.app X.obj ≫ ·) hnat
    simpa [Category.assoc] using h1.symm
  rw [hf]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_strictIso eX.symm)
    (IsBicategoricalEquivalence.comp hOpOp (isBicategoricalEquivalence_of_strictIso eY))

/-! ## Section 1: General `allEdges`-Localization Composition & Cancellation -/

section AllEdgesComposition

/-- Every left anodyne extension `j : X ⟶ Y` is an `IsWLocalizationEquivalence` for `allEdges`. -/
theorem allEdges_isWLocalizationEquivalence_of_leftAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : leftAnodyneExtensions j) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) j (fun _ _ ↦ trivial) := by
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have hEq :
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Y)
        j (fun _ _ ↦ trivial) Q =
      (ObjectProperty.homMk (allEdgesRelativePrecomp j Q.obj) :
        relativeInternalHomQCat (allEdges Y) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y)) ⟶
          relativeInternalHomQCat (allEdges X) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges X))) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
    exact (relativeInternalHomPrecompOfMarking_comp_ι j (fun _ _ ↦ trivial) Q).trans
      (allEdgesRelativePrecomp_comp_ι j Q.obj).symm
  rw [hEq]
  exact allEdges_precomp_isBicategoricalEquivalence_of_leftAnodyne j hj Q

/-- Helper: `opFunctor` sends `allEdges X` to `opEdgeMarking (allEdges X)` (both mark all edges). -/
private lemma allEdges_op_eq (X : SSet.{u}) :
    opEdgeMarking (allEdges X) = allEdges (SSet.opFunctor.{u}.obj X) := by
  exact edgeMarking_ext (fun _ ↦ by simp [opEdgeMarking, allEdges])

/-- Every right anodyne extension `j : X ⟶ Y` is an `IsWLocalizationEquivalence` for `allEdges`. -/
theorem allEdges_isWLocalizationEquivalence_of_rightAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : UnderSliceBasepointAnodyne.rightAnodyneExtensions j) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) j (fun _ _ ↦ trivial) := by
  have hj_op : leftAnodyneExtensions (SSet.opFunctor.{u}.map j) :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op j).1 hj
  have hOp : IsWLocalizationEquivalence (allEdges (SSet.opFunctor.{u}.obj X))
      (allEdges (SSet.opFunctor.{u}.obj Y)) (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) :=
    allEdges_isWLocalizationEquivalence_of_leftAnodyne (SSet.opFunctor.{u}.map j) hj_op
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have hQop : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (SSet.opFunctor.{u}.obj X))
        (WY := allEdges (SSet.opFunctor.{u}.obj Y))
        (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (opQCat Q)) := hOp (opQCat Q)
  let eX := relativeInternalHomOpIso (allEdges X) Q.obj
  let eY := relativeInternalHomOpIso (allEdges Y) Q.obj
  have hQop' : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := opEdgeMarking (allEdges X))
        (WY := opEdgeMarking (allEdges Y))
        (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (opQCat Q)) := by
    exact isBicategoricalEquivalence_relativePrecomp_of_marking_eq
      (allEdges_op_eq X).symm (allEdges_op_eq Y).symm
      (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (opQCat Q) hQop
  have hNat :
      opQCatMap (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges X) (WY := allEdges Y) j (fun _ _ ↦ trivial) Q) ≫
        (ObjectProperty.homMk eX.hom :
          opQCat (relativeInternalHomQCat (allEdges X) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory (allEdges X))) ⟶
            relativeInternalHomQCat (opEdgeMarking (allEdges X)) (opQCat Q).obj
              (relativeInternalHom_quasicategory_of_quasicategory _)) =
      (ObjectProperty.homMk eY.hom :
        opQCat (relativeInternalHomQCat (allEdges Y) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y))) ⟶
          relativeInternalHomQCat (opEdgeMarking (allEdges Y)) (opQCat Q).obj
            (relativeInternalHom_quasicategory_of_quasicategory _)) ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := opEdgeMarking (allEdges X))
          (WY := opEdgeMarking (allEdges Y))
          (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (opQCat Q) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (opEdgeMarking (allEdges X)) (opQCat Q).obj).ι).1
    change SSet.opFunctor.{u}.map
        (relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Y)
          j (fun _ _ ↦ trivial) Q) ≫
        (relativeInternalHomOpIso (allEdges X) Q.obj).hom ≫
        (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι =
      (relativeInternalHomOpIso (allEdges Y) Q.obj).hom ≫
        relativeInternalHomPrecompOfMarking
          (WX := opEdgeMarking (allEdges X)) (WY := opEdgeMarking (allEdges Y))
          (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (opQCat Q) ≫
        (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι
    rw [relativeInternalHomOpIso_hom_ι, ← Category.assoc, ← Functor.map_comp,
      relativeInternalHomPrecompOfMarking_comp_ι, Functor.map_comp, Category.assoc,
      ihomOpHom_natural_left, ← Category.assoc, ← relativeInternalHomOpIso_hom_ι,
      Category.assoc]
    congr 1
  have hOpEq : IsBicategoricalEquivalence
      (opQCatMap (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges X) (WY := allEdges Y) j (fun _ _ ↦ trivial) Q)) := by
    let eXQ : opQCat (relativeInternalHomQCat (allEdges X) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges X))) ≅
        relativeInternalHomQCat (opEdgeMarking (allEdges X)) (opQCat Q).obj
          (relativeInternalHom_quasicategory_of_quasicategory _) :=
      { hom := ObjectProperty.homMk eX.hom
        inv := ObjectProperty.homMk eX.inv
        hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eX.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eX.inv_hom_id }
    let eYQ : opQCat (relativeInternalHomQCat (allEdges Y) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y))) ≅
        relativeInternalHomQCat (opEdgeMarking (allEdges Y)) (opQCat Q).obj
          (relativeInternalHom_quasicategory_of_quasicategory _) :=
      { hom := ObjectProperty.homMk eY.hom
        inv := ObjectProperty.homMk eY.inv
        hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eY.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eY.inv_hom_id }
    have hFactor : opQCatMap (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges X) (WY := allEdges Y) j (fun _ _ ↦ trivial) Q) =
        eYQ.hom ≫
          relativeInternalHomPrecompQCatOfMarking
            (WX := opEdgeMarking (allEdges X))
            (WY := opEdgeMarking (allEdges Y))
            (SSet.opFunctor.{u}.map j) (fun _ _ ↦ trivial) (opQCat Q) ≫
          eXQ.inv := by
      have h1 := congrArg (· ≫ eXQ.inv) hNat
      change (opQCatMap _ ≫ eXQ.hom) ≫ eXQ.inv = (eYQ.hom ≫ _) ≫ eXQ.inv at h1
      rw [Category.assoc, eXQ.hom_inv_id, Category.comp_id, Category.assoc] at h1
      exact h1
    rw [hFactor]
    exact IsBicategoricalEquivalence.comp
      (isBicategoricalEquivalence_of_strictIso eYQ)
      (IsBicategoricalEquivalence.comp hQop' (isBicategoricalEquivalence_of_strictIso eXQ.symm))
  exact isBicategoricalEquivalence_of_opQCatMap_drfe hOpEq

/-- Precomposing an `allEdges`-localization `g : Y ⟶ Z` with an `allEdges`-`IsWLocalizationEquivalence`
`f : X ⟶ Y` yields an `allEdges`-localization `f ≫ g : X ⟶ Z`. -/
theorem allEdges_localization_of_comp_isWLocalizationEquivalence
    {X Y Z : SSet.QCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsWLocalizationEquivalence (allEdges X.obj) (allEdges Y.obj) f.hom (fun _ _ ↦ trivial))
    (hg : MappingQuasicategoryLocalizationProperty (allEdgesMarking Y.obj) g) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking X.obj) (f ≫ g) := by
  rw [allEdgesMarking_eq_allEdges] at hg ⊢
  have hInv : InvertsMarkedEdges (allEdges X.obj) (f ≫ g).hom := fun e _ ↦
    edgeIsEquivalence_of_edge_eq_drfe ((SSet.Edge.mk' e).map (f ≫ g).hom)
      ((SSet.Edge.mk' (f.hom.app (op ⦋1⦌) e)).map g.hom) rfl
      (hg.inverts (f.hom.app (op ⦋1⦌) e) trivial)
  refine ⟨hInv, fun Q ↦ ?_⟩
  obtain ⟨hData⟩ := hg.universal Q
  have hDataEq : hData.comparison =
      internalHomPrecompToRelative (allEdges Y.obj) g.hom Q.obj hg.inverts := by
    apply (cancel_mono (relativeInternalHom (allEdges Y.obj) Q.obj).ι).1
    exact hData.comparison_comp_inclusion.trans
      (internalHomPrecompToRelative_comp_inclusion (allEdges Y.obj) g.hom Q.obj hg.inverts).symm
  have hgEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative (allEdges Y.obj) g.hom Q.obj hg.inverts) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges Y.obj) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y.obj))) :=
    hDataEq ▸ hData.isEquivalence
  have hfEq := hf Q
  have hComp :
      (ObjectProperty.homMk (internalHomPrecompToRelative (allEdges X.obj) (f ≫ g).hom Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges X.obj) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges X.obj))) =
      (ObjectProperty.homMk (internalHomPrecompToRelative (allEdges Y.obj) g.hom Q.obj hg.inverts) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges Y.obj) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y.obj))) ≫
        relativeInternalHomPrecompQCatOfMarking (WX := allEdges X.obj) (WY := allEdges Y.obj)
          f.hom (fun _ _ ↦ trivial) Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges X.obj) Q.obj).ι).1
    change internalHomPrecompToRelative (allEdges X.obj) (f ≫ g).hom Q.obj hInv ≫
        (relativeInternalHom (allEdges X.obj) Q.obj).ι =
      internalHomPrecompToRelative (allEdges Y.obj) g.hom Q.obj hg.inverts ≫
        relativeInternalHomPrecompOfMarking (WX := allEdges X.obj) (WY := allEdges Y.obj)
          f.hom (fun _ _ ↦ trivial) Q ≫
        (relativeInternalHom (allEdges X.obj) Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, internalHomPrecompToRelative_comp_inclusion, internalHomPrecomp_comp]
    rfl
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional (allEdges X.obj) (f ≫ g) Q hInv
    (hComp ▸ IsBicategoricalEquivalence.comp hgEq hfEq)⟩

/-- Postcomposing an `allEdges`-localization `f : X ⟶ K` with a bicategorical equivalence
`e : K ⟶ B` into a Kan complex / all-edges-equivalence quasicategory `B` yields an
`allEdges`-localization `f ≫ e : X ⟶ B`. -/
theorem allEdges_localization_of_comp_bicategoricalEquivalence
    {X K B : SSet.QCat.{u}} (f : X ⟶ K) (e : K ⟶ B)
    (hf : MappingQuasicategoryLocalizationProperty (allEdgesMarking X.obj) f)
    (he : IsBicategoricalEquivalence e)
    (_hB : ∀ u : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' u)) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking X.obj) (f ≫ e) :=
  mappingLocalization_comp_of_isBicategoricalEquivalence (allEdgesMarking X.obj) f e hf he

/-- Three-factor composition: if `f = i ≫ j ≫ r` where `i` and `j` are `allEdges`-`IsWLocalizationEquivalence`s
and `r` is an `allEdges`-localization, then `f` is an `allEdges`-localization. -/
theorem allEdges_localization_of_three_factor
    {X Y Z K : SSet.QCat.{u}} (f : X ⟶ K)
    (i : X ⟶ Y) (j : Y ⟶ Z) (r : Z ⟶ K) (hfac : i ≫ j ≫ r = f)
    (hi : IsWLocalizationEquivalence (allEdges X.obj) (allEdges Y.obj) i.hom (fun _ _ ↦ trivial))
    (hj : IsWLocalizationEquivalence (allEdges Y.obj) (allEdges Z.obj) j.hom (fun _ _ ↦ trivial))
    (hr : MappingQuasicategoryLocalizationProperty (allEdgesMarking Z.obj) r) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking X.obj) f := by
  rw [← hfac]
  exact allEdges_localization_of_comp_isWLocalizationEquivalence i (j ≫ r) hi
    (allEdges_localization_of_comp_isWLocalizationEquivalence j r hj hr)

end AllEdgesComposition

/-! ## Section 2: Unconditional Over-Slice & Under-Slice Retraction Groupoidification -/

section OverAndUnderSliceRetraction

/-- Canonical product isomorphism `X.op ⊗ Y.op ≅ (X ⊗ Y).op` in `SSet`. -/
def opTensorIso (X Y : SSet.{u}) :
    SSet.opFunctor.{u}.obj X ⊗ SSet.opFunctor.{u}.obj Y ≅
      SSet.opFunctor.{u}.obj (X ⊗ Y) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.1, p.2)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.1, p.2)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Explicit simplicial contraction `Δ[1] ⊗ overSliceObj A b ⟶ overSliceObj A b` from `id` (at `0`)
to `overSliceBasepointHom A b` (at `1`), obtained by dualizing `edgeSourceFiberContraction`. -/
noncomputable def overSliceContraction (A : SSet.{u}) (b : A _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ overSliceObj A b ⟶ overSliceObj A b :=
  (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
    (opTensorIso (Δ[1] : SSet.{u})
      (edgeSourceFiber (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm b))).hom ≫
    SSet.opFunctor.{u}.map
      (edgeSourceFiberContraction (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm b))

/-- At `0` (`stdSimplex1Vertex0`), `overSliceContraction A b` is `𝟙 (overSliceObj A b)`. -/
lemma overSliceContraction_zero (A : SSet.{u}) (b : A _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) ≫
      overSliceContraction A b = 𝟙 (overSliceObj A b) := by
  let Aop := SSet.opFunctor.{u}.obj A
  let bop := SSet.opObjEquiv.symm b
  let F := edgeSourceFiber Aop bop
  have hLift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) ≫
        (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
        (opTensorIso (Δ[1] : SSet.{u}) F).hom =
      SSet.opFunctor.{u}.map
        (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 F)) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    refine Prod.ext ?_ rfl
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl
  calc CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) ≫
        overSliceContraction A b
      = (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) ≫
          (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
          (opTensorIso (Δ[1] : SSet.{u}) F).hom) ≫
          SSet.opFunctor.{u}.map (edgeSourceFiberContraction Aop bop) := by
        simp only [overSliceContraction, Aop, bop, F, Category.assoc]
    _ = SSet.opFunctor.{u}.map
          (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 F) ≫
            edgeSourceFiberContraction Aop bop) := by
        rw [hLift, ← Functor.map_comp]
    _ = SSet.opFunctor.{u}.map (𝟙 F) := by
        rw [edgeSourceFiberContraction_one Aop bop]
    _ = 𝟙 (overSliceObj A b) := SSet.opFunctor.{u}.map_id F

/-- At `1` (`stdSimplex1Vertex1`), `overSliceContraction A b` factors through `overSliceBasepointHom A b`. -/
lemma overSliceContraction_one (A : SSet.{u}) (b : A _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) ≫
      overSliceContraction A b =
    toDeltaZero (overSliceObj A b) ≫ overSliceBasepointHom A b := by
  let Aop := SSet.opFunctor.{u}.obj A
  let bop := SSet.opObjEquiv.symm b
  let F := edgeSourceFiber Aop bop
  have hLift :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) ≫
        (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
        (opTensorIso (Δ[1] : SSet.{u}) F).hom =
      SSet.opFunctor.{u}.map
        (CartesianMonoidalCategory.lift (toDeltaZero F) (𝟙 F) ≫
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ F)) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    refine Prod.ext ?_ rfl
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl
  calc CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) ≫
        overSliceContraction A b
      = (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) ≫
          (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
          (opTensorIso (Δ[1] : SSet.{u}) F).hom) ≫
          SSet.opFunctor.{u}.map (edgeSourceFiberContraction Aop bop) := by
        simp only [overSliceContraction, Aop, bop, F, Category.assoc]
    _ = SSet.opFunctor.{u}.map
          (CartesianMonoidalCategory.lift (toDeltaZero F) (𝟙 F) ≫
            (SSet.stdSimplex.δ (1 : Fin 2) ▷ F) ≫ edgeSourceFiberContraction Aop bop) := by
        rw [hLift, ← Functor.map_comp, Category.assoc]
    _ = SSet.opFunctor.{u}.map
          (CartesianMonoidalCategory.lift (toDeltaZero F) (𝟙 F) ≫
            toDeltaZero ((Δ[0] : SSet.{u}) ⊗ F) ≫ edgeSourceFiberBasepointHom Aop bop) := by
        rw [edgeSourceFiberContraction_zero Aop bop]
        have hconst : SSet.const (edgeSourceFiberBasepoint Aop bop) =
            toDeltaZero ((Δ[0] : SSet.{u}) ⊗ F) ≫ edgeSourceFiberBasepointHom Aop bop := by
          simpa only [edgeSourceFiberBasepointHom, Equiv.apply_symm_apply] using
            const_yonedaEquiv_eq_toDeltaZero_comp
              (X := (Δ[0] : SSet.{u}) ⊗ F) (edgeSourceFiberBasepointHom Aop bop)
        rw [hconst]
    _ = SSet.opFunctor.{u}.map (toDeltaZero F ≫ edgeSourceFiberBasepointHom Aop bop) := by
        congr 1
    _ = SSet.opFunctor.{u}.map (toDeltaZero F) ≫
          SSet.opFunctor.{u}.map (edgeSourceFiberBasepointHom Aop bop) := by
        rw [Functor.map_comp]
    _ = toDeltaZero (overSliceObj A b) ≫ overSliceBasepointHom A b := by
        dsimp only [overSliceBasepointHom]
        rw [← Category.assoc]
        congr 1

/-- Along `Δ[1] ⊗ {id_b}`, `overSliceContraction A b` is constant at `overSliceBasepointHom A b`. -/
lemma overSliceContraction_basepoint (A : SSet.{u}) (b : A _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ◁ overSliceBasepointHom A b) ≫ overSliceContraction A b =
      toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫ overSliceBasepointHom A b := by
  let Aop := SSet.opFunctor.{u}.obj A
  let bop := SSet.opObjEquiv.symm b
  let F := edgeSourceFiber Aop bop
  have hStep :
      ((Δ[1] : SSet.{u}) ◁ overSliceBasepointHom A b) ≫
        (stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
        (opTensorIso (Δ[1] : SSet.{u}) F).hom =
      (stdSimplex1OpIso.{u}.hom ▷ (Δ[0] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}).op ◁ deltaZeroOpIso.{u}.hom) ≫
        (opTensorIso (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
        SSet.opFunctor.{u}.map ((Δ[1] : SSet.{u}) ◁ edgeSourceFiberBasepointHom Aop bop) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, z⟩
    rfl
  calc ((Δ[1] : SSet.{u}) ◁ overSliceBasepointHom A b) ≫ overSliceContraction A b
      = ((Δ[1] : SSet.{u}) ◁ overSliceBasepointHom A b) ≫
          ((stdSimplex1OpIso.{u}.hom ▷ overSliceObj A b) ≫
            (opTensorIso (Δ[1] : SSet.{u}) F).hom) ≫
          SSet.opFunctor.{u}.map (edgeSourceFiberContraction Aop bop) := by
        simp only [overSliceContraction, Aop, bop, F, Category.assoc]
    _ = (stdSimplex1OpIso.{u}.hom ▷ (Δ[0] : SSet.{u})) ≫
          ((Δ[1] : SSet.{u}).op ◁ deltaZeroOpIso.{u}.hom) ≫
          (opTensorIso (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.{u}.map
            (((Δ[1] : SSet.{u}) ◁ edgeSourceFiberBasepointHom Aop bop) ≫
              edgeSourceFiberContraction Aop bop) := by
        rw [← Category.assoc _ _ (SSet.opFunctor.{u}.map _), hStep]
        simp only [Category.assoc, ← Functor.map_comp]
    _ = (stdSimplex1OpIso.{u}.hom ▷ (Δ[0] : SSet.{u})) ≫
          ((Δ[1] : SSet.{u}).op ◁ deltaZeroOpIso.{u}.hom) ≫
          (opTensorIso (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫
          SSet.opFunctor.{u}.map (toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))) ≫
          SSet.opFunctor.{u}.map (edgeSourceFiberBasepointHom Aop bop) := by
        rw [edgeSourceFiberContraction_basepoint Aop bop, Functor.map_comp]
    _ = toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫ overSliceBasepointHom A b := by
        dsimp only [overSliceBasepointHom]
        simp only [← Category.assoc]
        congr 1

/-- Helper: `edgeSourceFiberBasepointHom A b ≫ edgeSourceFiberTarget A b = endpointVertex A b`. -/
lemma edgeSourceFiberBasepointHom_comp_target (A : SSet.{u}) (b : A _⦋0⦌) :
    edgeSourceFiberBasepointHom A b ≫ edgeSourceFiberTarget A b = endpointVertex A b := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, endpointVertex, SSet.yonedaEquiv_const]
  rw [edgeSourceFiberBasepointHom, Equiv.apply_symm_apply]
  change ((edgeSourceFiberToHom A b ≫ internalHomEdgeEval₁ A).app (op ⦋0⦌))
    ((pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const b)) _).app (op ⦋0⦌)
      (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = b
  rw [← types_comp_apply, ← NatTrans.comp_app, ← Category.assoc]
  have hLift : pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const b))
      (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) ≫
      edgeSourceFiberToHom A b = MonoidalClosed.curry (SSet.const b) :=
    pullback.lift_snd _ _ _
  rw [hLift]
  exact SSet.yonedaEquiv_const b

/-- Helper: `overSliceBasepointHom A b ≫ overSliceEdgeSourceProjection A b = endpointVertex A b`. -/
lemma overSliceBasepointHom_comp_proj (A : SSet.{u}) (b : A _⦋0⦌) :
    overSliceBasepointHom A b ≫ overSliceEdgeSourceProjection A b = endpointVertex A b := by
  dsimp only [overSliceBasepointHom, overSliceEdgeSourceProjection]
  rw [Category.assoc, ← Category.assoc (SSet.opFunctor.{u}.map _), ← Functor.map_comp,
    edgeSourceFiberBasepointHom_comp_target]
  apply SSet.yonedaEquiv.injective
  rfl

/-- Helper: the canonical inclusion `F_b ⟶ P_b` induced by `overSliceBasepointHom A b` is mono. -/
private lemma overSliceFiberIncl_mono {A E : SSet.{u}} (p : E ⟶ A) (b : A _⦋0⦌) :
    Mono (pullback.lift
      (pullback.fst (endpointVertex A b) p ≫ overSliceBasepointHom A b)
      (pullback.snd (endpointVertex A b) p)
      (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]) :
        pullback (endpointVertex A b) p ⟶ pullback (overSliceEdgeSourceProjection A b) p) := by
  have hM : Mono (overSliceBasepointHom A b) := mono_of_dom_deltaZero _
  constructor
  intro Z f g hfg
  apply pullback.hom_ext
  · have h1 := congrArg (· ≫ pullback.fst (overSliceEdgeSourceProjection A b) p) hfg
    simp only [Category.assoc, pullback.lift_fst] at h1
    exact (cancel_mono (overSliceBasepointHom A b)).1 (by simpa [Category.assoc] using h1)
  · have h2 := congrArg (· ≫ pullback.snd (overSliceEdgeSourceProjection A b) p) hfg
    simpa only [Category.assoc, pullback.lift_snd] using h2

/-- Helper: the canonical inclusion `F_b ⟶ P_b` induced by `edgeSourceFiberBasepointHom A b` is mono. -/
private lemma underSliceFiberIncl_mono {A E : SSet.{u}} (p : E ⟶ A) (b : A _⦋0⦌) :
    Mono (pullback.lift
      (pullback.fst (endpointVertex A b) p ≫ edgeSourceFiberBasepointHom A b)
      (pullback.snd (endpointVertex A b) p)
      (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]) :
        pullback (endpointVertex A b) p ⟶ pullback (edgeSourceFiberTarget A b) p) := by
  have hM : Mono (edgeSourceFiberBasepointHom A b) := mono_of_dom_deltaZero _
  constructor
  intro Z f g hfg
  apply pullback.hom_ext
  · have h1 := congrArg (· ≫ pullback.fst (edgeSourceFiberTarget A b) p) hfg
    simp only [Category.assoc, pullback.lift_fst] at h1
    exact (cancel_mono (edgeSourceFiberBasepointHom A b)).1 (by simpa [Category.assoc] using h1)
  · have h2 := congrArg (· ≫ pullback.snd (edgeSourceFiberTarget A b) p) hfg
    simpa only [Category.assoc, pullback.lift_snd] using h2

/-- **Unconditional Over-Slice Retraction for Any `LeftFibration`**:
for any `LeftFibration p : E ⟶ A` and vertex `b : A _⦋0⦌`, lifting `overSliceContraction A b`
along the left-anodyne pushout-product `(δ 1 : Δ[0] ⟶ Δ[1]) □ ι_b` yields a strict retraction
`r : pullback (overSliceEdgeSourceProjection A b) p ⟶ pullback (endpointVertex A b) p`
with a directed homotopy `H : Δ[1] ⊗ P_b ⟶ P_b` from `𝟙 P_b` (at `0`) to `r ≫ ι_b` (at `1`). -/
theorem leftFibration_overSlicePullback_retraction
    {A E : SSet.{u}} (p : E ⟶ A) [LeftFibration p] (b : A _⦋0⦌) :
    let Fb := pullback (endpointVertex A b) p
    let Pb := pullback (overSliceEdgeSourceProjection A b) p
    let ιb : Fb ⟶ Pb :=
      pullback.lift
        (pullback.fst (endpointVertex A b) p ≫ overSliceBasepointHom A b)
        (pullback.snd (endpointVertex A b) p)
        (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition])
    ∃ (r : Pb ⟶ Fb) (H : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ Pb),
      ιb ≫ r = 𝟙 Fb ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫ H = 𝟙 Pb ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫ H = r ≫ ιb := by
  intro Fb Pb ιb
  have : Mono ιb := overSliceFiberIncl_mono p b
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ιb
  have hsq : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq deltaOne_mem_leftAnodyneExtensions
  have : HasLiftingProperty sq.ι p := leftAnodyneExtensions_hasLiftingProperty hsq
  let topMap : sq.pt ⟶ E :=
    sq.isPushout.desc
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb ≫ pullback.snd (endpointVertex A b) p)
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
        pullback.snd (overSliceEdgeSourceProjection A b) p)
      (by
        change ((SSet.stdSimplex.δ (1 : Fin 2) ▷ Fb) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb) ≫
            pullback.snd (endpointVertex A b) p =
          (((Δ[0] : SSet.{u}) ◁ ιb) ≫ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb) ≫
            pullback.snd (overSliceEdgeSourceProjection A b) p
        rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc]
        congr 1
        exact (pullback.lift_snd _ _ _).symm)
  let botMap : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ A :=
    ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) ≫
      overSliceContraction A b ≫ overSliceEdgeSourceProjection A b
  have hsqComm : CommSq topMap sq.ι p botMap := ⟨by
    apply sq.isPushout.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, sq.inl_ι_assoc]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb ≫
          pullback.snd (endpointVertex A b) p ≫ p =
        ((Δ[1] : SSet.{u}) ◁ ιb) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) ≫
          overSliceContraction A b ≫ overSliceEdgeSourceProjection A b
      rw [← pullback.condition, ← Category.assoc ((Δ[1] : SSet.{u}) ◁ ιb),
        ← MonoidalCategory.whiskerLeft_comp, pullback.lift_fst,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← Category.assoc _ (overSliceContraction A b),
        overSliceContraction_basepoint A b, Category.assoc, overSliceBasepointHom_comp_proj]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    · rw [← Category.assoc, sq.isPushout.inr_desc, sq.inr_ι_assoc]
      change CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
          pullback.snd (overSliceEdgeSourceProjection A b) p ≫ p =
        (SSet.stdSimplex.δ (1 : Fin 2) ▷ Pb) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) ≫
          overSliceContraction A b ≫ overSliceEdgeSourceProjection A b
      rw [← pullback.condition]
      have hNat :
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) =
          CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
            pullback.fst (overSliceEdgeSourceProjection A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 0
          rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv t).toOrderHom i)]; rfl
        · simp
      rw [← Category.assoc (SSet.stdSimplex.δ (1 : Fin 2) ▷ Pb), hNat, Category.assoc, Category.assoc,
        ← Category.assoc (CartesianMonoidalCategory.lift _ _), overSliceContraction_zero A b,
        Category.id_comp]⟩
  let HE : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ E := hsqComm.lift
  have hHE_left : sq.ι ≫ HE = topMap := hsqComm.fac_left
  have hHE_right : HE ≫ p = botMap := hsqComm.fac_right
  let H : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ Pb :=
    pullback.lift
      (((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) ≫
        overSliceContraction A b)
      HE
      (by rw [hHE_right]; simp [botMap, Category.assoc])
  let lift1 : Pb ⟶ (Δ[1] : SSet.{u}) ⊗ Pb :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb)
  let r : Pb ⟶ Fb :=
    pullback.lift
      (toDeltaZero Pb)
      (lift1 ≫ HE)
      (by
        rw [Category.assoc, hHE_right]
        dsimp only [botMap, lift1]
        have h1 :
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫
              ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) =
            pullback.fst (overSliceEdgeSourceProjection A b) p ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc _ (overSliceContraction A b),
          overSliceContraction_one A b, Category.assoc, overSliceBasepointHom_comp_proj,
          ← Category.assoc]
        exact congrArg (· ≫ endpointVertex A b) ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm))
  refine ⟨r, H, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    · simp only [r, Category.assoc, pullback.lift_snd, Category.id_comp]
      have hComm : ιb ≫ lift1 =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Fb) ≫
            sq.inl ≫ sq.ι := by
        rw [sq.inl_ι]
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp [lift1]
      rw [← Category.assoc, hComm, Category.assoc, Category.assoc, hHE_left]
      dsimp only [topMap]
      rw [sq.isPushout.inl_desc, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
  · apply pullback.hom_ext
    · simp only [H, Category.assoc, pullback.lift_fst, Category.id_comp]
      have h0 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) =
          pullback.fst (overSliceEdgeSourceProjection A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (overSliceObj A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp
      rw [← Category.assoc, h0, Category.assoc, overSliceContraction_zero A b, Category.comp_id]
    · simp only [H, Category.assoc, pullback.lift_snd, Category.id_comp]
      have h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) =
          CartesianMonoidalCategory.lift (toDeltaZero Pb) (𝟙 Pb) ≫ sq.inr ≫ sq.ι := by
        rw [sq.inr_ι]
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
        · simp
      rw [h0, Category.assoc, Category.assoc, hHE_left]
      dsimp only [topMap]
      rw [sq.isPushout.inr_desc, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
  · apply pullback.hom_ext
    · simp only [H, r, ιb, Category.assoc, pullback.lift_fst]
      have h1 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p) =
          pullback.fst (overSliceEdgeSourceProjection A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp
      rw [← Category.assoc]
      calc (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫
              ((Δ[1] : SSet.{u}) ◁ pullback.fst (overSliceEdgeSourceProjection A b) p)) ≫
              overSliceContraction A b
          = (pullback.fst (overSliceEdgeSourceProjection A b) p ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (overSliceObj A b))) ≫
              overSliceContraction A b := congrArg (· ≫ overSliceContraction A b) h1
        _ = pullback.fst (overSliceEdgeSourceProjection A b) p ≫
              toDeltaZero (overSliceObj A b) ≫ overSliceBasepointHom A b := by
            rw [Category.assoc, overSliceContraction_one A b]
        _ = toDeltaZero Pb ≫ overSliceBasepointHom A b := by
            rw [← Category.assoc]
            exact congrArg (· ≫ overSliceBasepointHom A b)
              ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        _ = pullback.lift (toDeltaZero Pb) (lift1 ≫ HE) _ ≫
              pullback.fst (endpointVertex A b) p ≫ overSliceBasepointHom A b := by
            rw [← Category.assoc, pullback.lift_fst]
    · simp only [H, r, ιb, Category.assoc, pullback.lift_snd, lift1]

/-- **Unconditional Over-Slice Retraction Groupoidification for Any `LeftFibration`**:
for any `LeftFibration p : E ⟶ A.obj` over a quasicategory `A` and vertex `b : A.obj _⦋0⦌`,
there exists a strict retraction `r : pullback (overSliceEdgeSourceProjection A.obj b) p ⟶ pullback (endpointVertex A.obj b) p`
satisfying `ιb ≫ r = 𝟙 Fb` AND `MappingQuasicategoryLocalizationProperty (allEdgesMarking _) r`. -/
theorem leftFibration_overSlicePullback_retraction_allEdges_localization
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [LeftFibration p] (b : A.obj _⦋0⦌) :
    have : SSet.Quasicategory A.obj := A.property
    have : LeftFibration (pullback.fst (endpointVertex A.obj b) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p)
    have : LeftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback (overSliceEdgeSourceProjection A.obj b) p)
    have : RightFibration (overSliceEdgeSourceProjection A.obj b) :=
      rightFibration_overSliceEdgeSourceProjection A.obj b
    have : SSet.Quasicategory (overSliceObj A.obj b) :=
      quasicategory_of_rightFibration (overSliceEdgeSourceProjection A.obj b)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p) :=
      quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p)
    have : SSet.Quasicategory (pullback (overSliceEdgeSourceProjection A.obj b) p) :=
      quasicategory_of_leftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p)
    let Fb : SSet.QCat.{u} := ⟨pullback (endpointVertex A.obj b) p, inferInstance⟩
    let Pb : SSet.QCat.{u} := ⟨pullback (overSliceEdgeSourceProjection A.obj b) p, inferInstance⟩
    let ιb : Fb ⟶ Pb :=
      ObjectProperty.homMk (pullback.lift
        (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
        (pullback.snd (endpointVertex A.obj b) p)
        (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
    ∃ (r : Pb ⟶ Fb),
      ιb ≫ r = 𝟙 Fb ∧
      MappingQuasicategoryLocalizationProperty (allEdgesMarking Pb.obj) r := by
  have : SSet.Quasicategory A.obj := A.property
  have hLF_Fb : LeftFibration (pullback.fst (endpointVertex A.obj b) p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p)
  have hLF_Pb : LeftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback (overSliceEdgeSourceProjection A.obj b) p)
  have : RightFibration (overSliceEdgeSourceProjection A.obj b) :=
    rightFibration_overSliceEdgeSourceProjection A.obj b
  have : SSet.Quasicategory (overSliceObj A.obj b) :=
    quasicategory_of_rightFibration (overSliceEdgeSourceProjection A.obj b)
  let Fb : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p,
      quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p)⟩
  let Pb : SSet.QCat.{u} :=
    ⟨pullback (overSliceEdgeSourceProjection A.obj b) p,
      quasicategory_of_leftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p)⟩
  let ιb : Fb ⟶ Pb :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p)
      (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
  obtain ⟨rHom, H, hιr, hH0, hH1⟩ := leftFibration_overSlicePullback_retraction p b
  let r : Pb ⟶ Fb := ObjectProperty.homMk rHom
  refine ⟨r, ObjectProperty.hom_ext SSet.Quasicategory hιr, ?_⟩
  refine allEdges_localization_of_directed_homotopy_retract r ?_ ιb
    (ObjectProperty.hom_ext SSet.Quasicategory hιr) (Or.inl ⟨H, hH0, hH1⟩)
  intro e
  exact LeftFibration.edgeIsEquivalence_of_map (pullback.fst (endpointVertex A.obj b) p)
    (SSet.Edge.mk' e)
    (edgeIsEquivalence_of_edge_eq_drfe _
      (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _)
      (edgeIsEquivalence_id _))

/-- Helper: `δ 0 : Δ[0] ⟶ Δ[1]` is right anodyne, and its pushout-product with any monomorphism
`i : A ⟶ B` is right anodyne. -/
private lemma rightAnodyneExtensions_deltaZero_pushoutObjObj
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) i
    UnderSliceBasepointAnodyne.rightAnodyneExtensions sq.ι := by
  intro sq
  have hδHom : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      stdSimplex1OpIso.{u}.hom =
      deltaZeroOpIso.{u}.hom ≫
        SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    fin_cases k; rfl
  have hδInv : SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      stdSimplex1OpIso.{u}.inv =
      deltaZeroOpIso.{u}.inv ≫ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    calc SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex1OpIso.{u}.inv
        = deltaZeroOpIso.{u}.inv ≫
            (deltaZeroOpIso.{u}.hom ≫ SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))) ≫
            stdSimplex1OpIso.{u}.inv := by
          rw [← Category.assoc (deltaZeroOpIso.{u}.inv), ← Category.assoc (deltaZeroOpIso.{u}.inv),
            deltaZeroOpIso.{u}.inv_hom_id, Category.id_comp]
      _ = deltaZeroOpIso.{u}.inv ≫
            (SSet.stdSimplex.δ (1 : Fin 2) ≫ stdSimplex1OpIso.{u}.hom) ≫
            stdSimplex1OpIso.{u}.inv := by
          rw [← hδHom]
      _ = deltaZeroOpIso.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
          rw [Category.assoc (SSet.stdSimplex.δ (1 : Fin 2)),
            stdSimplex1OpIso.{u}.hom_inv_id, Category.comp_id]
  rw [UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op]
  have hMonoOp : Mono (SSet.opFunctor.{u}.map i) := inferInstance
  let sqOp := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (SSet.opFunctor.{u}.map i)
  have hSqOp : leftAnodyneExtensions sqOp.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sqOp deltaOne_mem_leftAnodyneExtensions
  have hpoOp : IsPushout
      (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A))
      (SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i))
      (SSet.opFunctor.{u}.map sq.inl)
      (SSet.opFunctor.{u}.map sq.inr) :=
    Functor.map_isPushout SSet.opFunctor.{u} sq.isPushout
  let eDom : SSet.opFunctor.{u}.obj sq.pt ≅ sqOp.pt :=
    { hom :=
        hpoOp.desc
          ((opTensorIso (Δ[1] : SSet.{u}) A).inv ≫
            (stdSimplex1OpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫ sqOp.inl)
          ((opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
            (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B) ≫ sqOp.inr)
          (by
            have h1 : SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫
                (opTensorIso (Δ[1] : SSet.{u}) A).inv ≫
                (stdSimplex1OpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) =
              (opTensorIso (Δ[0] : SSet.{u}) A).inv ≫
                (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫
                (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) := by
              have hOpNat : SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫
                  (opTensorIso (Δ[1] : SSet.{u}) A).inv =
                (opTensorIso (Δ[0] : SSet.{u}) A).inv ≫
                  (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2)) ▷
                    SSet.opFunctor.{u}.obj A) := by
                apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
              rw [← Category.assoc, hOpNat, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
                hδInv, MonoidalCategory.comp_whiskerRight]
            have h2 : SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i) ≫
                (opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
                (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B) =
              (opTensorIso (Δ[0] : SSet.{u}) A).inv ≫
                (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫
                ((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) := by
              apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
            calc SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫
                  (opTensorIso (Δ[1] : SSet.{u}) A).inv ≫
                  (stdSimplex1OpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫ sqOp.inl
                = (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫
                    (opTensorIso (Δ[1] : SSet.{u}) A).inv ≫
                    (stdSimplex1OpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A)) ≫ sqOp.inl := by
                  simp only [Category.assoc]
              _ = (opTensorIso (Δ[0] : SSet.{u}) A).inv ≫
                    (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫
                    (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) ≫ sqOp.inl := by
                  rw [h1]; simp only [Category.assoc]
              _ = (opTensorIso (Δ[0] : SSet.{u}) A).inv ≫
                    (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj A) ≫
                    ((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) ≫ sqOp.inr := by
                  congr 2; exact sqOp.isPushout.w
              _ = (SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
                    (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B)) ≫ sqOp.inr := by
                  rw [h2]; simp only [Category.assoc]
              _ = SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
                    (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B) ≫ sqOp.inr := by
                  simp only [Category.assoc])
      inv :=
        sqOp.isPushout.desc
          ((stdSimplex1OpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
            (opTensorIso (Δ[1] : SSet.{u}) A).hom ≫ SSet.opFunctor.{u}.map sq.inl)
          ((deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj B) ≫
            (opTensorIso (Δ[0] : SSet.{u}) B).hom ≫ SSet.opFunctor.{u}.map sq.inr)
          (by
            have h1 : (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) ≫
                (stdSimplex1OpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                (opTensorIso (Δ[1] : SSet.{u}) A).hom =
              (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                (opTensorIso (Δ[0] : SSet.{u}) A).hom ≫
                SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) := by
              have hOpNat : (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2)) ▷
                    SSet.opFunctor.{u}.obj A) ≫
                  (opTensorIso (Δ[1] : SSet.{u}) A).hom =
                (opTensorIso (Δ[0] : SSet.{u}) A).hom ≫
                  SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) := by
                apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
              rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hδHom,
                MonoidalCategory.comp_whiskerRight, Category.assoc, hOpNat]
            have h2 : ((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) ≫
                (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj B) ≫
                (opTensorIso (Δ[0] : SSet.{u}) B).hom =
              (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                (opTensorIso (Δ[0] : SSet.{u}) A).hom ≫
                SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i) := by
              apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
            change (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) ≫ _ =
              ((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) ≫ _
            calc (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) ≫
                  (stdSimplex1OpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                  (opTensorIso (Δ[1] : SSet.{u}) A).hom ≫ SSet.opFunctor.{u}.map sq.inl
                = ((SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj A) ≫
                    (stdSimplex1OpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                    (opTensorIso (Δ[1] : SSet.{u}) A).hom) ≫ SSet.opFunctor.{u}.map sq.inl := by
                  simp only [Category.assoc]
              _ = (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) A).hom ≫
                    SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫
                    SSet.opFunctor.{u}.map sq.inl := by
                  rw [h1]; simp only [Category.assoc]
              _ = (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj A) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) A).hom ≫
                    SSet.opFunctor.{u}.map ((Δ[0] : SSet.{u}) ◁ i) ≫
                    SSet.opFunctor.{u}.map sq.inr := by
                  congr 2; rw [← Functor.map_comp, ← Functor.map_comp]
                  exact congrArg SSet.opFunctor.{u}.map sq.isPushout.w
              _ = (((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) ≫
                    (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj B) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) B).hom) ≫ SSet.opFunctor.{u}.map sq.inr := by
                  rw [h2]; simp only [Category.assoc]
              _ = ((Δ[0] : SSet.{u}) ◁ SSet.opFunctor.{u}.map i) ≫
                    (deltaZeroOpIso.{u}.hom ▷ SSet.opFunctor.{u}.obj B) ≫
                    (opTensorIso (Δ[0] : SSet.{u}) B).hom ≫ SSet.opFunctor.{u}.map sq.inr := by
                  simp only [Category.assoc])
      hom_inv_id := by
        apply hpoOp.hom_ext
        · simp only [Category.assoc, hpoOp.inl_desc_assoc, sqOp.isPushout.inl_desc, Category.comp_id]
          rw [← Category.assoc (stdSimplex1OpIso.{u}.inv ▷ _), ← MonoidalCategory.comp_whiskerRight,
            stdSimplex1OpIso.{u}.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
            ← Category.assoc, (opTensorIso (Δ[1] : SSet.{u}) A).inv_hom_id, Category.id_comp]
        · simp only [Category.assoc, hpoOp.inr_desc_assoc, sqOp.isPushout.inr_desc, Category.comp_id]
          rw [← Category.assoc (deltaZeroOpIso.{u}.inv ▷ _), ← MonoidalCategory.comp_whiskerRight,
            deltaZeroOpIso.{u}.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
            ← Category.assoc, (opTensorIso (Δ[0] : SSet.{u}) B).inv_hom_id, Category.id_comp]
      inv_hom_id := by
        apply sqOp.isPushout.hom_ext
        · simp only [Category.assoc, sqOp.isPushout.inl_desc_assoc, hpoOp.inl_desc, Category.comp_id]
          rw [← Category.assoc ((opTensorIso (Δ[1] : SSet.{u}) A).hom),
            (opTensorIso (Δ[1] : SSet.{u}) A).hom_inv_id, Category.id_comp,
            ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
            stdSimplex1OpIso.{u}.hom_inv_id, MonoidalCategory.id_whiskerRight]
          exact Category.id_comp _
        · simp only [Category.assoc, sqOp.isPushout.inr_desc_assoc, hpoOp.inr_desc, Category.comp_id]
          rw [← Category.assoc ((opTensorIso (Δ[0] : SSet.{u}) B).hom),
            (opTensorIso (Δ[0] : SSet.{u}) B).hom_inv_id, Category.id_comp,
            ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
            deltaZeroOpIso.{u}.hom_inv_id, MonoidalCategory.id_whiskerRight]
          exact Category.id_comp _ }
  let eCod : SSet.opFunctor.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B) ≅
      (Δ[1] : SSet.{u}) ⊗ SSet.opFunctor.{u}.obj B :=
    (opTensorIso (Δ[1] : SSet.{u}) B).symm ≪≫
      MonoidalCategory.whiskerRightIso stdSimplex1OpIso.{u}.symm (SSet.opFunctor.{u}.obj B)
  let eArr : Arrow.mk (SSet.opFunctor.{u}.map sq.ι) ≅ Arrow.mk sqOp.ι :=
    Arrow.isoMk eDom eCod (by
      apply hpoOp.hom_ext
      · dsimp only [Arrow.mk_hom, eDom, eCod]
        rw [hpoOp.inl_desc_assoc, Category.assoc, Category.assoc, sqOp.inl_ι,
          ← Category.assoc (SSet.opFunctor.{u}.map sq.inl), ← Functor.map_comp, sq.inl_ι]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
      · dsimp only [Arrow.mk_hom, eDom, eCod]
        rw [hpoOp.inr_desc_assoc, Category.assoc, Category.assoc, sqOp.inr_ι,
          ← Category.assoc (SSet.opFunctor.{u}.map sq.inr), ← Functor.map_comp, sq.inr_ι]
        change (opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
            (deltaZeroOpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B) ≫
            (SSet.stdSimplex.δ (1 : Fin 2) ▷ SSet.opFunctor.{u}.obj B) =
          SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ B) ≫
            (opTensorIso (Δ[1] : SSet.{u}) B).inv ≫
            (stdSimplex1OpIso.{u}.inv ▷ SSet.opFunctor.{u}.obj B)
        have hOpNat : SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2) ▷ B) ≫
            (opTensorIso (Δ[1] : SSet.{u}) B).inv =
          (opTensorIso (Δ[0] : SSet.{u}) B).inv ≫
            (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2)) ▷
              SSet.opFunctor.{u}.obj B) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, a⟩; rfl
        symm
        rw [← Category.assoc, hOpNat, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
          hδInv, MonoidalCategory.comp_whiskerRight, ← Category.assoc])
  exact (leftAnodyneExtensions.{u}.arrow_mk_iso_iff eArr).mpr hSqOp

/-- **Dual Unconditional Under-Slice Retraction for Any `RightFibration`**:
for any `RightFibration p : E ⟶ A` and vertex `b : A _⦋0⦌`, lifting `edgeSourceFiberContraction A b`
along the right-anodyne pushout-product `(δ 0 : Δ[0] ⟶ Δ[1]) □ ι_b` yields a strict retraction
`r : pullback (edgeSourceFiberTarget A b) p ⟶ pullback (endpointVertex A b) p`
with a directed homotopy `H : Δ[1] ⊗ P_b ⟶ P_b` from `r ≫ ι_b` (at `0`) to `𝟙 P_b` (at `1`). -/
theorem rightFibration_underSlicePullback_retraction
    {A E : SSet.{u}} (p : E ⟶ A) [RightFibration p] (b : A _⦋0⦌) :
    let Fb := pullback (endpointVertex A b) p
    let Pb := pullback (edgeSourceFiberTarget A b) p
    let ιb : Fb ⟶ Pb :=
      pullback.lift
        (pullback.fst (endpointVertex A b) p ≫ edgeSourceFiberBasepointHom A b)
        (pullback.snd (endpointVertex A b) p)
        (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition])
    ∃ (r : Pb ⟶ Fb) (H : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ Pb),
      ιb ≫ r = 𝟙 Fb ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫ H = r ≫ ιb ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫ H = 𝟙 Pb := by
  intro Fb Pb ιb
  have : Mono ιb := underSliceFiberIncl_mono p b
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ιb
  have hsq : UnderSliceBasepointAnodyne.rightAnodyneExtensions sq.ι :=
    rightAnodyneExtensions_deltaZero_pushoutObjObj ιb
  have : HasLiftingProperty sq.ι p :=
    UnderSliceBasepointAnodyne.rightAnodyneExtensions_hasLiftingProperty hsq p
  let topMap : sq.pt ⟶ E :=
    sq.isPushout.desc
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb ≫ pullback.snd (endpointVertex A b) p)
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
        pullback.snd (edgeSourceFiberTarget A b) p)
      (by
        change ((SSet.stdSimplex.δ (0 : Fin 2) ▷ Fb) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb) ≫
            pullback.snd (endpointVertex A b) p =
          (((Δ[0] : SSet.{u}) ◁ ιb) ≫ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb) ≫
            pullback.snd (edgeSourceFiberTarget A b) p
        rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc]
        congr 1
        exact (pullback.lift_snd _ _ _).symm)
  let botMap : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ A :=
    ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) ≫
      edgeSourceFiberContraction A b ≫ edgeSourceFiberTarget A b
  have hsqComm : CommSq topMap sq.ι p botMap := ⟨by
    apply sq.isPushout.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, sq.inl_ι_assoc]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) Fb ≫
          pullback.snd (endpointVertex A b) p ≫ p =
        ((Δ[1] : SSet.{u}) ◁ ιb) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) ≫
          edgeSourceFiberContraction A b ≫ edgeSourceFiberTarget A b
      rw [← pullback.condition, ← Category.assoc ((Δ[1] : SSet.{u}) ◁ ιb),
        ← MonoidalCategory.whiskerLeft_comp, pullback.lift_fst,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← Category.assoc _ (edgeSourceFiberContraction A b),
        edgeSourceFiberContraction_basepoint A b, Category.assoc,
        edgeSourceFiberBasepointHom_comp_target, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    · rw [← Category.assoc, sq.isPushout.inr_desc, sq.inr_ι_assoc]
      change CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
          pullback.snd (edgeSourceFiberTarget A b) p ≫ p =
        (SSet.stdSimplex.δ (0 : Fin 2) ▷ Pb) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) ≫
          edgeSourceFiberContraction A b ≫ edgeSourceFiberTarget A b
      rw [← pullback.condition]
      have hNat :
          (SSet.stdSimplex.δ (0 : Fin 2) ▷ Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) =
          CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Pb ≫
            pullback.fst (edgeSourceFiberTarget A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (edgeSourceFiber A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 1
          rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv t).toOrderHom i)]; rfl
        · simp
      rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2) ▷ Pb), hNat, Category.assoc, Category.assoc,
        ← Category.assoc (CartesianMonoidalCategory.lift _ _), edgeSourceFiberContraction_one A b,
        Category.id_comp]⟩
  let HE : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ E := hsqComm.lift
  have hHE_left : sq.ι ≫ HE = topMap := hsqComm.fac_left
  have hHE_right : HE ≫ p = botMap := hsqComm.fac_right
  let H : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ Pb :=
    pullback.lift
      (((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) ≫
        edgeSourceFiberContraction A b)
      HE
      (by rw [hHE_right]; simp [botMap, Category.assoc])
  let lift0 : Pb ⟶ (Δ[1] : SSet.{u}) ⊗ Pb :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb)
  have hContr0 :
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (edgeSourceFiber A b)) ≫
        edgeSourceFiberContraction A b =
      toDeltaZero (edgeSourceFiber A b) ≫ edgeSourceFiberBasepointHom A b := by
    have hLift0 :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (edgeSourceFiber A b)) =
        CartesianMonoidalCategory.lift (toDeltaZero (edgeSourceFiber A b)) (𝟙 (edgeSourceFiber A b)) ≫
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ edgeSourceFiber A b) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
      · simp
    rw [hLift0, Category.assoc, edgeSourceFiberContraction_zero A b]
    have hconst : SSet.const (edgeSourceFiberBasepoint A b) =
        toDeltaZero ((Δ[0] : SSet.{u}) ⊗ edgeSourceFiber A b) ≫ edgeSourceFiberBasepointHom A b := by
      simpa only [edgeSourceFiberBasepointHom, Equiv.apply_symm_apply] using
        const_yonedaEquiv_eq_toDeltaZero_comp
          (X := (Δ[0] : SSet.{u}) ⊗ edgeSourceFiber A b) (edgeSourceFiberBasepointHom A b)
    rw [hconst, ← Category.assoc]
    exact congrArg (· ≫ edgeSourceFiberBasepointHom A b)
      ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
  let r : Pb ⟶ Fb :=
    pullback.lift
      (toDeltaZero Pb)
      (lift0 ≫ HE)
      (by
        rw [Category.assoc, hHE_right]
        dsimp only [botMap, lift0]
        have h0 :
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫
              ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) =
            pullback.fst (edgeSourceFiberTarget A b) p ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (edgeSourceFiber A b)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, h0, Category.assoc, ← Category.assoc _ (edgeSourceFiberContraction A b),
          hContr0, Category.assoc, edgeSourceFiberBasepointHom_comp_target, ← Category.assoc]
        exact congrArg (· ≫ endpointVertex A b) ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm))
  refine ⟨r, H, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    · simp only [r, Category.assoc, pullback.lift_snd, Category.id_comp]
      have hComm : ιb ≫ lift0 =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Fb) ≫
            sq.inl ≫ sq.ι := by
        rw [sq.inl_ι]
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp [lift0]
      rw [← Category.assoc, hComm, Category.assoc, Category.assoc, hHE_left]
      dsimp only [topMap]
      rw [sq.isPushout.inl_desc, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
  · apply pullback.hom_ext
    · simp only [H, r, ιb, Category.assoc, pullback.lift_fst]
      have h0 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) =
          pullback.fst (edgeSourceFiberTarget A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (edgeSourceFiber A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp
      rw [← Category.assoc]
      calc (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫
              ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p)) ≫
              edgeSourceFiberContraction A b
          = (pullback.fst (edgeSourceFiberTarget A b) p ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (edgeSourceFiber A b))) ≫
              edgeSourceFiberContraction A b := congrArg (· ≫ edgeSourceFiberContraction A b) h0
        _ = pullback.fst (edgeSourceFiberTarget A b) p ≫
              toDeltaZero (edgeSourceFiber A b) ≫ edgeSourceFiberBasepointHom A b := by
            rw [Category.assoc, hContr0]
        _ = toDeltaZero Pb ≫ edgeSourceFiberBasepointHom A b := by
            rw [← Category.assoc]
            exact congrArg (· ≫ edgeSourceFiberBasepointHom A b)
              ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        _ = pullback.lift (toDeltaZero Pb) (lift0 ≫ HE) _ ≫
              pullback.fst (endpointVertex A b) p ≫ edgeSourceFiberBasepointHom A b := by
            rw [← Category.assoc, pullback.lift_fst]
    · simp only [H, r, ιb, Category.assoc, pullback.lift_snd, lift0]
  · apply pullback.hom_ext
    · simp only [H, Category.assoc, pullback.lift_fst, Category.id_comp]
      have h1 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst (edgeSourceFiberTarget A b) p) =
          pullback.fst (edgeSourceFiberTarget A b) p ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (edgeSourceFiber A b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp
      rw [← Category.assoc, h1, Category.assoc, edgeSourceFiberContraction_one A b, Category.comp_id]
    · simp only [H, Category.assoc, pullback.lift_snd, Category.id_comp]
      have h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) =
          CartesianMonoidalCategory.lift (toDeltaZero Pb) (𝟙 Pb) ≫ sq.inr ≫ sq.ι := by
        rw [sq.inr_ι]
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
        · simp
      rw [h1, Category.assoc, Category.assoc, hHE_left]
      dsimp only [topMap]
      rw [sq.isPushout.inr_desc, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]

/-- **Dual Unconditional Under-Slice Retraction Groupoidification for Any `RightFibration`**:
for any `RightFibration p : E ⟶ A.obj` over a quasicategory `A` and vertex `b : A.obj _⦋0⦌`,
there exists a strict retraction `r : pullback (edgeSourceFiberTarget A.obj b) p ⟶ pullback (endpointVertex A.obj b) p`
satisfying `ιb ≫ r = 𝟙 Fb` AND `MappingQuasicategoryLocalizationProperty (allEdgesMarking _) r`. -/
theorem rightFibration_underSlicePullback_retraction_allEdges_localization
    {A : SSet.QCat.{u}} {E : SSet.{u}} (p : E ⟶ A.obj) [RightFibration p] (b : A.obj _⦋0⦌) :
    have : SSet.Quasicategory A.obj := A.property
    have : RightFibration (pullback.fst (endpointVertex A.obj b) p) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p)
    have : RightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p) :=
      rightFibration_of_isPullback
        (IsPullback.of_hasPullback (edgeSourceFiberTarget A.obj b) p)
    have : SSet.Quasicategory (edgeSourceFiber A.obj b) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj b)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p) :=
      quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) p)
    have : SSet.Quasicategory (pullback (edgeSourceFiberTarget A.obj b) p) :=
      quasicategory_of_rightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p)
    let Fb : SSet.QCat.{u} := ⟨pullback (endpointVertex A.obj b) p, inferInstance⟩
    let Pb : SSet.QCat.{u} := ⟨pullback (edgeSourceFiberTarget A.obj b) p, inferInstance⟩
    let ιb : Fb ⟶ Pb :=
      ObjectProperty.homMk (pullback.lift
        (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
        (pullback.snd (endpointVertex A.obj b) p)
        (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
    ∃ (r : Pb ⟶ Fb),
      ιb ≫ r = 𝟙 Fb ∧
      MappingQuasicategoryLocalizationProperty (allEdgesMarking Pb.obj) r := by
  have : SSet.Quasicategory A.obj := A.property
  have hRF_Fb : RightFibration (pullback.fst (endpointVertex A.obj b) p) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p)
  have hRF_Pb : RightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p) :=
    rightFibration_of_isPullback
      (IsPullback.of_hasPullback (edgeSourceFiberTarget A.obj b) p)
  have : SSet.Quasicategory (edgeSourceFiber A.obj b) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj b)
  let Fb : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p,
      quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) p)⟩
  let Pb : SSet.QCat.{u} :=
    ⟨pullback (edgeSourceFiberTarget A.obj b) p,
      quasicategory_of_rightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p)⟩
  let ιb : Fb ⟶ Pb :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p)
      (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
  obtain ⟨rHom, H, hιr, hH0, hH1⟩ := rightFibration_underSlicePullback_retraction p b
  let r : Pb ⟶ Fb := ObjectProperty.homMk rHom
  refine ⟨r, ObjectProperty.hom_ext SSet.Quasicategory hιr, ?_⟩
  refine allEdges_localization_of_directed_homotopy_retract r ?_ ιb
    (ObjectProperty.hom_ext SSet.Quasicategory hιr) (Or.inr ⟨H, hH0, hH1⟩)
  intro e
  have hLF_op : LeftFibration (SSet.opFunctor.{u}.map (pullback.fst (endpointVertex A.obj b) p)) :=
    (rightFibration_iff_leftFibration_op _).mp hRF_Fb
  have : SSet.Quasicategory Fb.obj := Fb.property
  have : SSet.Quasicategory Fb.obj.op := (opQCat Fb).property
  have hEqOp : EdgeIsEquivalence (edgeOp (SSet.Edge.mk' e)) :=
    LeftFibration.edgeIsEquivalence_of_map
      (SSet.opFunctor.{u}.map (pullback.fst (endpointVertex A.obj b) p))
      (edgeOp (SSet.Edge.mk' e))
      (edgeIsEquivalence_of_edge_eq_drfe _
        (SSet.Edge.id (SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))))
        (by
          apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; exact Fin.eq_zero _)
        (edgeIsEquivalence_id _))
  have hEqOpOp : EdgeIsEquivalence
      ((edgeOp (edgeOp (SSet.Edge.mk' e))).map
        (SSet.opFunctorCompOpFunctorIso.hom.app Fb.obj)) :=
    hEqOp.op.map (SSet.opFunctorCompOpFunctorIso.hom.app Fb.obj)
  exact edgeIsEquivalence_of_edge_eq_drfe (SSet.Edge.mk' e)
    ((edgeOp (edgeOp (SSet.Edge.mk' e))).map
      (SSet.opFunctorCompOpFunctorIso.hom.app Fb.obj)) rfl hEqOpOp

/-- **Smooth Base-Change Fiber Groupoidification**:
for any isofibration `p : E ⟶ A.obj`, `LeftFibration p' : E' ⟶ A.obj`, map `j : E ⟶ E'` over `A.obj`,
and vertex `b : A.obj _⦋0⦌`, if:
1. the base-change inclusion `E_b ⟶ E ×_A A_{/b}` is an `allEdges`-`IsWLocalizationEquivalence`, and
2. the pulled-back map `E ×_A A_{/b} ⟶ E' ×_A A_{/b}` is an `allEdges`-`IsWLocalizationEquivalence`,
then the fiber map `j_b : E_b ⟶ E'_b` is an `allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem leftAnodyne_fiber_allEdges_localization_of_overSlice_smooth_and_pullback
    {A : SSet.QCat.{u}} {E E' : SSet.{u}}
    (p : E ⟶ A.obj) (hp : QCatIsofibration p)
    (p' : E' ⟶ A.obj) [LeftFibration p']
    (j : E ⟶ E') (hjp : j ≫ p' = p) (b : A.obj _⦋0⦌)
    (hSmooth :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b) p))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b) p)
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hPull :
      IsWLocalizationEquivalence
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p'))
        (pullback.lift
          (pullback.fst (overSliceEdgeSourceProjection A.obj b) p)
          (pullback.snd (overSliceEdgeSourceProjection A.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition]))
        (fun _ _ ↦ trivial)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p hp).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p)
    have : LeftFibration (pullback.fst (endpointVertex A.obj b) p') :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p')
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p') :=
      quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p')
    MappingQuasicategoryLocalizationProperty
      (allEdgesMarking (pullback (endpointVertex A.obj b) p))
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b) p)
          (pullback.snd (endpointVertex A.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p', inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : RightFibration (overSliceEdgeSourceProjection A.obj b) :=
    rightFibration_overSliceEdgeSourceProjection A.obj b
  have : SSet.Quasicategory (overSliceObj A.obj b) :=
    quasicategory_of_rightFibration (overSliceEdgeSourceProjection A.obj b)
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p hp).innerFibration
  have : SSet.InnerFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p) :=
    (qcatIsofibration_pullback_fst (overSliceEdgeSourceProjection A.obj b) p hp).innerFibration
  have : LeftFibration (pullback.fst (endpointVertex A.obj b) p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p')
  have : LeftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p') :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback (overSliceEdgeSourceProjection A.obj b) p')
  let Eb : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p,
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p)⟩
  let Eover : SSet.QCat.{u} :=
    ⟨pullback (overSliceEdgeSourceProjection A.obj b) p,
      SSet.quasicategory_of_innerFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p)⟩
  let E'b : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p',
      quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p')⟩
  let E'over : SSet.QCat.{u} :=
    ⟨pullback (overSliceEdgeSourceProjection A.obj b) p',
      quasicategory_of_leftFibration (pullback.fst (overSliceEdgeSourceProjection A.obj b) p')⟩
  let ιE : Eb ⟶ Eover :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p ≫ overSliceBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p)
      (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
  let jOver : Eover ⟶ E'over :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (overSliceEdgeSourceProjection A.obj b) p)
      (pullback.snd (overSliceEdgeSourceProjection A.obj b) p ≫ j)
      (by rw [Category.assoc, hjp, pullback.condition]))
  let jb : Eb ⟶ E'b :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p)
      (pullback.snd (endpointVertex A.obj b) p ≫ j)
      (by rw [Category.assoc, hjp, pullback.condition]))
  let ιE' : E'b ⟶ E'over :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p' ≫ overSliceBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p')
      (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
  obtain ⟨r, hιr, hrLoc⟩ :=
    leftFibration_overSlicePullback_retraction_allEdges_localization p' b
  have hSq : ιE ≫ jOver = jb ≫ ιE' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (ιE.hom ≫ jOver.hom) ≫ pullback.fst _ _ = (jb.hom ≫ ιE'.hom) ≫ pullback.fst _ _
      simp [ιE, jOver, jb, ιE']
    · change (ιE.hom ≫ jOver.hom) ≫ pullback.snd _ _ = (jb.hom ≫ ιE'.hom) ≫ pullback.snd _ _
      simp [ιE, jOver, jb, ιE']
  have hFac : ιE ≫ jOver ≫ r = jb := by
    rw [← Category.assoc, hSq, Category.assoc, hιr, Category.comp_id]
  exact allEdges_localization_of_three_factor jb ιE jOver r hFac hSmooth hPull hrLoc

/-- **Dual Proper Base-Change Fiber Groupoidification**:
for any isofibration `p : E ⟶ A.obj`, `RightFibration p' : E' ⟶ A.obj`, map `j : E ⟶ E'` over `A.obj`,
and vertex `b : A.obj _⦋0⦌`, if:
1. the base-change inclusion `E_b ⟶ E ×_A A_{b/}` is an `allEdges`-`IsWLocalizationEquivalence`, and
2. the pulled-back map `E ×_A A_{b/} ⟶ E' ×_A A_{b/}` is an `allEdges`-`IsWLocalizationEquivalence`,
then the fiber map `j_b : E_b ⟶ E'_b` is an `allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem rightAnodyne_fiber_allEdges_localization_of_underSlice_proper_and_pullback
    {A : SSet.QCat.{u}} {E E' : SSet.{u}}
    (p : E ⟶ A.obj) (hp : QCatIsofibration p)
    (p' : E' ⟶ A.obj) [RightFibration p']
    (j : E ⟶ E') (hjp : j ≫ p' = p) (b : A.obj _⦋0⦌)
    (hProper :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b) p))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b) p))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b) p)
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hPull :
      IsWLocalizationEquivalence
        (allEdges (pullback (edgeSourceFiberTarget A.obj b) p))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b) p'))
        (pullback.lift
          (pullback.fst (edgeSourceFiberTarget A.obj b) p)
          (pullback.snd (edgeSourceFiberTarget A.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition]))
        (fun _ _ ↦ trivial)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p hp).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p)
    have : RightFibration (pullback.fst (endpointVertex A.obj b) p') :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p')
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p') :=
      quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) p')
    MappingQuasicategoryLocalizationProperty
      (allEdgesMarking (pullback (endpointVertex A.obj b) p))
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b) p)
          (pullback.snd (endpointVertex A.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p', inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory (edgeSourceFiber A.obj b) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj b)
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p hp).innerFibration
  have : SSet.InnerFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p) :=
    (qcatIsofibration_pullback_fst (edgeSourceFiberTarget A.obj b) p hp).innerFibration
  have : RightFibration (pullback.fst (endpointVertex A.obj b) p') :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex A.obj b) p')
  have : RightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p') :=
    rightFibration_of_isPullback
      (IsPullback.of_hasPullback (edgeSourceFiberTarget A.obj b) p')
  let Eb : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p,
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p)⟩
  let Eunder : SSet.QCat.{u} :=
    ⟨pullback (edgeSourceFiberTarget A.obj b) p,
      SSet.quasicategory_of_innerFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p)⟩
  let E'b : SSet.QCat.{u} :=
    ⟨pullback (endpointVertex A.obj b) p',
      quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) p')⟩
  let E'under : SSet.QCat.{u} :=
    ⟨pullback (edgeSourceFiberTarget A.obj b) p',
      quasicategory_of_rightFibration (pullback.fst (edgeSourceFiberTarget A.obj b) p')⟩
  let ιE : Eb ⟶ Eunder :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p ≫ edgeSourceFiberBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p)
      (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
  let jUnder : Eunder ⟶ E'under :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (edgeSourceFiberTarget A.obj b) p)
      (pullback.snd (edgeSourceFiberTarget A.obj b) p ≫ j)
      (by rw [Category.assoc, hjp, pullback.condition]))
  let jb : Eb ⟶ E'b :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p)
      (pullback.snd (endpointVertex A.obj b) p ≫ j)
      (by rw [Category.assoc, hjp, pullback.condition]))
  let ιE' : E'b ⟶ E'under :=
    ObjectProperty.homMk (pullback.lift
      (pullback.fst (endpointVertex A.obj b) p' ≫ edgeSourceFiberBasepointHom A.obj b)
      (pullback.snd (endpointVertex A.obj b) p')
      (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
  obtain ⟨r, hιr, hrLoc⟩ :=
    rightFibration_underSlicePullback_retraction_allEdges_localization p' b
  have hSq : ιE ≫ jUnder = jb ≫ ιE' := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (ιE.hom ≫ jUnder.hom) ≫ pullback.fst _ _ = (jb.hom ≫ ιE'.hom) ≫ pullback.fst _ _
      simp [ιE, jUnder, jb, ιE']
    · change (ιE.hom ≫ jUnder.hom) ≫ pullback.snd _ _ = (jb.hom ≫ ιE'.hom) ≫ pullback.snd _ _
      simp [ιE, jUnder, jb, ιE']
  have hFac : ιE ≫ jUnder ≫ r = jb := by
    rw [← Category.assoc, hSq, Category.assoc, hιr, Category.comp_id]
  exact allEdges_localization_of_three_factor jb ιE jUnder r hFac hProper hPull hrLoc

end OverAndUnderSliceRetraction

/-! ## Section 3: General `QCat` Over-`A` / Over-`L` Roof Replacements & `hfib` Reductions -/

section GeneralRoofFibrantReplacement

/-- Canonical over-`A` left-fibrant replacement of `underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x`. -/
abbrev underSliceLeftRoofOverAReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  leftFibrantReplacement (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)

/-- Left-anodyne unit `underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ underSliceLeftRoofOverAReplacement ell x`. -/
def underSliceLeftRoofToOverAReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ underSliceLeftRoofOverAReplacement ell x :=
  toLeftFibrantReplacement (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)

/-- Left-fibration projection `underSliceLeftRoofOverAReplacement ell x ⟶ A.obj`. -/
def underSliceLeftRoofOverAReplacementProj {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofOverAReplacement ell x ⟶ A.obj :=
  leftFibrantReplacementProj (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)

instance underSliceLeftRoofOverAReplacementProj_leftFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    LeftFibration (underSliceLeftRoofOverAReplacementProj ell x) :=
  leftFibrantReplacementProj_leftFibration _

lemma underSliceLeftRoofToOverAReplacement_leftAnodyne
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    leftAnodyneExtensions (underSliceLeftRoofToOverAReplacement ell x) :=
  toLeftFibrantReplacement_leftAnodyne _

@[simp]
lemma underSliceLeftRoofToOverAReplacement_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofToOverAReplacement ell x ≫ underSliceLeftRoofOverAReplacementProj ell x =
      underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
  toLeftFibrantReplacement_comp_proj _

/-- Canonical over-`L` left-fibrant replacement of `underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom`. -/
abbrev underSliceLeftRoofOverLReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  leftFibrantReplacement (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

/-- Left-anodyne unit `underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ underSliceLeftRoofOverLReplacement ell x`. -/
def underSliceLeftRoofToOverLReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ underSliceLeftRoofOverLReplacement ell x :=
  toLeftFibrantReplacement (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

/-- Left-fibration projection `underSliceLeftRoofOverLReplacement ell x ⟶ L.obj`. -/
def underSliceLeftRoofOverLReplacementProj {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofOverLReplacement ell x ⟶ L.obj :=
  leftFibrantReplacementProj (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

instance underSliceLeftRoofOverLReplacementProj_leftFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    LeftFibration (underSliceLeftRoofOverLReplacementProj ell x) :=
  leftFibrantReplacementProj_leftFibration _

/-- Canonical over-`A` descent comparison from the over-`A` replacement to the pullback of the over-`L` replacement. -/
def underSliceLeftRoofOverAToOverLPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofOverAReplacement ell x ⟶
      pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x) :=
  have : LeftFibration (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  leftFibrantReplacementLift
    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
    (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x))
    (pullback.lift
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofToOverLReplacement ell x)
      (toLeftFibrantReplacement_comp_proj _).symm)
    (pullback.lift_fst _ _ _)

/-- **Group 1 Master `hfib` Reduction via Over-`A` Left-Fibrant Replacement**:
if for vertex `b : A.obj _⦋0⦌`:
1. the over-`A` fiber map `j_b : underSliceLeftRoof(A, W_sat, x)_b ⟶ (underSliceLeftRoofOverAReplacement ell x)_b`
   is an `allEdges`-localization, and
2. there is a bicategorical equivalence `ψ : (underSliceLeftRoofOverAReplacement ell x)_b ⟶ Map_L(ell x, ell b)`
   whose composite `j_b ≫ ψ` commutes with the canonical map into `underSliceLeftRoof(L, equiv, ell x)_{ell b}`,
then `hfib` holds for `underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell) _ x` at `b`. -/
theorem underSliceLeftRoof_hfib_of_overA_groupoidification_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hFibGroupoid :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
      have : LeftFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x)) :=
        quasicategory_of_leftFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x))
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
            (pullback.snd (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
              underSliceLeftRoofToOverAReplacement ell x)
            (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
              pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b)
              (underSliceLeftRoofOverAReplacementProj ell x), inferInstance⟩))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (underSliceLeftRoofOverAReplacementProj ell x),
          by
            have : LeftFibration
                (pullback.fst (endpointVertex A.obj b)
                  (underSliceLeftRoofOverAReplacementProj ell x)) :=
              leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_leftFibration
              (pullback.fst (endpointVertex A.obj b)
                (underSliceLeftRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (qcatIsofibration_of_leftFibration _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToOverAReplacement ell x)
        (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  have : SSet.InnerFibration
      (pullback.fst (endpointVertex A.obj b)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
    (qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
  have : LeftFibration
      (pullback.fst (endpointVertex A.obj b)
        (underSliceLeftRoofOverAReplacementProj ell x)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  let jb :
      (⟨pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
          SSet.quasicategory_of_innerFibration
            (pullback.fst (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b)
          (underSliceLeftRoofOverAReplacementProj ell x),
          quasicategory_of_leftFibration
            (pullback.fst (endpointVertex A.obj b)
              (underSliceLeftRoofOverAReplacementProj ell x))⟩ :=
    ObjectProperty.homMk
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToOverAReplacement ell x)
        (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
          pullback.condition]))
  refine LeftRoofFiberLocalization.underSliceLeftRoof_hfib_of_leftMappingSpace_groupoidification
    ell x b (jb ≫ ψ) ?_ hcomm
  exact allEdges_localization_of_comp_bicategoricalEquivalence jb ψ hFibGroupoid hψ fun e ↦
    LeftFibration.edgeIsEquivalence_of_map
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
      (SSet.Edge.mk' e)
      (edgeIsEquivalence_of_edge_eq_drfe _
        (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (by
          apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext k; exact Fin.eq_zero _)
        (edgeIsEquivalence_id _))

/-- **Group 1 Smooth Base-Change + Descent `hfib` Theorem**:
combines `leftAnodyne_fiber_allEdges_localization_of_overSlice_smooth_and_pullback` with
`underSliceLeftRoof_hfib_of_overA_groupoidification_and_descent`. -/
theorem underSliceLeftRoof_hfib_of_smooth_pullback_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hSmooth :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            overSliceBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hPull :
      IsWLocalizationEquivalence
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b)
          (underSliceLeftRoofOverAReplacementProj ell x)))
        (pullback.lift
          (pullback.fst (overSliceEdgeSourceProjection A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (overSliceEdgeSourceProjection A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            underSliceLeftRoofToOverAReplacement ell x)
          (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
            pullback.condition]))
        (fun _ _ ↦ trivial))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (underSliceLeftRoofOverAReplacementProj ell x),
          by
            have : LeftFibration
                (pullback.fst (endpointVertex A.obj b)
                  (underSliceLeftRoofOverAReplacementProj ell x)) :=
              leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_leftFibration
              (pullback.fst (endpointVertex A.obj b)
                (underSliceLeftRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (qcatIsofibration_of_leftFibration _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToOverAReplacement ell x)
        (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  underSliceLeftRoof_hfib_of_overA_groupoidification_and_descent ell x b
    (leftAnodyne_fiber_allEdges_localization_of_overSlice_smooth_and_pullback
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)
      (underSliceLeftRoofOverAReplacementProj ell x)
      (underSliceLeftRoofToOverAReplacement ell x)
      (underSliceLeftRoofToOverAReplacement_comp_proj ell x)
      b hSmooth hPull)
    ψ hψ hcomm

/-! ### Section 3b: Group 2 Dual (`overSliceRightRoof`) Over-`A` / Over-`L` Right-Fibrant Replacements -/

/-- Canonical over-`A` right-fibrant replacement of `overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x`. -/
abbrev overSliceRightRoofOverAReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  rightFibrantReplacement (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)

/-- Right-anodyne unit `overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ overSliceRightRoofOverAReplacement ell x`. -/
def overSliceRightRoofToOverAReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ overSliceRightRoofOverAReplacement ell x :=
  toRightFibrantReplacement (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)

/-- Right-fibration projection `overSliceRightRoofOverAReplacement ell x ⟶ A.obj`. -/
def overSliceRightRoofOverAReplacementProj {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofOverAReplacement ell x ⟶ A.obj :=
  rightFibrantReplacementProj (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)

instance overSliceRightRoofOverAReplacementProj_rightFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    RightFibration (overSliceRightRoofOverAReplacementProj ell x) :=
  rightFibrantReplacementProj_rightFibration _

lemma overSliceRightRoofToOverAReplacement_rightAnodyne
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    UnderSliceBasepointAnodyne.rightAnodyneExtensions (overSliceRightRoofToOverAReplacement ell x) :=
  toRightFibrantReplacement_rightAnodyne _

@[simp]
lemma overSliceRightRoofToOverAReplacement_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofToOverAReplacement ell x ≫ overSliceRightRoofOverAReplacementProj ell x =
      overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
  toRightFibrantReplacement_comp_proj _

/-- Canonical over-`L` right-fibrant replacement of `overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom`. -/
abbrev overSliceRightRoofOverLReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  rightFibrantReplacement (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

/-- Right-anodyne unit `overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ overSliceRightRoofOverLReplacement ell x`. -/
def overSliceRightRoofToOverLReplacement {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ overSliceRightRoofOverLReplacement ell x :=
  toRightFibrantReplacement (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

/-- Right-fibration projection `overSliceRightRoofOverLReplacement ell x ⟶ L.obj`. -/
def overSliceRightRoofOverLReplacementProj {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofOverLReplacement ell x ⟶ L.obj :=
  rightFibrantReplacementProj (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom)

instance overSliceRightRoofOverLReplacementProj_rightFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    RightFibration (overSliceRightRoofOverLReplacementProj ell x) :=
  rightFibrantReplacementProj_rightFibration _

/-- Canonical over-`A` descent comparison from the over-`A` right-fibrant replacement to the
pullback of the over-`L` right-fibrant replacement. -/
def overSliceRightRoofOverAToOverLPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofOverAReplacement ell x ⟶
      pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x) :=
  have : RightFibration (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  rightFibrantReplacementLift
    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
    (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x))
    (pullback.lift
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofToOverLReplacement ell x)
      (toRightFibrantReplacement_comp_proj _).symm)
    (pullback.lift_fst _ _ _)

/-- **Group 2 Master `hfib` Reduction via Over-`A` Right-Fibrant Replacement**:
if for vertex `b : A.obj _⦋0⦌`:
1. the over-`A` fiber map `j_b : overSliceRightRoof(A, W_sat, x)_b ⟶ (overSliceRightRoofOverAReplacement ell x)_b`
   is an `allEdges`-localization, and
2. there is a bicategorical equivalence `ψ : (overSliceRightRoofOverAReplacement ell x)_b ⟶ Map_L(ell b, ell x)`
   whose composite `j_b ≫ ψ` commutes with the canonical map into `overSliceRightRoof(L, equiv, ell x)_{ell b}`,
then `hfib` holds for `overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell) _ x` at `b`. -/
theorem overSliceRightRoof_hfib_of_overA_groupoidification_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hFibGroupoid :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
      have : RightFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x)) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x)) :=
        quasicategory_of_rightFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x))
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
            (pullback.snd (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
              overSliceRightRoofToOverAReplacement ell x)
            (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
              pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x), inferInstance⟩))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (overSliceRightRoofOverAReplacementProj ell x),
          by
            have : RightFibration
                (pullback.fst (endpointVertex A.obj b)
                  (overSliceRightRoofOverAReplacementProj ell x)) :=
              rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_rightFibration
              (pullback.fst (endpointVertex A.obj b)
                (overSliceRightRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToOverAReplacement ell x)
        (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  have : SSet.InnerFibration
      (pullback.fst (endpointVertex A.obj b)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
    (qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
  have : RightFibration
      (pullback.fst (endpointVertex A.obj b)
        (overSliceRightRoofOverAReplacementProj ell x)) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  let jb :
      (⟨pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
          SSet.quasicategory_of_innerFibration
            (pullback.fst (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b)
          (overSliceRightRoofOverAReplacementProj ell x),
          quasicategory_of_rightFibration
            (pullback.fst (endpointVertex A.obj b)
              (overSliceRightRoofOverAReplacementProj ell x))⟩ :=
    ObjectProperty.homMk
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToOverAReplacement ell x)
        (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
          pullback.condition]))
  refine LeftRoofFiberLocalization.overSliceRightRoof_hfib_of_rightMappingSpace_groupoidification
    ell x b (jb ≫ ψ) ?_ hcomm
  exact mappingLocalization_comp_of_isBicategoricalEquivalence _ jb ψ hFibGroupoid hψ

/-- **Group 2 Proper Base-Change + Descent `hfib` Theorem**:
combines `rightAnodyne_fiber_allEdges_localization_of_underSlice_proper_and_pullback` with
`overSliceRightRoof_hfib_of_overA_groupoidification_and_descent`. -/
theorem overSliceRightRoof_hfib_of_proper_pullback_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hProper :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hPull :
      IsWLocalizationEquivalence
        (allEdges (pullback (edgeSourceFiberTarget A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b)
          (overSliceRightRoofOverAReplacementProj ell x)))
        (pullback.lift
          (pullback.fst (edgeSourceFiberTarget A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (edgeSourceFiberTarget A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            overSliceRightRoofToOverAReplacement ell x)
          (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
            pullback.condition]))
        (fun _ _ ↦ trivial))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (overSliceRightRoofOverAReplacementProj ell x),
          by
            have : RightFibration
                (pullback.fst (endpointVertex A.obj b)
                  (overSliceRightRoofOverAReplacementProj ell x)) :=
              rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_rightFibration
              (pullback.fst (endpointVertex A.obj b)
                (overSliceRightRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToOverAReplacement ell x)
        (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  overSliceRightRoof_hfib_of_overA_groupoidification_and_descent ell x b
    (rightAnodyne_fiber_allEdges_localization_of_underSlice_proper_and_pullback
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)
      (overSliceRightRoofOverAReplacementProj ell x)
      (overSliceRightRoofToOverAReplacement ell x)
      (overSliceRightRoofToOverAReplacement_comp_proj ell x)
      b hProper hPull)
    ψ hψ hcomm

end GeneralRoofFibrantReplacement

/-! ## Section 4: Concrete Direct-DG Specializations -/

section DirectDGSpecializations

/-- Direct-DG Group 1 (`underSliceLeftRoof`) `hfib` via over-`A` left-fibrant replacement + descent. -/
abbrev directDG_underSliceLeftRoof_hfib_of_overA_groupoidification_and_descent :=
  @underSliceLeftRoof_hfib_of_overA_groupoidification_and_descent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

/-- Direct-DG Group 1 (`underSliceLeftRoof`) `hfib` via smooth base-change + pullback + descent. -/
abbrev directDG_underSliceLeftRoof_hfib_of_smooth_pullback_and_descent :=
  @underSliceLeftRoof_hfib_of_smooth_pullback_and_descent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

/-- Direct-DG Group 2 (`overSliceRightRoof`) `hfib` via over-`A` right-fibrant replacement + descent. -/
abbrev directDG_overSliceRightRoof_hfib_of_overA_groupoidification_and_descent :=
  @overSliceRightRoof_hfib_of_overA_groupoidification_and_descent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

/-- Direct-DG Group 2 (`overSliceRightRoof`) `hfib` via proper base-change + pullback + descent. -/
abbrev directDG_overSliceRightRoof_hfib_of_proper_pullback_and_descent :=
  @overSliceRightRoof_hfib_of_proper_pullback_and_descent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

end DirectDGSpecializations

end LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv

end
