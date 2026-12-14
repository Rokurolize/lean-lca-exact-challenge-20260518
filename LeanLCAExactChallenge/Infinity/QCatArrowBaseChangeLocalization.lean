/-
Copyright (c) 2026 LeanLCAExactChallenge contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectDiagramLocalization
import LeanLCAExactChallenge.Infinity.QCatArrowLocalizationBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowRoofLocalization

/-!
# Arrow Base-Change Localization for Functor Restrictions and Direct-DG Quasicategories

This file advances both remaining ingredients of arrow-category localization
`Fun(Δ[1], N_dg) ⟶ Fun(Δ[1], L_dg)`:

1. **Section 1 (`MarkedHomotopyEquivAndFunctorRestrictionPullback`)**:
   - Proves `isWLocalizationEquivalence_of_markedHomotopyEquiv`, extending
     `isWLocalizationEquivalence_of_markedDeformationRetract` from strict retracts to arbitrary
     marked homotopy equivalences.
   - Proves `edgeIsEquivalence_pullback_functorRestriction`: in a pullback
     `pullback g (internalHomPrecomp v L.obj)` of quasicategories along any monomorphism
     `v : K₀ ⟶ K₁`, an edge whose projections to `X` and `Fun(K₁, L)` are equivalences is an
     equivalence in the pullback (via
     `intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers`).
   - Constructs `equivIntervalMaxMap : Δ[1] ⊗ nerve EquivalenceInterval ⟶ nerve EquivalenceInterval`
     and proves `functorRestriction_lift_equivInterval_homotopy` (via
     `equivalenceIntervalEval₀_mem_monomorphisms_rlp`).
   - Proves **unconditionally** (`functorRestriction_pullback_equivIntervalInclusion_isBicategoricalEquivalence`)
     that for **any** monomorphism `v : K₀ ⟶ K₁`, quasicategory `L`, and
     `f : nerve EquivalenceInterval ⟶ Fun(K₀, L)`, pulling back `Δ[1] ↪ nerve EquivalenceInterval`
     along `p_v = internalHomPrecomp v L.obj : Fun(K₁, L) ⟶ Fun(K₀, L)` induces a bicategorical
     equivalence `Fun(E_J, Q) ⟶ Fun_{W₁}(E₁, Q)` for every quasicategory `Q`.

2. **Section 2 (`GeneralPStarProdAndFunctorRestrictionPresentationPullback`)**:
   - Proves `pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence_general`,
     removing the `[LeftFibration p]` assumption from
     `pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence`.
   - Proves **unconditionally** (`functorRestriction_presentation_pullback_isBicategoricalEquivalence`)
     that pulling back an equivalence-forcing presentation `X ⟶ P` along
     `p_v = internalHomPrecomp v L.obj` induces a bicategorical equivalence
     `Fun(E_P, Q) ⟶ Fun_{W_X}(E_X, Q)` for every quasicategory `Q`.
   - Combines this with `innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence_of_innerFibration`
     to reduce `MappingQuasicategoryLocalizationProperty` of the second-stage base-change map
     `E_X ⟶ Fun(K₁, L)` to `SSet.InnerFibration (pStarProdProj p_v Q.obj)`.

3. **Section 3 (`DirectDGArrowBaseChangeAndRoofClosure`, namespace `MetrizableBoundedComplexes`)**:
   - Instantiates Sections 1–2 for `directDGCoherentNerveToLocalizedQCatMap` and any vertex
     inclusion `v : Δ[0] ⟶ Δ[1]` (`δ 1` source or `δ 0` target).
   - Connects `arrowVertexBaseChangeFirstMap (δ 0)` / `arrowVertexBaseChangeFirstMap (δ 1)` with
     `directDGRightRoofQCat` and `directDGLeftRoofQCat`, and packages the end-to-end arrow,
     pullback-corner, pushout-corner, and square-shape localization reductions.
-/

universe u

namespace LeanLCAExactChallenge
namespace Infinity

section MarkedHomotopyEquivAndFunctorRestrictionPullback

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

private lemma edgeIsEquivalence_of_edge_eq_baseChange
    {Q : SSet.{u}} {e₁ e₂ : Q _⦋1⦌} (h : e₁ = e₂)
    (he₁ : EdgeIsEquivalence (SSet.Edge.mk' e₁)) :
    EdgeIsEquivalence (SSet.Edge.mk' e₂) := by
  subst h; exact he₁

private lemma edgeIsEquivalence_mk'_of_map_baseChange
    {X Y : SSet.{u}} (f : X ⟶ Y) {x₀ x₁ : X _⦋0⦌} (e : SSet.Edge x₀ x₁)
    (he : EdgeIsEquivalence e) :
    EdgeIsEquivalence (SSet.Edge.mk' (f.app (op ⦋1⦌) e.edge)) := by
  have h0 : SimplicialObject.δ Y 1 (f.app (op ⦋1⦌) e.edge) = f.app (op ⦋0⦌) x₀ :=
    calc SimplicialObject.δ Y 1 (f.app (op ⦋1⦌) e.edge)
        = f.app (op ⦋0⦌) (SimplicialObject.δ X 1 e.edge) :=
          (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 1).op) e.edge).symm
      _ = f.app (op ⦋0⦌) x₀ := congrArg (f.app (op ⦋0⦌)) e.src_eq
  have h1 : SimplicialObject.δ Y 0 (f.app (op ⦋1⦌) e.edge) = f.app (op ⦋0⦌) x₁ :=
    calc SimplicialObject.δ Y 0 (f.app (op ⦋1⦌) e.edge)
        = f.app (op ⦋0⦌) (SimplicialObject.δ X 0 e.edge) :=
          (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 0).op) e.edge).symm
      _ = f.app (op ⦋0⦌) x₁ := congrArg (f.app (op ⦋0⦌)) e.tgt_eq
  have heq : SSet.Edge.castEndpoints h0 h1 (e.map f) =
      SSet.Edge.mk' (f.app (op ⦋1⦌) e.edge) := by
    apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
  rw [← heq]
  exact EdgeIsEquivalence.castEndpoints (he.map f) h0 h1

private lemma edgeIsEquivalence_map_comp_baseChange
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (e : X _⦋1⦌)
    (h : EdgeIsEquivalence ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g)) :
    EdgeIsEquivalence ((SSet.Edge.mk' e).map (f ≫ g)) := by
  have h0 : (f ≫ g).app (op ⦋0⦌) (SimplicialObject.δ X 1 e) =
      g.app (op ⦋0⦌) (SimplicialObject.δ Y 1 (f.app (op ⦋1⦌) e)) :=
    congrArg (g.app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 1).op) e)
  have h1 : (f ≫ g).app (op ⦋0⦌) (SimplicialObject.δ X 0 e) =
      g.app (op ⦋0⦌) (SimplicialObject.δ Y 0 (f.app (op ⦋1⦌) e)) :=
    congrArg (g.app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 0).op) e)
  have heq : SSet.Edge.castEndpoints h0 h1 ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g) =
      (SSet.Edge.mk' e).map (f ≫ g) := by
    apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
  rw [← heq]
  exact EdgeIsEquivalence.castEndpoints h h0 h1

private lemma uncurry_comp_internalHomPrecomp_baseChange
    {A B C Q : SSet.{u}} (m : C ⟶ (ihom B).obj Q) (f : A ⟶ B) :
    MonoidalClosed.uncurry (m ≫ internalHomPrecomp f Q) =
      (f ▷ C) ≫ MonoidalClosed.uncurry m := by
  simp [internalHomPrecomp, MonoidalClosed.uncurry_eq, MonoidalClosed.pre, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]

private lemma internalHomPrecomp_id_baseChange (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp (internalHomPrecomp (𝟙 X) Q), uncurry_comp_internalHomPrecomp_baseChange]
  simp

private def isLimit_internalHom_fan_baseChange {J : Type*} {A : J → SSet.{u}} {X Q : SSet.{u}}
    {inj : ∀ j, A j ⟶ X} (hc : IsColimit (Cofan.mk X inj)) :
    IsLimit (Fan.mk ((ihom X).obj Q) (fun j ↦ internalHomPrecomp (inj j) Q)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ MonoidalClosed.curry (
    let t : Cofan A := Cofan.mk ((ihom s.pt).obj Q)
      (fun j ↦ MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))
    (β_ X s.pt).hom ≫ MonoidalClosed.uncurry (hc.desc t))) ?_ ?_
  · intro s j
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (_ ≫ internalHomPrecomp (inj j) Q) = _
    rw [uncurry_comp_internalHomPrecomp_baseChange, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left]
    have hfac : inj j ≫ hc.desc (Cofan.mk ((ihom s.pt).obj Q)
        (fun j ↦ MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))) =
        MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)) :=
      hc.fac _ ⟨j⟩
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_left, hfac]
    simp [MonoidalClosed.uncurry_curry]
  · intro s m hm
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply (cancel_epi (β_ s.pt X).hom).1
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    apply MonoidalClosed.curry_injective
    apply hc.hom_ext
    intro ⟨j⟩
    rw [MonoidalClosed.curry_uncurry, hc.fac]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change (s.pt ◁ inj j) ≫ (β_ s.pt X).hom ≫ MonoidalClosed.uncurry m =
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))
    rw [MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_right_assoc]
    have hmj := congrArg MonoidalClosed.uncurry (hm j)
    change MonoidalClosed.uncurry (m ≫ internalHomPrecomp (inj j) Q) = _ at hmj
    rw [uncurry_comp_internalHomPrecomp_baseChange] at hmj
    rw [hmj]

/-- **Marked homotopy equivalence induces `IsWLocalizationEquivalence`**:
given marking-preserving maps `i : X ⟶ Y` and `r : Y ⟶ X` together with marked homotopies
`HX : Δ[1] ⊗ X ⟶ X` (from `𝟙 X` to `i ≫ r`) and `HY : Δ[1] ⊗ Y ⟶ Y` (from `𝟙 Y` to `r ≫ i`),
both `i` and `r` are `IsWLocalizationEquivalence`s. -/
theorem isWLocalizationEquivalence_of_markedHomotopyEquiv
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (i : X ⟶ Y) (r : Y ⟶ X)
    (hi : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (i.app (op ⦋1⦌) e))
    (hr : ∀ e : Y _⦋1⦌, WY.marked e → WX.marked (r.app (op ⦋1⦌) e))
    (HX : (Δ[1] : SSet.{u}) ⊗ X ⟶ X)
    (hHX₀ : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ HX = 𝟙 X)
    (hHX₁ : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ HX = i ≫ r)
    (hHX_mark : ∀ x : X _⦋0⦌, WX.marked (HX.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
        ((Δ[1] : SSet.{u}) ⊗ X).obj (op ⦋1⦌))))
    (HY : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Y)
    (hHY₀ : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Y) ≫ HY = 𝟙 Y)
    (hHY₁ : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Y) ≫ HY = r ≫ i)
    (hHY_mark : ∀ y : Y _⦋0⦌, WY.marked (HY.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
        ((Δ[1] : SSet.{u}) ⊗ Y).obj (op ⦋1⦌)))) :
    IsWLocalizationEquivalence WX WY i hi ∧ IsWLocalizationEquivalence WY WX r hr := by
  have hir : ∀ e : X _⦋1⦌, WX.marked e → WX.marked ((i ≫ r).app (op ⦋1⦌) e) :=
    fun e he ↦ hr _ (hi e he)
  have hri : ∀ e : Y _⦋1⦌, WY.marked e → WY.marked ((r ≫ i).app (op ⦋1⦌) e) :=
    fun e he ↦ hi _ (hr e he)
  have hEquivQ : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking i hi Q) ∧
      IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking r hr Q) := by
    intro Q
    let F := relativeInternalHomPrecompQCatOfMarking r hr Q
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
    have hFG_eq : F ≫ G = relativeInternalHomPrecompQCatOfMarking (i ≫ r) hir Q := by
      dsimp only [F, G]
      exact relativeInternalHomPrecompQCatOfMarking_comp i hi r hr Q
    have hGF_eq : G ≫ F = relativeInternalHomPrecompQCatOfMarking (r ≫ i) hri Q := by
      dsimp only [F, G]
      exact relativeInternalHomPrecompQCatOfMarking_comp r hr i hi Q
    let ηIso := (eqToIso (relativeInternalHomPrecompQCatOfMarking_id WX Q).symm) ≪≫
      (relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (WX := WX) (WY := WX) (fun _ h ↦ h) hir HX hHX₀ hHX₁ hHX_mark Q) ≪≫
      (eqToIso hFG_eq.symm)
    let εIso := (eqToIso hGF_eq) ≪≫
      (relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (WX := WY) (WY := WY) (fun _ h ↦ h) hri HY hHY₀ hHY₁ hHY_mark Q).symm ≪≫
      (eqToIso (relativeInternalHomPrecompQCatOfMarking_id WY Q))
    let eFG := Bicategory.Equivalence.mkOfAdjointifyCounit ηIso εIso
    let eGF := Bicategory.Equivalence.mkOfAdjointifyCounit εIso.symm ηIso.symm
    exact ⟨⟨eGF, rfl⟩, ⟨eFG, rfl⟩⟩
  exact ⟨fun Q ↦ (hEquivQ Q).1, fun Q ↦ (hEquivQ Q).2⟩

private lemma equivalenceIntervalEval₀_uncurry_app_local
    {X Q : SSet.{u}} (f : X ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (f ≫ equivalenceIntervalEval₀ Q).app U x =
      (MonoidalClosed.uncurry f).app U
        (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U), x) := by
  have hcomp : equivalenceIntervalEval₀ Q =
      (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q ≫ internalHomEdgeEval₀ Q := by
    dsimp only [equivalenceIntervalEval₀, equivEdgeEval₀]
    rw [← Category.assoc,
      equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q]
    rfl
  rw [hcomp, ← Category.assoc]
  let g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
    f ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q
  have hg : (g ≫ internalHomEdgeEval₀ Q).app U x =
      (MonoidalClosed.uncurry g).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x) := by
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]; rfl
  rw [hg]
  dsimp only [g]
  rw [MonoidalClosed.uncurry_pre_app]
  have h0 : equivalenceIntervalInclusion.{u}.app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) =
      equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U) := by
    have heq : equivalenceIntervalZeroInclusion.{u} =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [equivalenceIntervalZeroInclusion]
      erw [SSet.yonedaEquiv.apply_symm_apply]
      rw [SSet.yonedaEquiv_comp, equivalenceIntervalInclusion, SSet.yonedaEquiv_symm_app]
      exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ PUnit.ext _ _)
    rw [heq]
    change equivalenceIntervalInclusion.{u}.app U _ =
      equivalenceIntervalInclusion.{u}.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U _)
    congr 1
  change (MonoidalClosed.uncurry f).app U
      (equivalenceIntervalInclusion.{u}.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0), x) = _
  rw [h0]

/-- **Pullback equivalence detection along functor restriction**: in the pullback
`pullback g (internalHomPrecomp v L.obj)` of quasicategories along any monomorphism
`v : K₀ ⟶ K₁`, an edge whose projections to `X` and `Fun(K₁, L)` are both `EdgeIsEquivalence`s
is an `EdgeIsEquivalence` in the pullback. -/
theorem edgeIsEquivalence_pullback_functorRestriction
    {X : SSet.QCat.{u}} {L : SSet.QCat.{u}} {K₀ K₁ : SSet.{u}}
    (v : K₀ ⟶ K₁) [Mono v]
    (g : X.obj ⟶ (ihom K₀).obj L.obj)
    (e : (pullback g (internalHomPrecomp v L.obj)) _⦋1⦌)
    (hX : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.fst g (internalHomPrecomp v L.obj)).app (op ⦋1⦌) e)))
    (hE : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd g (internalHomPrecomp v L.obj)).app (op ⦋1⦌) e))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  let p := internalHomPrecomp v L.obj
  obtain ⟨JX, hJX_incl, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence _ hX
  -- Transpose `JX ≫ g : J ⟶ Fun(K₀, L)` to `u₀ : K₀ ⟶ Fun(J, L)`.
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let u₀ : K₀ ⟶ (ihom J).obj L.obj :=
    MonoidalClosed.curry ((β_ J K₀).hom ≫ MonoidalClosed.uncurry (JX ≫ g))
  -- Transpose `snd(e) : Δ[1] ⟶ Fun(K₁, L)` to `u₁_amb : K₁ ⟶ Fun(Δ[1], L)`.
  let e₁ : (Δ[1] : SSet.{u}) ⟶ (ihom K₁).obj L.obj :=
    SSet.yonedaEquiv.symm ((pullback.snd g p).app (op ⦋1⦌) e)
  let u₁_amb : K₁ ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) K₁).hom ≫ MonoidalClosed.uncurry e₁)
  -- Every vertex of `u₁_amb` is an equivalence edge in `L`, since `snd(e)` is an equivalence in `Fun(K₁, L)`.
  have hu₁_mem : ∀ (U : SimplexCategoryᵒᵖ) (k : K₁.obj U),
      u₁_amb.app U k ∈ (equivalenceEdgeInternalHom L.obj).obj U := by
    intro U k i
    let k₀ : K₁ _⦋0⦌ := K₁.map (SimplexCategory.const ⦋0⦌ U.unop i).op k
    have hvert : ((ihom (Δ[1] : SSet.{u})).obj L.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (u₁_amb.app U k) = u₁_amb.app (op ⦋0⦌) k₀ := by
      exact (ConcreteCategory.congr_hom
        (u₁_amb.naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) k).symm
    rw [hvert]
    have hedge_eq : SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj (u₁_amb.app (op ⦋0⦌) k₀)) =
        (internalHomEvaluationAtVertex K₁ L.obj k₀).app (op ⦋1⦌)
          ((pullback.snd g p).app (op ⦋1⦌) e) := by
      have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) L.obj (u₁_amb.app (op ⦋0⦌) k₀) =
          e₁ ≫ internalHomEvaluationAtVertex K₁ L.obj k₀ := by
        have hunit : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj L.obj)).symm
            (u₁_amb.app (op ⦋0⦌) k₀) = (SSet.unitHomEquiv K₁).symm k₀ ≫ u₁_amb := by
          apply (SSet.unitHomEquiv _).injective
          rw [Equiv.apply_symm_apply]
          change (u₁_amb.app (op ⦋0⦌)) k₀ =
            (u₁_amb.app (op ⦋0⦌)) (((SSet.unitHomEquiv K₁).symm k₀).app (op ⦋0⦌) PUnit.unit)
          exact congrArg (u₁_amb.app (op ⦋0⦌)) ((SSet.unitHomEquiv K₁).apply_symm_apply k₀).symm
        dsimp only [internalHomVertexMap, internalHomEvaluationAtVertex, MonoidalClosed.uncurry']
        rw [hunit, MonoidalClosed.uncurry_natural_left]
        dsimp only [u₁_amb]
        rw [MonoidalClosed.uncurry_curry]
        have hrhs : e₁ ≫ (λ_ ((ihom K₁).obj L.obj)).inv ≫
            ((SSet.unitHomEquiv K₁).symm k₀ ⊗ₘ 𝟙 ((ihom K₁).obj L.obj)) ≫
              (ihom.ev K₁).app L.obj =
            (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv K₁).symm k₀ ▷ (Δ[1] : SSet.{u})) ≫
              MonoidalClosed.uncurry e₁ := by
          rw [MonoidalClosed.uncurry_eq]
          simp only [← Category.assoc]
          refine congrArg (· ≫ (ihom.ev K₁).app L.obj) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hrhs]
        simp only [← Category.assoc]
        refine congrArg (· ≫ MonoidalClosed.uncurry e₁) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hmap, SSet.yonedaEquiv_comp]
      exact congrArg ((internalHomEvaluationAtVertex K₁ L.obj k₀).app (op ⦋1⦌))
        (SSet.yonedaEquiv.apply_symm_apply _)
    have hev : EdgeIsEquivalence
        (SSet.Edge.mk' ((internalHomEvaluationAtVertex K₁ L.obj k₀).app (op ⦋1⦌)
          ((pullback.snd g p).app (op ⦋1⦌) e))) :=
      edgeIsEquivalence_mk'_of_map_baseChange (internalHomEvaluationAtVertex K₁ L.obj k₀)
        (SSet.Edge.mk' ((pullback.snd g p).app (op ⦋1⦌) e)) hE
    exact edgeIsEquivalence_of_edge_eq_baseChange hedge_eq.symm hev
  let u₁ : K₁ ⟶ (equivalenceEdgeInternalHom L.obj : SSet.{u}) :=
    SSet.Subcomplex.lift u₁_amb (by rintro U _ ⟨k, rfl⟩; exact hu₁_mem U k)
  have hsq : CommSq u₀ v (equivalenceIntervalRestrictionToEquivalenceEdges L.obj) u₁ := by
    constructor
    apply (cancel_mono (equivalenceEdgeInternalHom L.obj).ι).1
    rw [Category.assoc, Category.assoc]
    change u₀ ≫ internalHomPrecomp equivalenceIntervalInclusion L.obj = v ≫ u₁_amb
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_comp_internalHomPrecomp_baseChange, MonoidalClosed.uncurry_natural_left]
    dsimp only [u₀, u₁_amb]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
    rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hJX_incl]
    have hcond : SSet.yonedaEquiv.symm ((pullback.fst g p).app (op ⦋1⦌) e) ≫ g = e₁ ≫ p := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋1⦌)) e
    change (β_ (Δ[1] : SSet.{u}) K₀).hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((pullback.fst g p).app (op ⦋1⦌) e) ≫ g) = _
    rw [hcond, uncurry_comp_internalHomPrecomp_baseChange]
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc]
  have hrlp := intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers L.obj
    (hasAllSpecialLeftHornFillers_direct L.obj)
  have : HasLiftingProperty v (equivalenceIntervalRestrictionToEquivalenceEdges L.obj) :=
    hrlp v (MorphismProperty.monomorphisms.infer_property v)
  let liftK₁ : K₁ ⟶ (ihom J).obj L.obj := hsq.lift
  let JE : J ⟶ (ihom K₁).obj L.obj :=
    MonoidalClosed.curry ((β_ K₁ J).hom ≫ MonoidalClosed.uncurry liftK₁)
  have hJE_p : JE ≫ p = JX ≫ g := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_comp_internalHomPrecomp_baseChange]
    dsimp only [JE]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, BraidedCategory.braiding_naturality_left,
      Category.assoc, ← MonoidalClosed.uncurry_natural_left, hsq.fac_left]
    dsimp only [u₀]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  have hJE_incl : equivalenceIntervalInclusion.{u} ≫ JE = e₁ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [JE]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, BraidedCategory.braiding_naturality_right,
      Category.assoc]
    have hfac : liftK₁ ≫ internalHomPrecomp equivalenceIntervalInclusion L.obj = u₁_amb := by
      have h := congrArg (· ≫ (equivalenceEdgeInternalHom L.obj).ι) hsq.fac_right
      exact h
    have hunc := congrArg MonoidalClosed.uncurry hfac
    rw [uncurry_comp_internalHomPrecomp_baseChange] at hunc
    rw [hunc]
    dsimp only [u₁_amb]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  let JPB : J ⟶ pullback g p := pullback.lift JX JE hJE_p.symm
  have hJPB_incl : equivalenceIntervalInclusion.{u} ≫ JPB = SSet.yonedaEquiv.symm e := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hJX_incl]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · rw [Category.assoc, pullback.lift_snd, hJE_incl]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hfwd : EdgeIsEquivalence
      (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge) :=
    equivalenceIntervalRestriction_isEquivalence (𝟙 J)
  have he_eq : ((CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).map JPB).edge = e := by
    have := congrArg SSet.yonedaEquiv hJPB_incl
    rw [Equiv.apply_symm_apply] at this
    rw [← this, SSet.yonedaEquiv_comp]
    rfl
  exact edgeIsEquivalence_of_edge_eq_baseChange he_eq
    (edgeIsEquivalence_mk'_of_map_baseChange JPB
      (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge) hfwd)

/-- Simplicial maximum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(a, t) ↦ max a t`. -/
def stdSimplex1MaxMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun ⟨f, h⟩ ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ max ((SSet.stdSimplex.objEquiv f).toOrderHom i)
                   ((SSet.stdSimplex.objEquiv h).toOrderHom i),
       fun i j hij ↦ max_le_max
         ((SSet.stdSimplex.objEquiv f).toOrderHom.monotone hij)
         ((SSet.stdSimplex.objEquiv h).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := by
    ext ⟨f, h⟩
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl

/-- Extension of `stdSimplex1MaxMap` to `Δ[1] ⊗ nerve EquivalenceInterval ⟶ nerve EquivalenceInterval`,
sending `(a, t)` to `0` if `a = 0 ∧ t = 0` and to `1` otherwise. -/
def equivIntervalMaxMap :
    (Δ[1] : SSet.{u}) ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} where
  app U := TypeCat.ofHom fun ⟨f, g⟩ ↦
    { obj := fun i ↦
        if (SSet.stdSimplex.objEquiv f).toOrderHom i = 0 ∧ g.obj i = EquivalenceInterval.zero
        then EquivalenceInterval.zero
        else EquivalenceInterval.one
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := by
    ext ⟨f, g⟩
    apply ComposableArrows.ext (fun _ ↦ rfl)
    intro _ _; exact PUnit.ext _ _

theorem equivIntervalMaxMap_at_zero :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ equivalenceIntervalZeroInclusion.{u}) ≫
      equivIntervalMaxMap.{u} = equivalenceIntervalInclusion.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hg0 : (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
      EquivalenceInterval.zero := rfl
  change (if (SSet.stdSimplex.objEquiv f).toOrderHom i = 0 ∧
      (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
        EquivalenceInterval.zero
      then EquivalenceInterval.zero else EquivalenceInterval.one) =
    (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj
      ((SSet.stdSimplex.objEquiv f).toOrderHom i)
  rw [hg0]
  generalize (SSet.stdSimplex.objEquiv f).toOrderHom i = a
  fin_cases a <;> rfl

theorem equivIntervalMaxMap_at_one :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ equivalenceIntervalOneInclusion.{u}) ≫
      equivIntervalMaxMap.{u} =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ equivalenceIntervalOneInclusion.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hg1 : (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
      EquivalenceInterval.one := rfl
  change (if (SSet.stdSimplex.objEquiv f).toOrderHom i = 0 ∧
      (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
        EquivalenceInterval.zero
      then EquivalenceInterval.zero else EquivalenceInterval.one) =
    (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i
  rw [hg1]; simp

theorem equivIntervalMaxMap_comp_inclusion :
    ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalInclusion.{u}) ≫ equivIntervalMaxMap.{u} =
      stdSimplex1MaxMap.{u} ≫ equivalenceIntervalInclusion.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨f, h⟩
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hinc : ∀ x : Fin 2,
      (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj x =
        if x = 0 then EquivalenceInterval.zero else EquivalenceInterval.one := by
    intro x; fin_cases x <;> rfl
  change (if (SSet.stdSimplex.objEquiv f).toOrderHom i = 0 ∧
        (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj
          ((SSet.stdSimplex.objEquiv h).toOrderHom i) =
        EquivalenceInterval.zero
      then EquivalenceInterval.zero else EquivalenceInterval.one) =
    (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj
      (max ((SSet.stdSimplex.objEquiv f).toOrderHom i) ((SSet.stdSimplex.objEquiv h).toOrderHom i))
  generalize (SSet.stdSimplex.objEquiv f).toOrderHom i = a
  generalize (SSet.stdSimplex.objEquiv h).toOrderHom i = b
  rw [hinc b, hinc (max a b)]
  fin_cases a <;> fin_cases b <;> rfl

/-- **Key lifting theorem for functor restriction**: for any monomorphism `v : K₀ ⟶ K₁`,
quasicategory `L`, simplicial set `E`, and compatible `u : E ⟶ Fun(K₁, L)` and
`w : E ⊗ J ⟶ Fun(K₀, L)`, there exists a lift `H : E ⊗ J ⟶ Fun(K₁, L)` extending `u` at `0 ∈ J`
and lying over `w` along `internalHomPrecomp v L.obj`. -/
theorem functorRestriction_lift_equivInterval_homotopy
    {K₀ K₁ E : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    (u : E ⟶ (ihom K₁).obj L.obj)
    (w : E ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj)
    (hcompat : CartesianMonoidalCategory.lift (𝟙 E)
      (SSet.stdSimplex.isTerminalObj₀.from E ≫ equivalenceIntervalZeroInclusion.{u}) ≫ w =
      u ≫ internalHomPrecomp v L.obj) :
    ∃ H : E ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₁).obj L.obj,
      CartesianMonoidalCategory.lift (𝟙 E)
        (SSet.stdSimplex.isTerminalObj₀.from E ≫ equivalenceIntervalZeroInclusion.{u}) ≫ H = u ∧
      H ≫ internalHomPrecomp v L.obj = w := by
  have : SSet.Quasicategory L.obj := L.property
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let w_curried : K₀ ⊗ E ⟶ (ihom J).obj L.obj :=
    MonoidalClosed.curry
      { app := fun U ↦ TypeCat.ofHom fun (p : (J ⊗ (K₀ ⊗ E)).obj U) ↦
          (MonoidalClosed.uncurry w).app U ((p.2.1, (p.2.2, p.1)) : (K₀ ⊗ (E ⊗ J)).obj U)
        naturality := fun _ _ g ↦ by
          ext p
          exact ConcreteCategory.congr_hom
            ((MonoidalClosed.uncurry w).naturality g) ((p.2.1, (p.2.2, p.1)) : (K₀ ⊗ (E ⊗ J)).obj _) }
  let u_unc : K₁ ⊗ E ⟶ L.obj := MonoidalClosed.uncurry u
  have hsq : CommSq w_curried (v ▷ E) (equivalenceIntervalEval₀ L.obj) u_unc := by
    constructor
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (w_curried ≫ equivalenceIntervalEval₀ L.obj).app U p =
      u_unc.app U ((v.app U p.1, p.2) : (K₁ ⊗ E).obj U)
    rw [equivalenceIntervalEval₀_uncurry_app_local]
    dsimp only [w_curried]
    rw [MonoidalClosed.uncurry_curry]
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg MonoidalClosed.uncurry hcompat) U) p
    rw [uncurry_comp_internalHomPrecomp_baseChange] at hc
    rw [MonoidalClosed.uncurry_natural_left] at hc
    exact hc
  have : Mono (v ▷ E) := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [mono_iff_injective]
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hmono : Function.Injective (v.app U) := (mono_iff_injective _).1 inferInstance
    exact Prod.ext (hmono h1) h2
  have : HasLiftingProperty (v ▷ E) (equivalenceIntervalEval₀ L.obj) :=
    equivalenceIntervalEval₀_mem_monomorphisms_rlp L.obj (v ▷ E)
      (MorphismProperty.monomorphisms.infer_property (v ▷ E))
  let H_curried : K₁ ⊗ E ⟶ (ihom J).obj L.obj := hsq.lift
  let H : E ⊗ J ⟶ (ihom K₁).obj L.obj :=
    MonoidalClosed.curry
      { app := fun U ↦ TypeCat.ofHom fun (p : (K₁ ⊗ (E ⊗ J)).obj U) ↦
          (MonoidalClosed.uncurry H_curried).app U ((p.2.2, (p.1, p.2.1)) : (J ⊗ (K₁ ⊗ E)).obj U)
        naturality := fun _ _ g ↦ by
          ext p
          exact ConcreteCategory.congr_hom
            ((MonoidalClosed.uncurry H_curried).naturality g)
            ((p.2.2, (p.1, p.2.1)) : (J ⊗ (K₁ ⊗ E)).obj _) }
  refine ⟨H, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry H).app U
      ((p.1, (p.2, equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U))) :
        (K₁ ⊗ (E ⊗ J)).obj U) = u_unc.app U p
    dsimp only [H]; rw [MonoidalClosed.uncurry_curry]
    have hfr := ConcreteCategory.congr_hom (NatTrans.congr_app hsq.fac_right U) p
    rw [equivalenceIntervalEval₀_uncurry_app_local] at hfr
    exact hfr
  · apply MonoidalClosed.uncurry_injective
    rw [uncurry_comp_internalHomPrecomp_baseChange]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry H).app U
      ((v.app U p.1, (p.2.1, p.2.2)) : (K₁ ⊗ (E ⊗ J)).obj U) =
      (MonoidalClosed.uncurry w).app U p
    dsimp only [H]; rw [MonoidalClosed.uncurry_curry]
    have hfl := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg MonoidalClosed.uncurry hsq.fac_left) U)
      ((p.2.2, (p.1, p.2.1)) : (J ⊗ (K₀ ⊗ E)).obj U)
    rw [MonoidalClosed.uncurry_natural_left] at hfl
    dsimp only [w_curried] at hfl
    rw [MonoidalClosed.uncurry_curry] at hfl
    exact hfl

private lemma equivalenceIntervalOneInclusion_eq_stdDelta1 :
    equivalenceIntervalOneInclusion.{u} =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [equivalenceIntervalOneInclusion]
  erw [SSet.yonedaEquiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp, equivalenceIntervalInclusion, SSet.yonedaEquiv_symm_app]
  exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ PUnit.ext _ _)

private lemma edgeIsEquivalence_id_local {Q : SSet.{u}} (x : Q _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.σ 0 x)) := by
  have hid : EdgeIsEquivalence (SSet.Edge.id x) := by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj Q) x))
    rw [SSet.Truncated.HomotopyCategory.homMk_id]
    infer_instance
  have h1 : Q.δ 1 (Q.σ 0 x) = x :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := Q) (i := 0)) x
  have h0 : Q.δ 0 (Q.σ 0 x) = x :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := Q) (i := 0)) x
  have hcast : SSet.Edge.castEndpoints h1 h0 (SSet.Edge.id x) =
      SSet.Edge.mk' (Q.σ 0 x) := by
    apply SSet.Edge.ext; simp [SSet.Edge.castEndpoints_edge]
  rw [← hcast]
  exact EdgeIsEquivalence.castEndpoints hid h1 h0

/-- Edge marking consisting of all `EdgeIsEquivalence` edges of a simplicial set `Q`. -/
def qcatEquivEdgeMarking (Q : SSet.{u}) : EdgeMarking Q where
  marked e := EdgeIsEquivalence (SSet.Edge.mk' e)
  id_marked x := edgeIsEquivalence_id_local x

private lemma yonedaEquiv_delta_comp_local {Q : SSet.{u}} {n : ℕ}
    (k : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ f) = Q.δ k (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ k)) = Q.δ k (SSet.yonedaEquiv f)
  have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ k) =
      (Δ[n + 1] : SSet.{u}).δ k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
  rw [h1]
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ k).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))

private lemma edgeIsEquivalence_of_comp_left_simplex
    {Q : SSet.{u}} (s : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 s)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 s))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 s)) := by
  have h02 : Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have h01 : Q.δ 0 (Q.δ 1 s) = Q.δ 0 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (0 : Fin 2)) (by decide)) s
  have h12 : Q.δ 1 (Q.δ 2 s) = Q.δ 1 (Q.δ 1 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (1 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have hcomp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.δ 2 s))
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s)))
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    ⟨s, rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl⟩
  have h1' : EdgeIsEquivalence (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    EdgeIsEquivalence.castEndpoints h1 h12 rfl
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated) := h2
  have hcomp_iso : IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))).toTruncated) := by
    rw [SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated]
    exact h1'
  have h0' : EdgeIsEquivalence (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated) _
      inferInstance hcomp_iso
  have hback : SSet.Edge.castEndpoints h02.symm h01.symm
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))) = SSet.Edge.mk' (Q.δ 0 s) := by
    apply SSet.Edge.ext; simp
  rw [← hback]
  exact EdgeIsEquivalence.castEndpoints h0' h02.symm h01.symm

private lemma edgeIsEquivalence_comp_simplex
    {Q : SSet.{u}} (s : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 s)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 s))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 s)) := by
  have h02 : Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have h01 : Q.δ 0 (Q.δ 1 s) = Q.δ 0 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (0 : Fin 2)) (by decide)) s
  have h12 : Q.δ 1 (Q.δ 2 s) = Q.δ 1 (Q.δ 1 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (1 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have hcomp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.δ 2 s))
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s)))
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    ⟨s, rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl⟩
  have h1' := EdgeIsEquivalence.comp hcomp h2 (EdgeIsEquivalence.castEndpoints h0 h02 h01)
  have hback : SSet.Edge.castEndpoints h12.symm rfl
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) = SSet.Edge.mk' (Q.δ 1 s) := by
    apply SSet.Edge.ext; simp
  rw [← hback]
  exact EdgeIsEquivalence.castEndpoints h1' h12.symm rfl

private lemma edgeIsEquivalence_of_square_three_sides
    {Q : SSet.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q)
    (hleft : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[1] : SSet.{u})) ≫ H))))
    (htop : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) ≫ H))))
    (hbot : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) ≫ H)))) :
    EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[1] : SSet.{u})) ≫ H))) := by
  let σ_lo : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
  let σ_hi : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
  have hlo_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_lo =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hlo_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_lo =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hhi_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_hi =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hhi_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_hi =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hdiag : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_lo = SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_hi := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  let s_lo : Q _⦋2⦌ := SSet.yonedaEquiv (σ_lo ≫ H)
  let s_hi : Q _⦋2⦌ := SSet.yonedaEquiv (σ_hi ≫ H)
  have hlo2 : Q.δ 2 s_lo = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
    rw [← yonedaEquiv_delta_comp_local 2 (σ_lo ≫ H), ← Category.assoc, hlo_d2]
  have hlo0 : Q.δ 0 s_lo = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) ≫ H) := by
    rw [← yonedaEquiv_delta_comp_local 0 (σ_lo ≫ H), ← Category.assoc, hlo_d0]
  have hhi2 : Q.δ 2 s_hi = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) ≫ H) := by
    rw [← yonedaEquiv_delta_comp_local 2 (σ_hi ≫ H), ← Category.assoc, hhi_d2]
  have hhi0 : Q.δ 0 s_hi = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
    rw [← yonedaEquiv_delta_comp_local 0 (σ_hi ≫ H), ← Category.assoc, hhi_d0]
  have hlo1_hi1 : Q.δ 1 s_lo = Q.δ 1 s_hi := by
    rw [← yonedaEquiv_delta_comp_local 1 (σ_lo ≫ H), ← yonedaEquiv_delta_comp_local 1 (σ_hi ≫ H),
      ← Category.assoc, ← Category.assoc, hdiag]
  have hdiag_eq : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 s_lo)) :=
    edgeIsEquivalence_comp_simplex s_lo
      (edgeIsEquivalence_of_edge_eq_baseChange hlo2.symm hleft)
      (edgeIsEquivalence_of_edge_eq_baseChange hlo0.symm hbot)
  have hright_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 s_hi)) :=
    edgeIsEquivalence_of_comp_left_simplex s_hi
      (edgeIsEquivalence_of_edge_eq_baseChange hhi2.symm htop)
      (edgeIsEquivalence_of_edge_eq_baseChange hlo1_hi1 hdiag_eq)
  exact edgeIsEquivalence_of_edge_eq_baseChange hhi0 hright_hi

private lemma relativeInternalHom_eq_top_of_all_equiv
    {X : SSet.QCat.{u}} (W : EdgeMarking X.obj)
    (hW : ∀ e : X.obj _⦋1⦌, W.marked e → EdgeIsEquivalence (SSet.Edge.mk' e))
    (Q : SSet.QCat.{u}) :
    relativeInternalHom W Q.obj = ⊤ := by
  have : SSet.Quasicategory Q.obj := Q.property
  ext U s
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  intro i e he
  let v := ((ihom X.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s
  have heq : EdgeIsEquivalence (SSet.Edge.mk' e) := hW e he
  exact heq.map (internalHomVertexMap X.obj Q.obj v)

private def relativeInternalHomQCatIsoOfAllEquiv
    {X : SSet.QCat.{u}} (W : EdgeMarking X.obj)
    (hW : ∀ e : X.obj _⦋1⦌, W.marked e → EdgeIsEquivalence (SSet.Edge.mk' e))
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory_of_quasicategory W) ≅
      internalHomQCat X.obj Q.obj inferInstance := by
  have : SSet.Quasicategory Q.obj := Q.property
  have htop := relativeInternalHom_eq_top_of_all_equiv W hW Q
  let invMap : (ihom X.obj).obj Q.obj ⟶ (relativeInternalHom W Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (𝟙 _) (by rw [htop]; exact le_top)
  have h1 : (relativeInternalHom W Q.obj).ι ≫ invMap = 𝟙 _ := by
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
  have h2 : invMap ≫ (relativeInternalHom W Q.obj).ι = 𝟙 _ :=
    SSet.Subcomplex.lift_ι _ _
  exact
    { hom := ObjectProperty.homMk (relativeInternalHom W Q.obj).ι
      inv := ObjectProperty.homMk invMap
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact h1
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact h2 }

private def equivIntervalSwapMap :
    CategoryTheory.nerve EquivalenceInterval.{u} ⟶ CategoryTheory.nerve EquivalenceInterval.{u} where
  app _ := TypeCat.ofHom fun x ↦
    { obj := fun i ↦ match x.obj i with | .zero => .one | .one => .zero
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := by
    ext x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)

private def equivIntervalSwapIso :
    (⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩ where
  hom := ObjectProperty.homMk equivIntervalSwapMap.{u}
  inv := ObjectProperty.homMk equivIntervalSwapMap.{u}
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    show equivIntervalSwapMap.{u} ≫ equivIntervalSwapMap.{u} = 𝟙 _
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
    change (match (match x.obj i with
      | EquivalenceInterval.zero => EquivalenceInterval.one
      | EquivalenceInterval.one => EquivalenceInterval.zero) with
      | EquivalenceInterval.zero => EquivalenceInterval.one
      | EquivalenceInterval.one => EquivalenceInterval.zero) = x.obj i
    cases x.obj i <;> rfl
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    show equivIntervalSwapMap.{u} ≫ equivIntervalSwapMap.{u} = 𝟙 _
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
    change (match (match x.obj i with
      | EquivalenceInterval.zero => EquivalenceInterval.one
      | EquivalenceInterval.one => EquivalenceInterval.zero) with
      | EquivalenceInterval.zero => EquivalenceInterval.one
      | EquivalenceInterval.one => EquivalenceInterval.zero) = x.obj i
    cases x.obj i <;> rfl

private theorem equivalenceIntervalOneInclusion_isBicategoricalEquivalence :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk equivalenceIntervalOneInclusion.{u} :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) := by
  have hcomp :
      (ObjectProperty.homMk equivalenceIntervalZeroInclusion.{u} :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) ≫
        equivIntervalSwapIso.{u}.hom =
      ObjectProperty.homMk equivalenceIntervalOneInclusion.{u} := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    show equivalenceIntervalZeroInclusion.{u} ≫ equivIntervalSwapMap.{u} =
      equivalenceIntervalOneInclusion.{u}
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, equivalenceIntervalZeroInclusion, equivalenceIntervalOneInclusion]
    erw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
    exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ PUnit.ext _ _)
  rw [← hcomp]
  exact equivalenceIntervalZeroInclusion_isBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_qcatIso equivIntervalSwapIso.{u})

set_option maxHeartbeats 600000 in
/-- **Unconditional pullback of `Δ[1] ↪ nerve EquivalenceInterval` along any functor restriction**:
for any monomorphism `v : K₀ ⟶ K₁`, quasicategory `L`, and
`f : nerve EquivalenceInterval ⟶ Fun(K₀, L)`, pulling back `equivalenceIntervalInclusion` along
`p = internalHomPrecomp v L.obj : Fun(K₁, L) ⟶ Fun(K₀, L)` is a `W`-localization equivalence
(where `W₁` and `W_J` are the pullbacks of `qcatEquivEdgeMarking (Fun(K₁, L))`), and induces a
bicategorical equivalence `Fun(E_J, Q) ⟶ Fun_{W₁}(E₁, Q)` for every quasicategory `Q`. -/
theorem functorRestriction_pullback_equivIntervalInclusion_isWLocalizationEquivalence
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    (f : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj) :
    let p := internalHomPrecomp v L.obj
    let E₁ := pullback (equivalenceIntervalInclusion.{u} ≫ f) p
    let E_J := pullback f p
    let j₁ : E₁ ⟶ E_J :=
      pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    let W₁ : EdgeMarking E₁ :=
      pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
    let W_J : EdgeMarking E_J :=
      pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd f p)
    IsWLocalizationEquivalence W₁ W_J j₁ (fun e he ↦ by
      change EdgeIsEquivalence (SSet.Edge.mk' ((j₁ ≫ pullback.snd f p).app (op ⦋1⦌) e))
      rw [pullback.lift_snd]
      exact he) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₀).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let p := internalHomPrecomp v L.obj
  let E₁ := pullback (equivalenceIntervalInclusion.{u} ≫ f) p
  let E_J := pullback f p
  let E_v1 := pullback (equivalenceIntervalOneInclusion.{u} ≫ f) p
  let j₁ : E₁ ⟶ E_J :=
    pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let ι₁ : E_v1 ⟶ E₁ :=
    pullback.lift (pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2)) (pullback.snd _ p)
      (by
        rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)),
          ← equivalenceIntervalOneInclusion_eq_stdDelta1]
        exact pullback.condition)
  let W₁ : EdgeMarking E₁ :=
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
  let W_J : EdgeMarking E_J :=
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd f p)
  let W_v1 : EdgeMarking E_v1 :=
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
  have hj₁_m : ∀ e : E₁ _⦋1⦌, W₁.marked e → W_J.marked (j₁.app (op ⦋1⦌) e) := fun e he ↦ by
    change EdgeIsEquivalence (SSet.Edge.mk' ((j₁ ≫ pullback.snd f p).app (op ⦋1⦌) e))
    rw [pullback.lift_snd]; exact he
  have hι₁_m : ∀ e : E_v1 _⦋1⦌, W_v1.marked e → W₁.marked (ι₁.app (op ⦋1⦌) e) := fun e he ↦ by
    change EdgeIsEquivalence (SSet.Edge.mk' ((ι₁ ≫ pullback.snd _ p).app (op ⦋1⦌) e))
    rw [pullback.lift_snd]; exact he
  -- Step 1: Lift the `equivIntervalMaxMap` homotopy along `p = internalHomPrecomp v L.obj`.
  let w_base : E₁ ⊗ J ⟶ (ihom K₀).obj L.obj :=
    (pullback.fst _ p ▷ J) ≫ equivIntervalMaxMap.{u} ≫ f
  have hw_compat : CartesianMonoidalCategory.lift (𝟙 E₁)
      (SSet.stdSimplex.isTerminalObj₀.from E₁ ≫ equivalenceIntervalZeroInclusion.{u}) ≫ w_base =
      pullback.snd _ p ≫ p := by
    dsimp only [w_base]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : CartesianMonoidalCategory.lift (𝟙 E₁)
        (SSet.stdSimplex.isTerminalObj₀.from E₁ ≫ equivalenceIntervalZeroInclusion.{u}) ≫
        (pullback.fst _ p ▷ J) =
        pullback.fst _ p ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
            equivalenceIntervalZeroInclusion.{u}) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      exact Prod.ext rfl (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ PUnit.ext _ _))
    rw [h1, Category.assoc (pullback.fst _ p), equivIntervalMaxMap_at_zero, Category.assoc]
    exact pullback.condition
  obtain ⟨H_J, hHJ₀, hHJ_p⟩ :=
    functorRestriction_lift_equivInterval_homotopy v L (pullback.snd _ p) w_base hw_compat
  -- Restrict `H_J` along `E₁ ◁ equivalenceIntervalInclusion` and swap to `Δ[1] ⊗ E₁`.
  let H₁_snd : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ (ihom K₁).obj L.obj :=
    (β_ (Δ[1] : SSet.{u}) E₁).hom ≫ (E₁ ◁ equivalenceIntervalInclusion.{u}) ≫ H_J
  let H₁_fst : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ (Δ[1] : SSet.{u}) :=
    (β_ (Δ[1] : SSet.{u}) E₁).hom ≫ (pullback.fst _ p ▷ (Δ[1] : SSet.{u})) ≫ stdSimplex1MaxMap.{u}
  have hH₁_cond : H₁_fst ≫ (equivalenceIntervalInclusion.{u} ≫ f) = H₁_snd ≫ p := by
    dsimp only [H₁_fst, H₁_snd]
    rw [Category.assoc, Category.assoc]
    change _ = (β_ (Δ[1] : SSet.{u}) E₁).hom ≫
      (E₁ ◁ equivalenceIntervalInclusion.{u}) ≫ (H_J ≫ internalHomPrecomp v L.obj)
    rw [hHJ_p]
    dsimp only [w_base]
    rw [← Category.assoc (E₁ ◁ equivalenceIntervalInclusion.{u}),
      MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc _ equivIntervalMaxMap.{u},
      equivIntervalMaxMap_comp_inclusion, Category.assoc]
  let H₁ : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ E₁ := pullback.lift H₁_fst H₁_snd hH₁_cond
  -- Check `H₁` at `t = 0` is `𝟙 E₁`.
  have hH₁_zero : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) ≫ H₁ =
      𝟙 E₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      dsimp only [H₁_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change max ((SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U x)).toOrderHom i) 0 = _
      exact max_eq_left (Fin.zero_le _)
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [H₁_snd]
      have h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) ≫
          (β_ (Δ[1] : SSet.{u}) E₁).hom ≫ (E₁ ◁ equivalenceIntervalInclusion.{u}) =
          CartesianMonoidalCategory.lift (𝟙 E₁)
            (SSet.stdSimplex.isTerminalObj₀.from E₁ ≫ equivalenceIntervalZeroInclusion.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc]
          have : SSet.const stdSimplex1Vertex0 ≫ equivalenceIntervalInclusion.{u} =
              SSet.stdSimplex.isTerminalObj₀.from E₁ ≫ equivalenceIntervalZeroInclusion.{u} := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
          exact this
      have h0' := congrArg (· ≫ H_J) h0
      simpa only [Category.assoc] using h0'.trans hHJ₀
  -- Extract `r₁ : E₁ ⟶ E_v1` from `H₁` at `t = 1`.
  let r₁_snd : E₁ ⟶ (ihom K₁).obj L.obj :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) ≫ H₁_snd
  have hr₁_cond : SSet.stdSimplex.isTerminalObj₀.from E₁ ≫
      (equivalenceIntervalOneInclusion.{u} ≫ f) = r₁_snd ≫ p := by
    dsimp only [r₁_snd, H₁_snd]
    rw [Category.assoc, Category.assoc, Category.assoc]
    change _ = CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) ≫
      (β_ (Δ[1] : SSet.{u}) E₁).hom ≫ (E₁ ◁ equivalenceIntervalInclusion.{u}) ≫
      (H_J ≫ internalHomPrecomp v L.obj)
    rw [hHJ_p]
    dsimp only [w_base]
    have h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) ≫
        (β_ (Δ[1] : SSet.{u}) E₁).hom ≫ (E₁ ◁ equivalenceIntervalInclusion.{u}) ≫
        (pullback.fst _ p ▷ J) =
        pullback.fst _ p ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
            equivalenceIntervalOneInclusion.{u}) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      exact Prod.ext rfl (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ PUnit.ext _ _))
    have h1' := congrArg (· ≫ equivIntervalMaxMap.{u} ≫ f) h1
    simp only [Category.assoc] at h1'
    rw [h1', ← Category.assoc _ equivIntervalMaxMap.{u},
      equivIntervalMaxMap_at_one, Category.assoc,
      ← Category.assoc (pullback.fst _ p),
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (pullback.fst _ p ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from E₁)]
  let r₁ : E₁ ⟶ E_v1 := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E₁) r₁_snd hr₁_cond
  have hH₁_one : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) ≫ H₁ =
      r₁ ≫ ι₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      dsimp only [H₁_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change max ((SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U x)).toOrderHom i) 1 = 1
      exact max_eq_right (Fin.le_last _)
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  -- Every vertex track of `H₁` is in `W₁` (since it factors through `H_J(x, -) : J ⟶ Fun(K₁, L)`).
  have hH₁_mark : ∀ x : E₁ _⦋0⦌, W₁.marked (H₁.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
        ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌))) := by
    intro x
    let trackJ : J ⟶ (ihom K₁).obj L.obj :=
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 J) ≫ H_J
    have htrack : ((CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).map trackJ).edge =
        (pullback.snd _ p).app (op ⦋1⦌) (H₁.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
            ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌))) := by
      change trackJ.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) =
        (H₁ ≫ pullback.snd _ p).app (op ⦋1⦌) _
      rw [pullback.lift_snd]
      rfl
    have hfwd : EdgeIsEquivalence
        (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge) :=
      equivalenceIntervalRestriction_isEquivalence (𝟙 J)
    exact edgeIsEquivalence_of_edge_eq_baseChange htrack
      (edgeIsEquivalence_mk'_of_map_baseChange trackJ
        (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge) hfwd)
  -- `r₁` preserves `W₁ → W_v1` by 2-of-3 on the square `H₁ ≫ snd`!
  have hr₁_m : ∀ e : E₁ _⦋1⦌, W₁.marked e → W_v1.marked (r₁.app (op ⦋1⦌) e) := by
    intro e he
    let sqH : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K₁).obj L.obj :=
      ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) ≫ H₁ ≫ pullback.snd _ p
    have hleft : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[1] : SSet.{u})) ≫
          sqH))) := by
      have h : SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[1] : SSet.{u})) ≫
            sqH) = (pullback.snd _ p).app (op ⦋1⦌) e := by
        dsimp only [sqH]
        have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) =
            SSet.yonedaEquiv.symm e ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
          rfl
        have hc := congrArg (· ≫ H₁ ≫ pullback.snd _ p) hcomp
        have hc' : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) ≫
            H₁ ≫ pullback.snd _ p = SSet.yonedaEquiv.symm e ≫ pullback.snd _ p := by
          calc _ = (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
                (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e)) ≫
                H₁ ≫ pullback.snd _ p := by simp only [Category.assoc]
            _ = (SSet.yonedaEquiv.symm e ≫
                CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁)) ≫
                H₁ ≫ pullback.snd _ p := hc
            _ = SSet.yonedaEquiv.symm e ≫
                (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) ≫ H₁) ≫
                pullback.snd _ p := by simp only [Category.assoc]
            _ = SSet.yonedaEquiv.symm e ≫ pullback.snd _ p := by rw [hH₁_zero, Category.id_comp]
        rw [hc', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact edgeIsEquivalence_of_edge_eq_baseChange h.symm he
    have htop : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) ≫
          sqH))) := by
      have h := hH₁_mark (E₁.δ 1 e)
      have heq : H₁.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.δ 1 e)) :
            ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌)) =
          SSet.yonedaEquiv
            (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) ≫
              ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) ≫ H₁) := by
        rw [SSet.yonedaEquiv_comp]
        change H₁.app (op ⦋1⦌) _ = H₁.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext
        · rfl
        · change E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.map (SimplexCategory.δ 1).op e) =
            (SSet.yonedaEquiv.symm e).app (op ⦋1⦌) _
          rw [SSet.yonedaEquiv_symm_app]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1
      have heq2 : (pullback.snd _ p).app (op ⦋1⦌)
          (H₁.app (op ⦋1⦌)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.δ 1 e)) :
              ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌))) =
          SSet.yonedaEquiv
            (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex0) ≫
              sqH) := by
        rw [heq, ← SSet.yonedaEquiv_comp]; rfl
      exact edgeIsEquivalence_of_edge_eq_baseChange heq2 h
    have hbot : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) ≫
          sqH))) := by
      have h := hH₁_mark (E₁.δ 0 e)
      have heq : H₁.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.δ 0 e)) :
            ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌)) =
          SSet.yonedaEquiv
            (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) ≫
              ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) ≫ H₁) := by
        rw [SSet.yonedaEquiv_comp]
        change H₁.app (op ⦋1⦌) _ = H₁.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext
        · rfl
        · change E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.map (SimplexCategory.δ 0).op e) =
            (SSet.yonedaEquiv.symm e).app (op ⦋1⦌) _
          rw [SSet.yonedaEquiv_symm_app]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1
      have heq2 : (pullback.snd _ p).app (op ⦋1⦌)
          (H₁.app (op ⦋1⦌)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (E₁.δ 0 e)) :
              ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌))) =
          SSet.yonedaEquiv
            (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const stdSimplex1Vertex1) ≫
              sqH) := by
        rw [heq, ← SSet.yonedaEquiv_comp]; rfl
      exact edgeIsEquivalence_of_edge_eq_baseChange heq2 h
    have hright := edgeIsEquivalence_of_square_three_sides sqH hleft htop hbot
    have hreq : SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[1] : SSet.{u})) ≫
          sqH) = (pullback.snd _ p).app (op ⦋1⦌) (r₁.app (op ⦋1⦌) e) := by
      dsimp only [sqH]
      have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) =
          SSet.yonedaEquiv.symm e ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
        rfl
      have hc := congrArg (· ≫ H₁ ≫ pullback.snd _ p) hcomp
      have hc' : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e) ≫
          H₁ ≫ pullback.snd _ p =
          SSet.yonedaEquiv.symm e ≫ r₁ ≫ pullback.snd _ p := by
        calc _ = (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm e)) ≫
              H₁ ≫ pullback.snd _ p := by simp only [Category.assoc]
          _ = (SSet.yonedaEquiv.symm e ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁)) ≫
              H₁ ≫ pullback.snd _ p := hc
          _ = SSet.yonedaEquiv.symm e ≫
              (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) ≫ H₁) ≫
              pullback.snd _ p := by simp only [Category.assoc]
          _ = SSet.yonedaEquiv.symm e ≫ r₁ ≫ pullback.snd _ p := by
              rw [hH₁_one, Category.assoc r₁, pullback.lift_snd]
      rw [hc', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    exact edgeIsEquivalence_of_edge_eq_baseChange hreq hright
  -- Restrict `H₁` to `Δ[1] ⊗ E_v1` to obtain `H_v1 : Δ[1] ⊗ E_v1 ⟶ E_v1` from `𝟙 E_v1` to `ι₁ ≫ r₁`.
  have hHv1_cond : SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ E_v1) ≫
      (equivalenceIntervalOneInclusion.{u} ≫ f) =
      (((Δ[1] : SSet.{u}) ◁ ι₁) ≫ H₁_snd) ≫ p := by
    rw [Category.assoc, ← hH₁_cond, ← Category.assoc]
    have hfst : ((Δ[1] : SSet.{u}) ◁ ι₁) ≫ H₁_fst =
        SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ E_v1) ≫
          SSet.stdSimplex.δ (0 : Fin 2) := by
      dsimp only [H₁_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, y⟩
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      have hy1 : (pullback.fst _ p).app U (ι₁.app U y) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) := by
        change (ι₁ ≫ pullback.fst _ p).app U y = _
        rw [pullback.lift_fst]
        change (SSet.stdSimplex.δ (0 : Fin 2)).app U ((pullback.fst _ p).app U y) = _
        congr 1
        apply SSet.stdSimplex.ext; intro j; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change max ((SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U (ι₁.app U y))).toOrderHom i)
        ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 1
      rw [hy1]
      change max (1 : Fin 2) _ = 1
      exact max_eq_left (Fin.le_last _)
    rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ ι₁), hfst, Category.assoc,
      Category.assoc (SSet.stdSimplex.isTerminalObj₀.from _),
      ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)),
      ← equivalenceIntervalOneInclusion_eq_stdDelta1]
  let H_v1 : (Δ[1] : SSet.{u}) ⊗ E_v1 ⟶ E_v1 :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (((Δ[1] : SSet.{u}) ◁ ι₁) ≫ H₁_snd) hHv1_cond
  have hHv1_zero : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E_v1) ≫ H_v1 =
      𝟙 E_v1 := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E_v1) ≫
          ((Δ[1] : SSet.{u}) ◁ ι₁) =
          ι₁ ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [← Category.assoc, hcomp, Category.assoc]
      have h := congrArg (· ≫ pullback.snd _ p) hH₁_zero
      rw [Category.assoc, pullback.lift_snd, Category.id_comp] at h
      rw [h, pullback.lift_snd]
  have hHv1_one : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E_v1) ≫ H_v1 =
      ι₁ ≫ r₁ := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
      have hcomp : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E_v1) ≫
          ((Δ[1] : SSet.{u}) ◁ ι₁) =
          ι₁ ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [← Category.assoc, hcomp, Category.assoc]
  have hHv1_mark : ∀ y : E_v1 _⦋0⦌, W_v1.marked (H_v1.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        E_v1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
        ((Δ[1] : SSet.{u}) ⊗ E_v1).obj (op ⦋1⦌))) := by
    intro y
    have h := hH₁_mark (ι₁.app (op ⦋0⦌) y)
    have heq : (pullback.snd _ p).app (op ⦋1⦌)
        (H₁.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E₁.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ι₁.app (op ⦋0⦌) y)) :
            ((Δ[1] : SSet.{u}) ⊗ E₁).obj (op ⦋1⦌))) =
        (pullback.snd _ p).app (op ⦋1⦌)
          (H_v1.app (op ⦋1⦌)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              E_v1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
              ((Δ[1] : SSet.{u}) ⊗ E_v1).obj (op ⦋1⦌))) := by
      change (H₁ ≫ pullback.snd _ p).app (op ⦋1⦌) _ = (H_v1 ≫ pullback.snd _ p).app (op ⦋1⦌) _
      rw [pullback.lift_snd, pullback.lift_snd]
      change H₁_snd.app (op ⦋1⦌) _ = H₁_snd.app (op ⦋1⦌) _
      congr 1
      apply Prod.ext
      · rfl
      · exact (ConcreteCategory.congr_hom (ι₁.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) y).symm
    exact edgeIsEquivalence_of_edge_eq_baseChange heq h
  -- Step 2: By `isWLocalizationEquivalence_of_markedHomotopyEquiv`, `ι₁` is an `IsWLocalizationEquivalence`.
  have hι₁_loc : IsWLocalizationEquivalence W_v1 W₁ ι₁ hι₁_m :=
    (isWLocalizationEquivalence_of_markedHomotopyEquiv ι₁ r₁ hι₁_m hr₁_m
      H_v1 hHv1_zero hHv1_one hHv1_mark H₁ hH₁_zero hH₁_one hH₁_mark).1
  -- Step 3: `ι₁ ≫ j₁ : E_v1 ⟶ E_J` is the pullback of the bicategorical equivalence
  -- `equivalenceIntervalOneInclusion : Δ[0] ⟶ J` along the `QCatIsofibration` `p`, hence a
  -- bicategorical equivalence!
  have hp_iso : QCatIsofibration p := qcatIsofibration_functorQCatRestriction v L
  have : SSet.InnerFibration (pullback.fst (equivalenceIntervalOneInclusion.{u} ≫ f) p) :=
    (qcatIsofibration_pullback_fst _ p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst f p) :=
    (qcatIsofibration_pullback_fst f p hp_iso).innerFibration
  have : SSet.Quasicategory E_v1 :=
    SSet.quasicategory_of_innerFibration (pullback.fst (equivalenceIntervalOneInclusion.{u} ≫ f) p)
  have : SSet.Quasicategory E_J :=
    SSet.quasicategory_of_innerFibration (pullback.fst f p)
  have hcomp_eq_raw := isBicategoricalEquivalence_pullback_left_of_isofibration
    (IsPullback.of_hasPullback (equivalenceIntervalOneInclusion.{u} ≫ f) p)
    (IsPullback.of_hasPullback f p) hp_iso equivalenceIntervalOneInclusion.{u} rfl
    equivalenceIntervalOneInclusion_isBicategoricalEquivalence.{u}
  have hlift_eq : (IsPullback.of_hasPullback f p).lift
      (pullback.fst (equivalenceIntervalOneInclusion.{u} ≫ f) p ≫
        equivalenceIntervalOneInclusion.{u})
      (pullback.snd (equivalenceIntervalOneInclusion.{u} ≫ f) p)
      (by rw [Category.assoc]; exact pullback.condition) = ι₁ ≫ j₁ := by
    apply pullback.hom_ext
    · rw [(IsPullback.of_hasPullback f p).lift_fst,
        Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, ← equivalenceIntervalOneInclusion_eq_stdDelta1]
    · rw [(IsPullback.of_hasPullback f p).lift_snd,
        Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hcomp_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (ι₁ ≫ j₁) :
        (⟨E_v1, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩) := by
    rw [← hlift_eq]; exact hcomp_eq_raw
  -- Step 4: Conclude `IsWLocalizationEquivalence W₁ W_J j₁` by 2-of-3 on `ι₁ ≫ j₁`!
  have hWJ_all : ∀ e : E_J _⦋1⦌, W_J.marked e → EdgeIsEquivalence (SSet.Edge.mk' e) :=
    fun e he ↦ edgeIsEquivalence_pullback_functorRestriction
      (X := ⟨J, inferInstance⟩) v f e
      (edgeIsEquivalence_nerve_equivInterval (SSet.Edge.mk' _)) he
  have hWv1_all : ∀ e : E_v1 _⦋1⦌, W_v1.marked e → EdgeIsEquivalence (SSet.Edge.mk' e) := by
    intro e he
    have h0 : EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.fst (equivalenceIntervalOneInclusion.{u} ≫ f) p).app (op ⦋1⦌) e)) := by
      have : (pullback.fst (equivalenceIntervalOneInclusion.{u} ≫ f) p).app (op ⦋1⦌) e =
          (SSet.Edge.id (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).edge := by
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      exact edgeIsEquivalence_of_edge_eq_baseChange this.symm
        (edgeIsEquivalence_id_local (SSet.stdSimplex.const 0 0 (op ⦋0⦌)))
    exact edgeIsEquivalence_pullback_functorRestriction
      (X := ⟨(Δ[0] : SSet.{u}), inferInstance⟩) v (equivalenceIntervalOneInclusion.{u} ≫ f) e h0 he
  dsimp only
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have hcomp_W : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (ι₁ ≫ j₁) (fun e he ↦ hj₁_m _ (hι₁_m e he)) Q) := by
    let isoJ := relativeInternalHomQCatIsoOfAllEquiv (X := ⟨E_J, inferInstance⟩) W_J hWJ_all Q
    let isov1 := relativeInternalHomQCatIsoOfAllEquiv (X := ⟨E_v1, inferInstance⟩) W_v1 hWv1_all Q
    have hsq : relativeInternalHomPrecompQCatOfMarking (ι₁ ≫ j₁)
          (fun e he ↦ hj₁_m _ (hι₁_m e he)) Q ≫ isov1.hom =
        isoJ.hom ≫ (ObjectProperty.homMk (internalHomPrecomp (ι₁ ≫ j₁) Q.obj) :
          internalHomQCat E_J Q.obj inferInstance ⟶ internalHomQCat E_v1 Q.obj inferInstance) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact relativeInternalHomPrecompOfMarking_comp_ι (ι₁ ≫ j₁)
        (fun e he ↦ hj₁_m _ (hι₁_m e he)) Q
    have hraw : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp (ι₁ ≫ j₁) Q.obj) :
          internalHomQCat E_J Q.obj inferInstance ⟶ internalHomQCat E_v1 Q.obj inferInstance) :=
      internalHomPrecomp_isBicategoricalEquivalence hcomp_eq Q
    have h1 := (isBicategoricalEquivalence_of_qcatIso isoJ).comp hraw
    rw [← hsq] at h1
    exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_qcatIso isov1) h1
  have hfac : relativeInternalHomPrecompQCatOfMarking j₁ hj₁_m Q ≫
      relativeInternalHomPrecompQCatOfMarking ι₁ hι₁_m Q =
      relativeInternalHomPrecompQCatOfMarking (ι₁ ≫ j₁) (fun e he ↦ hj₁_m _ (hι₁_m e he)) Q :=
    (relativeInternalHomPrecompQCatOfMarking_comp ι₁ hι₁_m j₁ hj₁_m Q).symm
  rw [← hfac] at hcomp_W
  exact IsBicategoricalEquivalence.of_comp_right (hι₁_loc Q) hcomp_W

lemma functorRestriction_pullback_equivIntervalInclusion_invertsMarkedEdges
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    (f : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj) :
    let p := internalHomPrecomp v L.obj
    let E₁ := pullback (equivalenceIntervalInclusion.{u} ≫ f) p
    let E_J := pullback f p
    let j₁ : E₁ ⟶ E_J :=
      pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    let W₁ : EdgeMarking E₁ :=
      pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
    InvertsMarkedEdges W₁ j₁ := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  dsimp only
  intro e he
  let p := internalHomPrecomp v L.obj
  let j₁ : pullback (equivalenceIntervalInclusion.{u} ≫ f) p ⟶ pullback f p :=
    pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  have hEJ : EdgeIsEquivalence (SSet.Edge.mk' (j₁.app (op ⦋1⦌) e)) :=
    edgeIsEquivalence_pullback_functorRestriction
      (X := ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) v f (j₁.app (op ⦋1⦌) e)
      (edgeIsEquivalence_nerve_equivInterval (SSet.Edge.mk' _)) (by
        change EdgeIsEquivalence (SSet.Edge.mk' ((j₁ ≫ pullback.snd f p).app (op ⦋1⦌) e))
        rw [pullback.lift_snd]; exact he)
  have h1 : (pullback f p).δ 1 (j₁.app (op ⦋1⦌) e) =
      j₁.app (op ⦋0⦌) ((pullback (equivalenceIntervalInclusion.{u} ≫ f) p).δ 1 e) :=
    (ConcreteCategory.congr_hom (j₁.naturality (SimplexCategory.δ 1).op) e).symm
  have h0 : (pullback f p).δ 0 (j₁.app (op ⦋1⦌) e) =
      j₁.app (op ⦋0⦌) ((pullback (equivalenceIntervalInclusion.{u} ≫ f) p).δ 0 e) :=
    (ConcreteCategory.congr_hom (j₁.naturality (SimplexCategory.δ 0).op) e).symm
  have hcast : SSet.Edge.castEndpoints h1.symm h0.symm (SSet.Edge.mk' (j₁.app (op ⦋1⦌) e)) =
      (SSet.Edge.mk' e).map j₁ := by
    apply SSet.Edge.ext; simp [SSet.Edge.castEndpoints_edge]
  rw [← hcast]
  exact EdgeIsEquivalence.castEndpoints hEJ h1.symm h0.symm

set_option maxHeartbeats 400000 in
/-- Version of `functorRestriction_pullback_equivIntervalInclusion_isWLocalizationEquivalence`
stated directly with domain `internalHomQCat E_J Q.obj` (using `relativeInternalHom W_J Q.obj = ⊤`). -/
theorem functorRestriction_pullback_equivIntervalInclusion_isBicategoricalEquivalence
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    (f : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
    have : SSet.InnerFibration (pullback.fst f (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst f (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.Quasicategory (pullback f (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst f (internalHomPrecomp v L.obj))
    let p := internalHomPrecomp v L.obj
    let E₁ := pullback (equivalenceIntervalInclusion.{u} ≫ f) p
    let E_J := pullback f p
    let j₁ : E₁ ⟶ E_J :=
      pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    let W₁ : EdgeMarking E₁ :=
      pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W₁ j₁ Q.obj
          (functorRestriction_pullback_equivIntervalInclusion_invertsMarkedEdges v L f)) :
        internalHomQCat E_J Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W₁)) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  have : SSet.InnerFibration (pullback.fst f (internalHomPrecomp v L.obj)) :=
    (qcatIsofibration_pullback_fst f (internalHomPrecomp v L.obj)
      (qcatIsofibration_functorQCatRestriction v L)).innerFibration
  have : SSet.Quasicategory (pullback f (internalHomPrecomp v L.obj)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst f (internalHomPrecomp v L.obj))
  let p := internalHomPrecomp v L.obj
  let E₁ := pullback (equivalenceIntervalInclusion.{u} ≫ f) p
  let E_J := pullback f p
  let j₁ : E₁ ⟶ E_J :=
    pullback.lift (pullback.fst _ p ≫ equivalenceIntervalInclusion.{u}) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let W₁ : EdgeMarking E₁ :=
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd _ p)
  let W_J : EdgeMarking E_J :=
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd f p)
  have hWJ_all : ∀ e : E_J _⦋1⦌, W_J.marked e → EdgeIsEquivalence (SSet.Edge.mk' e) :=
    fun e he ↦ edgeIsEquivalence_pullback_functorRestriction
      (X := ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) v f e
      (edgeIsEquivalence_nerve_equivInterval (SSet.Edge.mk' _)) he
  let isoJ := relativeInternalHomQCatIsoOfAllEquiv (X := ⟨E_J, inferInstance⟩) W_J hWJ_all Q
  have hloc := functorRestriction_pullback_equivIntervalInclusion_isWLocalizationEquivalence v L f Q
  have hj₁_m : ∀ e : E₁ _⦋1⦌, W₁.marked e → W_J.marked (j₁.app (op ⦋1⦌) e) := fun e he ↦ by
    change EdgeIsEquivalence (SSet.Edge.mk' ((j₁ ≫ pullback.snd f p).app (op ⦋1⦌) e))
    rw [pullback.lift_snd]; exact he
  have hinv : InvertsMarkedEdges W₁ j₁ :=
    functorRestriction_pullback_equivIntervalInclusion_invertsMarkedEdges v L f
  have heq : isoJ.inv ≫ relativeInternalHomPrecompQCatOfMarking j₁ hj₁_m Q =
      ObjectProperty.homMk (internalHomPrecompToRelative W₁ j₁ Q.obj hinv) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    let finv : (ihom E_J).obj Q.obj ⟶ (relativeInternalHom W_J Q.obj : SSet.{u}) := isoJ.inv.hom
    change (finv ≫ relativeInternalHomPrecompOfMarking j₁ hj₁_m Q) ≫
        (relativeInternalHom W₁ Q.obj).ι =
      internalHomPrecompToRelative W₁ j₁ Q.obj hinv ≫ (relativeInternalHom W₁ Q.obj).ι
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      internalHomPrecompToRelative_comp_inclusion]
    have hfinv : finv ≫ (relativeInternalHom W_J Q.obj).ι = 𝟙 _ :=
      congrArg (·.hom) isoJ.inv_hom_id
    rw [← Category.assoc, hfinv, Category.id_comp]
  dsimp only
  rw [← heq]
  exact (isBicategoricalEquivalence_of_qcatIso isoJ.symm).comp hloc

end MarkedHomotopyEquivAndFunctorRestrictionPullback

/-! ## Section 2: General `pStarProdProj` Reduction & Unconditional Functor-Restriction Presentation Pullback -/

section GeneralPStarProdAndFunctorRestrictionPresentationPullback

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

/-- Generalization of `pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence`
dropping `[LeftFibration p]`: for ANY morphism `p : E ⟶ B` and quasicategory `Q`,
`SSet.InnerFibration (pStarProdProj p Q.obj)` follows whenever pulling back every inner horn
`Λ[n, k] ↪ Δ[n]` along every simplex pullback `pullback.fst g p : pullback g p ⟶ Δ[n]`
induces a bicategorical equivalence on `Fun(-, Q)`. -/
theorem pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence_general
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.QCat.{u})
    (hhorn : ∀ (n : ℕ) (k : Fin (n + 1)) (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{u}) ⟶ B),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst g p)) Q.obj) :
          internalHomQCat (pullback g p) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst g p)) Q.obj inferInstance)) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  refine ⟨fun {X Y} m hm ↦ ?_⟩
  cases hm with
  | @intro n k hk0 hkn =>
  constructor
  intro f g sq
  let E' := pullback g p
  let q : E' ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p
  have : Mono (pullback.snd (SSet.horn (n + 2) k).ι q) := inferInstance
  let isoPB : pullback ((SSet.horn (n + 2) k).ι ≫ g) p ≅ pullback (SSet.horn (n + 2) k).ι q :=
    { hom := pullback.lift (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp [q])
      inv := pullback.lift (pullback.fst _ q) (pullback.snd _ q ≫ pullback.snd g p)
        (by rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [q, pullback.condition]
          · simp [q] }
  let fHat : pullback (SSet.horn (n + 2) k).ι q ⟶ Q.obj :=
    isoPB.inv ≫ pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g) ⟨f, sq.w⟩
  have hf_iso : QCatIsofibration
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    qcatIsofibration_functorQCatRestriction (pullback.snd (SSet.horn (n + 2) k).ι q) Q
  have hf_eq := hhorn (n + 2) k hk0 hkn g
  have hsurj := surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) hf_iso hf_eq
  obtain ⟨v, hv⟩ := hsurj (SSet.unitHomEquiv _ (MonoidalClosed.curry' fHat))
  let lHat : E' ⟶ Q.obj := internalHomVertexMap E' Q.obj v
  have hlHat_ext : pullback.snd (SSet.horn (n + 2) k).ι q ≫ lHat = fHat := by
    rw [← internalHomVertexMap_precomp (pullback.snd (SSet.horn (n + 2) k).ι q) v]
    change internalHomVertexMap _ Q.obj
      ((internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj).app (op ⦋0⦌) v) = fHat
    rw [hv, internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  refine ⟨⟨{
    l := lOver.1
    fac_left := by
      have hsub : (⟨(SSet.horn (n + 2) k).ι ≫ lOver.1,
          by rw [Category.assoc, lOver.2]⟩ :
          { h : (Λ[n + 2, k] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) k).ι ≫ g }) = ⟨f, sq.w⟩ := by
        apply (pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g)).injective
        rw [pStarProdEquiv_natural p Q.obj (SSet.horn (n + 2) k).ι rfl lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        have hcomp : pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
            (by rw [Category.assoc]; exact pullback.condition) =
            isoPB.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι q := by
          apply pullback.hom_ext <;> simp [isoPB]
        rw [hcomp, Category.assoc, hlHat_ext]
        simp [fHat]
      exact congrArg Subtype.val hsub
    fac_right := lOver.2
  }⟩⟩

/-- Inner-anodyne base change along any functor restriction `internalHomPrecomp v L.obj`,
reduced directly to simplex inner-horn pullbacks along `internalHomPrecomp v L.obj`. -/
theorem functorRestriction_pullback_innerAnodyne_isBicategoricalEquivalence_of_simplex_horn
    {K₀ K₁ A : SSet.{u}} (v : K₀ ⟶ K₁) (L : SSet.QCat.{u})
    {i : A ⟶ (ihom K₀).obj L.obj} (hi : SSet.innerAnodyneExtensions i)
    (Q : SSet.QCat.{u})
    (hhorn : ∀ (n : ℕ) (k : Fin (n + 1)) (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{u}) ⟶ (ihom K₀).obj L.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v L.obj))) Q.obj) :
          internalHomQCat (pullback g (internalHomPrecomp v L.obj)) Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v L.obj)))
              Q.obj inferInstance)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd i (internalHomPrecomp v L.obj)) Q.obj) :
        internalHomQCat ((ihom K₁).obj L.obj) Q.obj inferInstance ⟶
          internalHomQCat (pullback i (internalHomPrecomp v L.obj)) Q.obj inferInstance) :=
  innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence_of_innerFibration
    (internalHomPrecomp v L.obj) hi Q
    (pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence_general
      (internalHomPrecomp v L.obj) Q hhorn)

/-- Any `g : A ⟶ B` whose composition with a monomorphism `ι : B ⟶ C` is a `QCatIsofibration`
is itself a `QCatIsofibration`. -/
private lemma qcatIsofibration_of_comp_mono {A B C : SSet.{u}}
    (g : A ⟶ B) (ι : B ⟶ C) [Mono ι] (hcomp : QCatIsofibration (g ≫ ι)) :
    QCatIsofibration g where
  innerFibration := ⟨fun {X Y} m hm ↦ by
    constructor; intro f h sq
    have hlift : HasLiftingProperty m (g ≫ ι) := hcomp.innerFibration.mem m hm
    have sq' : CommSq f m (g ≫ ι) (h ≫ ι) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨{
      l := sq'.lift
      fac_left := sq'.fac_left
      fac_right := (cancel_mono ι).1 (by rw [Category.assoc, sq'.fac_right]) }⟩⟩⟩
  liftEquivInterval := by
    constructor; intro f h sq
    have hlift : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (g ≫ ι) :=
      hcomp.liftEquivInterval
    have sq' : CommSq f equivalenceIntervalZeroInclusion.{u} (g ≫ ι) (h ≫ ι) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨{
      l := sq'.lift
      fac_left := sq'.fac_left
      fac_right := (cancel_mono ι).1 (by rw [Category.assoc, sq'.fac_right]) }⟩⟩

private lemma edgeIsEquivalence_of_edge_eq_any {X : SSet.{u}}
    {a b c d : X _⦋0⦌} {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) : EdgeIsEquivalence e₂ := by
  have h1 : c = a := by rw [← e₂.src_eq, ← h, e₁.src_eq]
  have h0 : d = b := by rw [← e₂.tgt_eq, ← h, e₁.tgt_eq]
  have hcast : SSet.Edge.castEndpoints h1 h0 e₁ = e₂ := by
    apply SSet.Edge.ext; simp [SSet.Edge.castEndpoints_edge, h]
  rw [← hcast]
  exact EdgeIsEquivalence.castEndpoints he h1 h0

/-- The pulled-back inclusion `E_X ⟶ E_P` of an equivalence-forcing presentation inverts all
edges in `W_EX` (edges projecting to `WX`-marked edges in `X` and equivalences in `Fun(K₁, L)`). -/
lemma functorRestriction_presentation_pullback_invertsMarkedEdges
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X : SSet.QCat.{u}} (WX : EdgeMarking X.obj)
    {ι : Type u} (w : ι → ((Δ[1] : SSet.{u}) ⟶ X.obj))
    (hw_gen : ∀ (e : X.obj _⦋1⦌), WX.marked e →
      EdgeIsEquivalence (SSet.Edge.mk' e) ∨
        ∃ a : ι, (w a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e)
    (fP : pushout
      (Sigma.desc w : (∐ fun _ : ι ↦ (Δ[1] : SSet.{u})) ⟶ X.obj)
      (Sigma.desc (fun a : ι ↦ equivalenceIntervalInclusion.{u} ≫
        Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a)) ⟶
      (ihom K₀).obj L.obj) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
    let p := internalHomPrecomp v L.obj
    let P := pushout
      (Sigma.desc w : (∐ fun _ : ι ↦ (Δ[1] : SSet.{u})) ⟶ X.obj)
      (Sigma.desc (fun a : ι ↦ equivalenceIntervalInclusion.{u} ≫
        Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a))
    let iX : X.obj ⟶ P := pushout.inl _ _
    let E_P := pullback fP p
    let E_X := pullback (iX ≫ fP) p
    let pull_X : E_X ⟶ E_P :=
      pullback.lift (pullback.fst _ p ≫ iX) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    let W_EX : EdgeMarking E_X :=
      { marked e := WX.marked ((pullback.fst _ p).app (op ⦋1⦌) e) ∧
          EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd _ p).app (op ⦋1⦌) e))
        id_marked x := ⟨by
          have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.fst _ p))
          change WX.marked ((SSet.Edge.id x).map (pullback.fst _ p)).edge
          rw [h]; exact WX.id_marked _, by
          have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.snd _ p))
          change EdgeIsEquivalence (SSet.Edge.mk' ((SSet.Edge.id x).map (pullback.snd _ p)).edge)
          rw [h]; exact edgeIsEquivalence_id_local _⟩ }
    InvertsMarkedEdges W_EX pull_X := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  dsimp only
  intro e ⟨heX, heL⟩
  let p := internalHomPrecomp v L.obj
  let P := pushout
    (Sigma.desc w : (∐ fun _ : ι ↦ (Δ[1] : SSet.{u})) ⟶ X.obj)
    (Sigma.desc (fun a : ι ↦ equivalenceIntervalInclusion.{u} ≫
      Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a))
  let iX : X.obj ⟶ P := pushout.inl _ _
  let E_P := pullback fP p
  let E_X := pullback (iX ≫ fP) p
  let pull_X : E_X ⟶ E_P :=
    pullback.lift (pullback.fst _ p ≫ iX) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  rcases hw_gen _ heX with heX_eq | ⟨a, ha⟩
  · have hEX_eq : EdgeIsEquivalence (SSet.Edge.mk' e) :=
      edgeIsEquivalence_pullback_functorRestriction v (iX ≫ fP) e heX_eq heL
    exact hEX_eq.map pull_X
  · let iJ : (∐ fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) ⟶ P :=
      pushout.inr _ _
    let fJ_a : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj :=
      Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a ≫ iJ ≫ fP
    have hcomm : (w a ≫ iX) ≫ fP = equivalenceIntervalInclusion.{u} ≫ fJ_a := by
      dsimp only [fJ_a, iX, iJ]
      have h1 : Sigma.ι (fun _ : ι ↦ (Δ[1] : SSet.{u})) a ≫ Sigma.desc w = w a :=
        Sigma.ι_comp_desc w a
      have h2 : Sigma.ι (fun _ : ι ↦ (Δ[1] : SSet.{u})) a ≫
          Sigma.desc (fun b : ι ↦ equivalenceIntervalInclusion.{u} ≫
            Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) b) =
          equivalenceIntervalInclusion.{u} ≫
            Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a :=
        Sigma.ι_comp_desc _ a
      rw [← h1, Category.assoc, Category.assoc, pushout.condition_assoc, ← Category.assoc,
        h2, Category.assoc]
    let mapJ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ P :=
      Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a ≫ iJ
    let eJ_map : (Δ[1] : SSet.{u}) ⟶ pullback fJ_a p :=
      pullback.lift equivalenceIntervalInclusion.{u}
        (SSet.yonedaEquiv.symm ((pullback.snd _ p).app (op ⦋1⦌) e)) (by
          rw [← hcomm]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply]
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := iX ≫ fP) (g := p)) (op ⦋1⦌)) e
          change fP.app (op ⦋1⦌) (iX.app (op ⦋1⦌)
              ((w a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = _
          rw [ha]; exact hcond)
    let e_J : pullback fJ_a p _⦋1⦌ := SSet.yonedaEquiv eJ_map
    have hEJ_eq : EdgeIsEquivalence (SSet.Edge.mk' e_J) :=
      edgeIsEquivalence_pullback_functorRestriction
        (X := ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) v fJ_a e_J
        (edgeIsEquivalence_nerve_equivInterval (SSet.Edge.mk' _)) (by
          change EdgeIsEquivalence (SSet.Edge.mk'
            (SSet.yonedaEquiv (eJ_map ≫ pullback.snd fJ_a p)))
          rw [pullback.lift_snd, Equiv.apply_symm_apply]; exact heL)
    let toEP : pullback fJ_a p ⟶ E_P :=
      pullback.lift (pullback.fst _ p ≫ mapJ) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    have heq_edge : (toEP.app (op ⦋1⦌) e_J) = pull_X.app (op ⦋1⦌) e := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have h1 : Sigma.ι (fun _ : ι ↦ (Δ[1] : SSet.{u})) a ≫ Sigma.desc w = w a :=
          Sigma.ι_comp_desc w a
        have h2 : Sigma.ι (fun _ : ι ↦ (Δ[1] : SSet.{u})) a ≫
            Sigma.desc (fun b : ι ↦ equivalenceIntervalInclusion.{u} ≫
              Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) b) =
            equivalenceIntervalInclusion.{u} ≫
              Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a :=
          Sigma.ι_comp_desc _ a
        have hcommP : equivalenceIntervalInclusion.{u} ≫ mapJ = w a ≫ iX := by
          dsimp only [mapJ, iX, iJ]
          rw [← Category.assoc, ← h2, Category.assoc, ← pushout.condition, ← Category.assoc, h1]
        rw [← SSet.yonedaEquiv_comp, hcommP, SSet.yonedaEquiv_comp]
        change iX.app (op ⦋1⦌) ((w a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          (pull_X ≫ pullback.fst fP p).app (op ⦋1⦌) e
        rw [pullback.lift_fst, ha]; rfl
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change _ = (pull_X ≫ pullback.snd fP p).app (op ⦋1⦌) e
        rw [pullback.lift_snd]
    exact edgeIsEquivalence_of_edge_eq_any (e₁ := (SSet.Edge.mk' e_J).map toEP)
      heq_edge (hEJ_eq.map toEP)

set_option maxHeartbeats 800000 in
/-- **Unconditional Stage 1 pullback of any equivalence-forcing presentation along any functor
restriction `p = internalHomPrecomp v L.obj`**:
given a quasicategory `X` with edge marking `WX`, an indexed family of arrows `w : ι → (Δ[1] ⟶ X)`
generating all non-equivalence edges of `WX`, the equivalence-forcing pushout
`P = X ⊔_{∐ Δ[1]} (∐ J)`, and any map `fP : P ⟶ Fun(K₀, L)`, pulling back `inl : X ⟶ P` along
`p = internalHomPrecomp v L.obj` induces a bicategorical equivalence
`Fun(E_P, Q) ⟶ Fun_{W_EX}(E_X, Q)` for every quasicategory `Q`! -/
theorem functorRestriction_presentation_pullback_isBicategoricalEquivalence
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X : SSet.QCat.{u}} (WX : EdgeMarking X.obj)
    {ι : Type u} (w : ι → ((Δ[1] : SSet.{u}) ⟶ X.obj))
    (hw_mem : ∀ (a : ι) (e : (Δ[1] : SSet.{u}) _⦋1⦌), WX.marked ((w a).app (op ⦋1⦌) e))
    (hw_gen : ∀ (e : X.obj _⦋1⦌), WX.marked e →
      EdgeIsEquivalence (SSet.Edge.mk' e) ∨
        ∃ a : ι, (w a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e)
    (fP : pushout
      (Sigma.desc w : (∐ fun _ : ι ↦ (Δ[1] : SSet.{u})) ⟶ X.obj)
      (Sigma.desc (fun a : ι ↦ equivalenceIntervalInclusion.{u} ≫
        Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a)) ⟶
      (ihom K₀).obj L.obj)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
    let p := internalHomPrecomp v L.obj
    let P := pushout
      (Sigma.desc w : (∐ fun _ : ι ↦ (Δ[1] : SSet.{u})) ⟶ X.obj)
      (Sigma.desc (fun a : ι ↦ equivalenceIntervalInclusion.{u} ≫
        Sigma.ι (fun _ : ι ↦ CategoryTheory.nerve EquivalenceInterval.{u}) a))
    let iX : X.obj ⟶ P := pushout.inl _ _
    let E_P := pullback fP p
    let E_X := pullback (iX ≫ fP) p
    let pull_X : E_X ⟶ E_P :=
      pullback.lift (pullback.fst _ p ≫ iX) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition)
    let W_EX : EdgeMarking E_X :=
      { marked e := WX.marked ((pullback.fst _ p).app (op ⦋1⦌) e) ∧
          EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd _ p).app (op ⦋1⦌) e))
        id_marked x := ⟨by
          have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.fst _ p))
          change WX.marked ((SSet.Edge.id x).map (pullback.fst _ p)).edge
          rw [h]; exact WX.id_marked _, by
          have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.snd _ p))
          change EdgeIsEquivalence (SSet.Edge.mk' ((SSet.Edge.id x).map (pullback.snd _ p)).edge)
          rw [h]; exact edgeIsEquivalence_id_local _⟩ }
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W_EX pull_X Q.obj
          (functorRestriction_presentation_pullback_invertsMarkedEdges v L WX w hw_gen fP)) :
        internalHomQCat E_P Q.obj inferInstance ⟶
          relativeInternalHomQCat W_EX Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_EX)) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  dsimp only
  let p := internalHomPrecomp v L.obj
  let Fam1 : ι → SSet.{u} := fun _ ↦ (Δ[1] : SSet.{u})
  let FamJ : ι → SSet.{u} := fun _ ↦ CategoryTheory.nerve EquivalenceInterval.{u}
  let wTot : (∐ Fam1) ⟶ X.obj := Sigma.desc w
  let inclTot : (∐ Fam1) ⟶ (∐ FamJ) :=
    Sigma.desc fun a ↦ equivalenceIntervalInclusion.{u} ≫ Sigma.ι FamJ a
  let P := pushout wTot inclTot
  let iX : X.obj ⟶ P := pushout.inl wTot inclTot
  let iJ : (∐ FamJ) ⟶ P := pushout.inr wTot inclTot
  let i1 : (∐ Fam1) ⟶ P := wTot ≫ iX
  let E_P := pullback fP p
  let p_P : E_P ⟶ P := pullback.fst fP p
  let E_X := pullback (iX ≫ fP) p
  let p_X : E_X ⟶ X.obj := pullback.fst (iX ≫ fP) p
  let pull_X : E_X ⟶ E_P :=
    pullback.lift (p_X ≫ iX) (pullback.snd (iX ≫ fP) p)
      (by rw [Category.assoc]; exact pullback.condition)
  let W_EX : EdgeMarking E_X :=
    { marked e := WX.marked (p_X.app (op ⦋1⦌) e) ∧
        EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd (iX ≫ fP) p).app (op ⦋1⦌) e))
      id_marked x := ⟨by
        have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x p_X)
        change WX.marked ((SSet.Edge.id x).map p_X).edge
        rw [h]; exact WX.id_marked _, by
        have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.snd (iX ≫ fP) p))
        change EdgeIsEquivalence (SSet.Edge.mk' ((SSet.Edge.id x).map (pullback.snd (iX ≫ fP) p)).edge)
        rw [h]; exact edgeIsEquivalence_id_local _⟩ }
  -- Pullback `E_X` is also the pullback of `iX : X ⟶ P` along `p_P : E_P ⟶ P`.
  let fJ : ι → (CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj) :=
    fun a ↦ Sigma.ι FamJ a ≫ iJ ≫ fP
  let f1 : ι → ((Δ[1] : SSet.{u}) ⟶ (ihom K₀).obj L.obj) :=
    fun a ↦ equivalenceIntervalInclusion.{u} ≫ fJ a
  have hf1_eq_X : ∀ a, f1 a = w a ≫ iX ≫ fP := fun a ↦ by
    dsimp only [f1, fJ, iX, iJ]
    have h1 : Sigma.ι Fam1 a ≫ wTot = w a := Sigma.ι_comp_desc w a
    have h2 : Sigma.ι Fam1 a ≫ inclTot = equivalenceIntervalInclusion.{u} ≫ Sigma.ι FamJ a :=
      Sigma.ι_comp_desc _ a
    rw [← Category.assoc, ← h2, Category.assoc, ← pushout.condition_assoc, ← Category.assoc, h1]
  let E_J : ι → SSet.{u} := fun a ↦ pullback (fJ a) p
  let E_1 : ι → SSet.{u} := fun a ↦ pullback (f1 a) p
  let W_1 : ∀ a, EdgeMarking (E_1 a) := fun a ↦
    pullbackEdgeMarking (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)) (pullback.snd (f1 a) p)
  let j1 : ∀ a, E_1 a ⟶ E_J a := fun a ↦
    pullback.lift (pullback.fst (f1 a) p ≫ equivalenceIntervalInclusion.{u})
      (pullback.snd (f1 a) p) (by rw [Category.assoc]; exact pullback.condition)
  let w1 : ∀ a, E_1 a ⟶ E_X := fun a ↦
    pullback.lift (pullback.fst (f1 a) p ≫ w a) (pullback.snd (f1 a) p)
      (by rw [Category.assoc, ← hf1_eq_X a]; exact pullback.condition)
  -- Step 1: Pullback of the equivalence-forcing pushout along `p_P : E_P ⟶ P` is a pushout.
  have hpo_base := IsPushout.of_hasPushout wTot inclTot
  have hpo_pull := isPushout_pullback p_P hpo_base (𝟙 P)
  -- Identify the four corners of `hpo_pull` with `E_1_tot`, `E_X`, `E_J_tot`, `E_P`.
  let E_J_tot := pullback (iJ ≫ fP) p
  let E_1_tot := pullback (i1 ≫ fP) p
  let pull_J : E_J_tot ⟶ E_P :=
    pullback.lift (pullback.fst _ p ≫ iJ) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let w1_tot : E_1_tot ⟶ E_X :=
    pullback.lift (pullback.fst _ p ≫ wTot) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let j1_tot : E_1_tot ⟶ E_J_tot :=
    pullback.lift (pullback.fst _ p ≫ inclTot) (pullback.snd _ p)
      (by rw [Category.assoc, ← pushout.condition_assoc]; exact pullback.condition)
  let isoTop : pullback (𝟙 P) p_P ≅ E_P :=
    { hom := pullback.snd (𝟙 P) p_P
      inv := pullback.lift p_P (𝟙 E_P) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          simpa using (pullback.condition (f := 𝟙 P) (g := p_P)).symm
        · simp
      inv_hom_id := by simp }
  let isoX : pullback (iX ≫ 𝟙 P) p_P ≅ E_X :=
    { hom := pullback.lift (pullback.fst _ p_P) (pullback.snd _ p_P ≫ pullback.snd fP p) (by
        rw [Category.assoc, ← pullback.condition (f := fP) (g := p)]
        have hc := pullback.condition (f := iX ≫ 𝟙 P) (g := p_P)
        simp only [Category.comp_id] at hc
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ fP) hc)
      inv := pullback.lift p_X pull_X (by simp [pull_X, p_P])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [p_X]
        · apply pullback.hom_ext
          · simp [pull_X, p_X]
            have hc := pullback.condition (f := iX ≫ 𝟙 P) (g := p_P)
            simpa only [Category.comp_id] using hc
          · simp [pull_X]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pull_X, p_X] }
  let isoJ : pullback (iJ ≫ 𝟙 P) p_P ≅ E_J_tot :=
    { hom := pullback.lift (pullback.fst _ p_P) (pullback.snd _ p_P ≫ pullback.snd fP p) (by
        rw [Category.assoc, ← pullback.condition (f := fP) (g := p)]
        have hc := pullback.condition (f := iJ ≫ 𝟙 P) (g := p_P)
        simp only [Category.comp_id] at hc
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ fP) hc)
      inv := pullback.lift (pullback.fst _ p) pull_J (by simp [pull_J, p_P])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [pull_J]
            have hc := pullback.condition (f := iJ ≫ 𝟙 P) (g := p_P)
            simpa only [Category.comp_id] using hc
          · simp [pull_J]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pull_J] }
  let iso1 : pullback (wTot ≫ iX ≫ 𝟙 P) p_P ≅ E_1_tot :=
    { hom := pullback.lift (pullback.fst _ p_P) (pullback.snd _ p_P ≫ pullback.snd fP p) (by
        rw [Category.assoc (pullback.snd _ p_P), ← pullback.condition (f := fP) (g := p)]
        have hc := pullback.condition (f := wTot ≫ iX ≫ 𝟙 P) (g := p_P)
        simp only [Category.comp_id] at hc
        dsimp only [i1]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ fP) hc).trans (Category.assoc _ _ _)))
      inv := pullback.lift (pullback.fst _ p) (w1_tot ≫ pull_X) (by
        rw [Category.comp_id]
        change pullback.fst (i1 ≫ fP) p ≫ wTot ≫ iX = (w1_tot ≫ pull_X) ≫ p_P
        rw [Category.assoc w1_tot, pullback.lift_fst, ← Category.assoc w1_tot, pullback.lift_fst]
        exact (Category.assoc _ _ _).symm)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, Category.id_comp, pullback.lift_snd, pullback.lift_fst,
              pullback.lift_fst_assoc, w1_tot, pull_X, p_X]
            have hc := pullback.condition (f := wTot ≫ iX ≫ 𝟙 P) (g := p_P)
            simpa only [Category.comp_id, Category.assoc] using hc
          · simp [w1_tot, pull_X]
      inv_hom_id := by apply pullback.hom_ext <;> simp [w1_tot, pull_X] }
  have hpo_E : IsPushout w1_tot j1_tot pull_X pull_J := by
    refine IsPushout.of_iso hpo_pull iso1 isoX isoJ isoTop ?_ ?_ ?_ ?_
    · apply pullback.hom_ext
      · simp [iso1, isoX, w1_tot, iX, p_P]
      · simp [iso1, isoX, w1_tot, iX, p_P]
    · apply pullback.hom_ext
      · simp [iso1, isoJ, j1_tot, iX, iJ, p_P]
      · simp [iso1, isoJ, j1_tot, iX, iJ, p_P]
    · apply pullback.hom_ext
      · simp only [isoX, isoTop, pull_X, iX, p_P, p_X, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        have hc := pullback.condition (f := iX ≫ 𝟙 P) (g := p_P)
        simpa only [Category.comp_id] using hc.symm
      · simp [isoX, isoTop, pull_X, iX, p_P]
    · apply pullback.hom_ext
      · simp only [isoJ, isoTop, pull_J, iJ, p_P, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        have hc := pullback.condition (f := iJ ≫ 𝟙 P) (g := p_P)
        simpa only [Category.comp_id] using hc.symm
      · simp [isoJ, isoTop, pull_J, iJ, p_P]
  -- Step 2: Apply `ihom (-, Q.obj)` to get a pullback square of internal homs.
  have hpb_hom_raw : IsPullback
      (internalHomPrecomp pull_J Q.obj)
      (internalHomPrecomp pull_X Q.obj)
      (internalHomPrecomp j1_tot Q.obj)
      (internalHomPrecomp w1_tot Q.obj) := by
    have hm := hpo_E.op.map (MonoidalClosed.internalHom.flip.obj Q.obj)
    simpa [internalHomPrecomp, MonoidalClosed.internalHom, Functor.flip] using hm
  -- Step 3: Identify `Fun(E_1_tot, Q) ≅ ∏_a Fun(E_1 a, Q)` and `Fun(E_J_tot, Q) ≅ ∏_a Fun(E_J a, Q)`.
  let hcof1 := isColimit_pullback_cofan p Fam1 (i1 ≫ fP)
  let hcofJ := isColimit_pullback_cofan p FamJ (iJ ≫ fP)
  have hf1_sig : ∀ a, Sigma.ι Fam1 a ≫ i1 ≫ fP = f1 a := fun a ↦ by
    rw [hf1_eq_X a]
    dsimp only [i1, wTot]
    rw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc, Category.assoc]
  let isoE1 : ∀ a, pullback (Sigma.ι Fam1 a ≫ i1 ≫ fP) p ≅ E_1 a := fun a ↦
    { hom := pullback.lift (pullback.fst _ p) (pullback.snd _ p)
        (by rw [← hf1_sig a]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ p) (pullback.snd _ p)
        (by rw [hf1_sig a]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let inj1 : ∀ a, E_1 a ⟶ E_1_tot := fun a ↦
    pullback.lift (pullback.fst (f1 a) p ≫ Sigma.ι Fam1 a) (pullback.snd (f1 a) p)
      (by rw [Category.assoc, hf1_sig a]; exact pullback.condition)
  let injJ : ∀ a, E_J a ⟶ E_J_tot := fun a ↦
    pullback.lift (pullback.fst (fJ a) p ≫ Sigma.ι FamJ a) (pullback.snd (fJ a) p)
      (by rw [Category.assoc]; exact pullback.condition)
  let inj1_raw : ∀ a, pullback (Sigma.ι Fam1 a ≫ i1 ≫ fP) p ⟶ E_1_tot := fun a ↦
    pullback.lift (pullback.fst _ p ≫ Sigma.ι Fam1 a) (pullback.snd _ p)
      ((Category.assoc _ _ _).trans pullback.condition)
  let hcof1' : IsColimit (Cofan.mk E_1_tot inj1) :=
    Cofan.IsColimit.mk _
      (fun s ↦ hcof1.desc (Cofan.mk s.pt (fun a ↦ (isoE1 a).hom ≫ s.inj a)))
      (fun s a ↦ by
        have h : inj1 a = (isoE1 a).inv ≫ inj1_raw a := by
          apply pullback.hom_ext <;> simp [isoE1, inj1, inj1_raw]
        change inj1 a ≫ hcof1.desc (Cofan.mk s.pt (fun a ↦ (isoE1 a).hom ≫ s.inj a)) = s.inj a
        rw [h]
        have hfac := hcof1.fac (Cofan.mk s.pt (fun a ↦ (isoE1 a).hom ≫ s.inj a)) ⟨a⟩
        change inj1_raw a ≫ _ = (isoE1 a).hom ≫ s.inj a at hfac
        exact (Category.assoc _ _ _).trans
          ((congrArg ((isoE1 a).inv ≫ ·) hfac).trans
            (((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ s.inj a) (isoE1 a).inv_hom_id)).trans (Category.id_comp _))))
      (fun s m hm ↦ by
        apply hcof1.hom_ext; intro ⟨a⟩
        have hfac := hcof1.fac (Cofan.mk s.pt (fun a ↦ (isoE1 a).hom ≫ s.inj a)) ⟨a⟩
        rw [hfac]
        change inj1_raw a ≫ m = (isoE1 a).hom ≫ s.inj a
        have h : inj1_raw a = (isoE1 a).hom ≫ inj1 a := by
          apply pullback.hom_ext <;> simp [isoE1, inj1, inj1_raw]
        rw [h]
        exact (Category.assoc _ _ _).trans (congrArg ((isoE1 a).hom ≫ ·) (hm a)))
  let hlim1 : IsLimit (Fan.mk ((ihom E_1_tot).obj Q.obj)
      (fun a ↦ internalHomPrecomp (inj1 a) Q.obj)) :=
    isLimit_internalHom_fan_baseChange hcof1'
  let hlimJ : IsLimit (Fan.mk ((ihom E_J_tot).obj Q.obj)
      (fun a ↦ internalHomPrecomp (injJ a) Q.obj)) :=
    isLimit_internalHom_fan_baseChange hcofJ
  let isoHom1 : (ihom E_1_tot).obj Q.obj ≅ ∏ᶜ fun a ↦ (ihom (E_1 a)).obj Q.obj :=
    IsLimit.conePointUniqueUpToIso hlim1 (limit.isLimit _)
  let isoHomJ : (ihom E_J_tot).obj Q.obj ≅ ∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj :=
    IsLimit.conePointUniqueUpToIso hlimJ (limit.isLimit _)
  have hisoHom1_π : ∀ a, isoHom1.hom ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a =
      internalHomPrecomp (inj1 a) Q.obj := fun a ↦
    IsLimit.conePointUniqueUpToIso_hom_comp hlim1 (limit.isLimit _) ⟨a⟩
  have hisoHomJ_π : ∀ a, isoHomJ.hom ≫ Limits.Pi.π (fun a ↦ (ihom (E_J a)).obj Q.obj) a =
      internalHomPrecomp (injJ a) Q.obj := fun a ↦
    IsLimit.conePointUniqueUpToIso_hom_comp hlimJ (limit.isLimit _) ⟨a⟩
  have hj1_comm : ∀ a, inj1 a ≫ j1_tot = j1 a ≫ injJ a := fun a ↦ by
    apply pullback.hom_ext
    · simp only [inj1, j1_tot, j1, injJ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      congr 1; exact Sigma.ι_comp_desc _ a
    · simp [inj1, j1_tot, j1, injJ]
  have hw1_comm : ∀ a, inj1 a ≫ w1_tot = w1 a := fun a ↦ by
    apply pullback.hom_ext
    · simp only [inj1, w1_tot, w1, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      congr 1; exact Sigma.ι_comp_desc w a
    · simp [inj1, w1_tot, w1]
  have hprod_j1 : isoHomJ.hom ≫ Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj) =
      internalHomPrecomp j1_tot Q.obj ≫ isoHom1.hom := by
    apply Limits.Pi.hom_ext; intro a
    rw [Category.assoc, Limits.Pi.map_π, Category.assoc, hisoHom1_π,
      ← Category.assoc, hisoHomJ_π, internalHomPrecomp_comp, internalHomPrecomp_comp, hj1_comm a]
  have hprod_w1 : internalHomPrecomp w1_tot Q.obj ≫ isoHom1.hom =
      Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj) := by
    apply Limits.Pi.hom_ext; intro a
    rw [Category.assoc, hisoHom1_π, Limits.Pi.lift_comp_π, internalHomPrecomp_comp, hw1_comm a]
  have hiso_sq : IsPullback isoHomJ.hom (internalHomPrecomp j1_tot Q.obj)
      (Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj)) isoHom1.hom :=
    IsPullback.of_horiz_isIso ⟨hprod_j1⟩
  have hpb_prod : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      (internalHomPrecomp pull_X Q.obj)
      (Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj))
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    simpa only [hprod_w1] using hpb_hom_raw.paste_horiz hiso_sq
  -- Step 4: Identify `relativeInternalHom W_EX Q.obj` as the pullback of
  -- `∏_a relativeInternalHom (W_1 a) Q.obj` along `Pi.lift (precomp (w1 a))`.
  have hw1_mem : ∀ (a : ι) {U : SimplexCategoryᵒᵖ}
      (s : (relativeInternalHom W_EX Q.obj : SSet.{u}).obj U),
      (((relativeInternalHom W_EX Q.obj).ι ≫ internalHomPrecomp (w1 a) Q.obj).app U s) ∈
        (relativeInternalHom (W_1 a) Q.obj).obj U := by
    intro a U ⟨s, hs⟩ i e he
    have he_marked : W_EX.marked ((w1 a).app (op ⦋1⦌) e) := by
      refine ⟨?_, ?_⟩
      · change WX.marked ((w1 a ≫ p_X).app (op ⦋1⦌) e)
        rw [pullback.lift_fst]
        exact hw_mem a _
      · change EdgeIsEquivalence (SSet.Edge.mk' ((w1 a ≫ pullback.snd (iX ≫ fP) p).app (op ⦋1⦌) e))
        rw [pullback.lift_snd]; exact he
    have hinv_e := hs i ((w1 a).app (op ⦋1⦌) e) he_marked
    have hmap_eq : ((SSet.Edge.mk' ((w1 a).app (op ⦋1⦌) e)).map (internalHomVertexMap E_X Q.obj
          (((ihom E_X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s))).edge =
        ((SSet.Edge.mk' e).map (internalHomVertexMap (E_1 a) Q.obj
          (((ihom (E_1 a)).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((internalHomPrecomp (w1 a) Q.obj).app U s)))).edge := by
      rw [← NatTrans.naturality_apply (internalHomPrecomp (w1 a) Q.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op s,
        internalHomVertexMap_precomp (w1 a)]
      rfl
    exact edgeIsEquivalence_of_edge_eq_any hmap_eq hinv_e
  let evalW : (relativeInternalHom W_EX Q.obj : SSet.{u}) ⟶
      ∏ᶜ fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u}) :=
    Limits.Pi.lift fun a ↦ SSet.Subcomplex.lift
      ((relativeInternalHom W_EX Q.obj).ι ≫ internalHomPrecomp (w1 a) Q.obj)
      (by rintro U _ ⟨s, rfl⟩; exact hw1_mem a s)
  let inclAll : (∏ᶜ fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u})) ⟶
      (∏ᶜ fun a ↦ (ihom (E_1 a)).obj Q.obj) :=
    Limits.Pi.map fun a ↦ (relativeInternalHom (W_1 a) Q.obj).ι
  have hevalW_comm : evalW ≫ inclAll =
      (relativeInternalHom W_EX Q.obj).ι ≫
        Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj) := by
    apply Limits.Pi.hom_ext; intro a
    simp only [Category.assoc, evalW, inclAll, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
      Limits.Pi.lift_comp_π]
    exact SSet.Subcomplex.lift_ι _ _
  have hpb_rel : IsPullback evalW (relativeInternalHom W_EX Q.obj).ι inclAll
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    refine ⟨⟨hevalW_comm⟩, ⟨PullbackCone.IsLimit.mk hevalW_comm ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine SSet.Subcomplex.lift s.snd ?_
      rintro U _ ⟨x, rfl⟩
      intro i e ⟨heX, heL⟩
      rcases hw_gen _ heX with heX_eq | ⟨a, ha⟩
      · have hEX_eq : EdgeIsEquivalence (SSet.Edge.mk' e) :=
          edgeIsEquivalence_pullback_functorRestriction v (iX ≫ fP) e heX_eq heL
        exact hEX_eq.map _
      · -- Lift `e` to `e₁ : (E_1 a) _⦋1⦌` with `w1 a (e₁) = e` and `snd (e₁) = snd e`.
        let e₁_map : (Δ[1] : SSet.{u}) ⟶ E_1 a :=
          pullback.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.yonedaEquiv.symm ((pullback.snd (iX ≫ fP) p).app (op ⦋1⦌) e)) (by
              rw [Category.id_comp, hf1_eq_X a]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
              change ((iX ≫ fP).app (op ⦋1⦌))
                  ((w a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
              rw [ha]
              exact ConcreteCategory.congr_hom
                (NatTrans.congr_app (pullback.condition (f := iX ≫ fP) (g := p)) (op ⦋1⦌)) e)
        let e₁ : (E_1 a) _⦋1⦌ := SSet.yonedaEquiv e₁_map
        have he₁_w1 : (w1 a).app (op ⦋1⦌) e₁ = e := by
          apply SSet.yonedaEquiv.symm.injective
          rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.id_comp]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            exact ha
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have he₁_marked : (W_1 a).marked e₁ := by
          change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv (e₁_map ≫ pullback.snd (f1 a) p)))
          rw [pullback.lift_snd, Equiv.apply_symm_apply]; exact heL
        let y := (Limits.Pi.π (fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u})) a).app U
          (s.fst.app U x)
        have hc := congrArg (fun k ↦ k.app U x)
          (congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) s.condition)
        have hy : y.1 = (internalHomPrecomp (w1 a) Q.obj).app U (s.snd.app U x) := by
          simp only [Category.assoc, inclAll, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
            NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
          exact hc
        have hy_mem := y.2
        rw [hy] at hy_mem
        have hinv_e₁ := hy_mem i e₁ he₁_marked
        have hmap_eq : ((SSet.Edge.mk' e₁).map (internalHomVertexMap (E_1 a) Q.obj
            (((ihom (E_1 a)).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((internalHomPrecomp (w1 a) Q.obj).app U (s.snd.app U x))))).edge =
            ((SSet.Edge.mk' e).map (internalHomVertexMap E_X Q.obj
              (((ihom E_X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
                (s.snd.app U x)))).edge := by
          rw [← NatTrans.naturality_apply (internalHomPrecomp (w1 a) Q.obj)
            (SimplexCategory.const ⦋0⦌ U.unop i).op (s.snd.app U x),
            internalHomVertexMap_precomp (w1 a)]
          change ((internalHomVertexMap E_X Q.obj _).app (op ⦋1⦌)) ((w1 a).app (op ⦋1⦌) e₁) = _
          rw [he₁_w1]; rfl
        exact edgeIsEquivalence_of_edge_eq_any hmap_eq hinv_e₁
    · intro s
      apply Limits.Pi.hom_ext; intro a
      apply (cancel_mono (relativeInternalHom (W_1 a) Q.obj).ι).1
      have hc := congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) s.condition
      simp only [Category.assoc, evalW, inclAll, Limits.Pi.map_π,
        Limits.Pi.lift_comp_π] at hc ⊢
      have h1 := SSet.Subcomplex.lift_ι
        ((relativeInternalHom W_EX Q.obj).ι ≫ internalHomPrecomp (w1 a) Q.obj)
        (by rintro U _ ⟨t, rfl⟩; exact hw1_mem a t)
      exact (congrArg (SSet.Subcomplex.lift s.snd _ ≫ ·) h1).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ internalHomPrecomp (w1 a) Q.obj) (SSet.Subcomplex.lift_ι s.snd _))).trans
          hc.symm)
    · intro s; exact SSet.Subcomplex.lift_ι _ _
    · intro s m _ hm
      apply (cancel_mono (relativeInternalHom W_EX Q.obj).ι).1
      rw [hm]
      exact (SSet.Subcomplex.lift_ι s.snd _).symm
  -- Step 5: Pullback square with `comp` on the right and `Pi.map` of single-interval comparisons on bottom.
  let piComp : (∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj) ⟶
      (∏ᶜ fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u})) :=
    Limits.Pi.map fun a ↦ internalHomPrecompToRelative (W_1 a) (j1 a) Q.obj
      (functorRestriction_pullback_equivIntervalInclusion_invertsMarkedEdges v L (fJ a))
  have hpiComp_incl : piComp ≫ inclAll =
      Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj) := by
    apply Limits.Pi.hom_ext; intro a
    simp [piComp, inclAll, internalHomPrecompToRelative_comp_inclusion]
  let comp : (ihom E_P).obj Q.obj ⟶ (relativeInternalHom W_EX Q.obj : SSet.{u}) :=
    internalHomPrecompToRelative W_EX pull_X Q.obj
      (functorRestriction_presentation_pullback_invertsMarkedEdges v L WX w hw_gen fP)
  have hcomp_incl : comp ≫ (relativeInternalHom W_EX Q.obj).ι =
      internalHomPrecomp pull_X Q.obj :=
    internalHomPrecompToRelative_comp_inclusion W_EX pull_X Q.obj
      (functorRestriction_presentation_pullback_invertsMarkedEdges v L WX w hw_gen fP)
  have hcomposite : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      (comp ≫ (relativeInternalHom W_EX Q.obj).ι)
      (piComp ≫ inclAll)
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    simpa only [hcomp_incl, hpiComp_incl] using hpb_prod
  have hdesired : (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom) ≫ piComp = comp ≫ evalW := by
    apply Limits.Pi.hom_ext; intro a
    apply (cancel_mono (relativeInternalHom (W_1 a) Q.obj).ι).1
    have hc := congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) hcomposite.w
    simp only [Category.assoc, inclAll, Limits.Pi.map_π, evalW,
      Limits.Pi.lift_comp_π] at hc ⊢
    exact hc.trans (congrArg (comp ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm)
  have hpb_final : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      comp
      piComp
      evalW :=
    hcomposite.of_bot hdesired hpb_rel
  -- Step 6: `piComp` is a `QCatIsofibration` and `IsBicategoricalEquivalence`, so `comp` is too!
  have : ∀ a, SSet.Quasicategory ((ihom (E_J a)).obj Q.obj) := fun _ ↦ inferInstance
  have : ∀ a, SSet.Quasicategory
      (relativeInternalHom (W_1 a) Q.obj : SSet.{u}) := fun a ↦
    relativeInternalHom_quasicategory_of_quasicategory (W_1 a)
  have : SSet.Quasicategory (∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj) := quasicategory_pi _
  have : SSet.Quasicategory
      (∏ᶜ fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u})) :=
    quasicategory_pi _
  have : SSet.Quasicategory (relativeInternalHom W_EX Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_EX
  have hj1_mono : ∀ a, Mono (j1 a) := fun a ↦ by
    refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono equivalenceIntervalInclusion.{u}).1
      have h1 := congrArg (· ≫ pullback.fst (fJ a) p) hg
      simpa only [Category.assoc, j1, pullback.lift_fst] using h1
    · have h2 := congrArg (· ≫ pullback.snd (fJ a) p) hg
      simpa only [Category.assoc, j1, pullback.lift_snd] using h2
  have hpi_iso : QCatIsofibration piComp :=
    qcatIsofibration_piMap _ (fun a ↦ by
      have : Mono (j1 a) := hj1_mono a
      refine qcatIsofibration_of_comp_mono _ (relativeInternalHom (W_1 a) Q.obj).ι ?_
      rw [internalHomPrecompToRelative_comp_inclusion]
      exact qcatIsofibration_functorQCatRestriction (j1 a) Q)
  have hpi_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk piComp :
        (⟨∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨∏ᶜ fun a ↦ (relativeInternalHom (W_1 a) Q.obj : SSet.{u}), inferInstance⟩) :=
    isBicategoricalEquivalence_piMap _ (fun a ↦
      functorRestriction_pullback_equivIntervalInclusion_isBicategoricalEquivalence v L (fJ a) Q)
  exact isBicategoricalEquivalence_fst_of_isPullback_isofibration hpb_final.flip hpi_iso hpi_eq

end GeneralPStarProdAndFunctorRestrictionPresentationPullback

section DirectDGArrowBaseChangeAndRoofClosure

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
open MetrizableBoundedComplexes

private lemma ihomDeltaZeroIso_inv_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (ihomDeltaZeroIso A).inv ≫ (ihom (Δ[0] : SSet.{u})).map f =
      f ≫ (ihomDeltaZeroIso B).inv := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left]
  simp only [ihomDeltaZeroIso, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd]

private lemma ihomDeltaZeroIso_hom_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[0] : SSet.{u})).map f ≫ (ihomDeltaZeroIso B).hom =
      (ihomDeltaZeroIso A).hom ≫ f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ihomDeltaZeroIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma internalHomEvaluationAtVertex_deltaZero_eq_ihomDeltaZeroIso_hom
    (Y : SSet.{u}) (k : (Δ[0] : SSet.{u}) _⦋0⦌) :
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Y k = (ihomDeltaZeroIso Y).hom := by
  dsimp only [internalHomEvaluationAtVertex, ihomDeltaZeroIso]
  rw [← Category.assoc]
  congr 1
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · apply SSet.stdSimplex.ext; intro j; apply Fin.ext; omega
  · rfl

private lemma pointwiseEdgeMarking_deltaZero_iff {A : SSet.{u}} (W : EdgeMarking A)
    (e : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋1⦌) :
    (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W).marked e ↔
      W.marked ((ihomDeltaZeroIso A).hom.app (op ⦋1⦌) e) := by
  constructor
  · intro he
    have hk := he (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rwa [internalHomEvaluationAtVertex_deltaZero_eq_ihomDeltaZeroIso_hom] at hk
  · intro he k
    rw [internalHomEvaluationAtVertex_deltaZero_eq_ihomDeltaZeroIso_hom]
    exact he

private lemma arrowVertexBaseChangeSecondMap_hom_eq_snd
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    (arrowVertexBaseChangeSecondMap v ell).hom =
      pullback.snd
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫
          internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp v L.obj) := by
  let hpbL := ihom_isPullback_of_isPushout (IsPushout.id_horiz v) L.obj
  have h := hpbL.lift_snd
    (pullback.fst ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp v L.obj) ≫ (ihom (Δ[0] : SSet.{u})).map ell.hom)
    (pullback.snd ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp v L.obj))
    (by rw [Category.assoc]; exact pullback.condition)
  exact (Category.comp_id _).symm.trans
    ((congrArg ((arrowVertexBaseChangeSecondMap v ell).hom ≫ ·)
      (internalHomPrecomp_id_baseChange (Δ[1] : SSet.{u}) L.obj).symm).trans h)

/-- The generating weak-arrow family `WeakEquivalenceArrow → (Δ[1] ⟶ N_dg)` for the
direct-DG equivalence-forcing presentation. -/
noncomputable def directDGWeakArrowFamily
    (a : WeakEquivalenceArrow ComplexCategory relativeCategory) :
    (Δ[1] : SSet.{1}) ⟶ directDGHomotopyCoherentNerveQCat.obj :=
  relativeCategory.weakArrowSimplex a ≫
    metrizableComplexNerveToDirectDGHomotopyCoherentNerve

private lemma directDGWeakArrowFamily_mem
    (a : WeakEquivalenceArrow ComplexCategory relativeCategory)
    (e : (Δ[1] : SSet.{1}) _⦋1⦌) :
    directDGQCatEdgeMarking.marked ((directDGWeakArrowFamily a).app (op ⦋1⦌) e) := by
  have hle : e.down.toOrderHom 0 ≤ e.down.toOrderHom 1 :=
    e.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  generalize hf0 : e.down.toOrderHom 0 = f0
  generalize hf1 : e.down.toOrderHom 1 = f1
  rw [hf0, hf1] at hle
  fin_cases f0 <;> fin_cases f1
  · -- degenerate edge at 0
    have he : e = (Δ[1] : SSet.{1}).σ 0 (SSet.stdSimplex.const 1 0 (op ⦋0⦌)) := by
      apply SSet.stdSimplex.ext; intro j
      fin_cases j
      · exact hf0
      · exact hf1
    rw [he]
    have hnat := ConcreteCategory.congr_hom
      ((directDGWeakArrowFamily a).naturality (SimplexCategory.σ 0).op)
      (SSet.stdSimplex.const 1 0 (op ⦋0⦌))
    change directDGQCatEdgeMarking.marked
      (((directDGWeakArrowFamily a).app (op ⦋1⦌))
        (((Δ[1] : SSet.{1}).map (SimplexCategory.σ 0).op) (SSet.stdSimplex.const 1 0 (op ⦋0⦌))))
    change directDGQCatEdgeMarking.marked
      ((Δ[1].map (SimplexCategory.σ 0).op ≫ (directDGWeakArrowFamily a).app (op ⦋1⦌))
        (SSet.stdSimplex.const 1 0 (op ⦋0⦌)))
    rw [hnat]
    exact directDGQCatEdgeMarking.id_marked _
  · -- non-degenerate edge 0 → 1
    have he : e = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.ext; intro j
      fin_cases j
      · exact hf0
      · exact hf1
    rw [he]
    refine Or.inr ⟨a.source, a.target, a.hom, a.weak, ?_⟩
    rfl
  · exact absurd hle (by decide)
  · -- degenerate edge at 1
    have he : e = (Δ[1] : SSet.{1}).σ 0 (SSet.stdSimplex.const 1 1 (op ⦋0⦌)) := by
      apply SSet.stdSimplex.ext; intro j
      fin_cases j
      · exact hf0
      · exact hf1
    rw [he]
    have hnat := ConcreteCategory.congr_hom
      ((directDGWeakArrowFamily a).naturality (SimplexCategory.σ 0).op)
      (SSet.stdSimplex.const 1 1 (op ⦋0⦌))
    change directDGQCatEdgeMarking.marked
      ((Δ[1].map (SimplexCategory.σ 0).op ≫ (directDGWeakArrowFamily a).app (op ⦋1⦌))
        (SSet.stdSimplex.const 1 1 (op ⦋0⦌)))
    rw [hnat]
    exact directDGQCatEdgeMarking.id_marked _

private lemma directDGWeakArrowFamily_gen
    (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (he : directDGQCatEdgeMarking.marked e) :
    EdgeIsEquivalence (SSet.Edge.mk' e) ∨
      ∃ a : WeakEquivalenceArrow ComplexCategory relativeCategory,
        (directDGWeakArrowFamily a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e := by
  rcases he with ⟨x, hx⟩ | ⟨K, L, f, hf, hf_eq⟩
  · left; rw [hx]; exact edgeIsEquivalence_id_local x
  · right; refine ⟨⟨K, L, f, hf⟩, ?_⟩; exact hf_eq.symm

/-- Canonical pushout presentation matching `functorRestriction_presentation_pullback_isBicategoricalEquivalence`,
isomorphic to `directDGEquivalenceForcingPresentation`. -/
noncomputable abbrev directDGGeneratedPresentation : SSet.{1} :=
  pushout
    (Sigma.desc directDGWeakArrowFamily :
      (∐ fun _ : WeakEquivalenceArrow ComplexCategory relativeCategory ↦ (Δ[1] : SSet.{1})) ⟶
        directDGHomotopyCoherentNerveQCat.obj)
    (Sigma.desc (fun a : WeakEquivalenceArrow ComplexCategory relativeCategory ↦
      equivalenceIntervalInclusion.{1} ≫
        Sigma.ι (fun _ : WeakEquivalenceArrow ComplexCategory relativeCategory ↦
          CategoryTheory.nerve EquivalenceInterval.{1}) a))

private lemma directDGWeakArrowFamily_desc_eq :
    (Sigma.desc directDGWeakArrowFamily :
      (∐ fun _ : WeakEquivalenceArrow ComplexCategory relativeCategory ↦ (Δ[1] : SSet.{1})) ⟶
        directDGHomotopyCoherentNerveQCat.obj) =
      directDGWeakIntervalsToCoherentNerve := by
  apply Sigma.hom_ext; intro a
  rw [Sigma.ι_comp_desc]
  change directDGWeakArrowFamily a =
    (Sigma.ι relativeCategory.weakIntervalFamily a ≫
      Sigma.desc fun b ↦ relativeCategory.weakArrowSimplex b) ≫
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve
  rw [Sigma.ι_comp_desc]
  rfl

/-- Canonical isomorphism `directDGGeneratedPresentation ≅ directDGEquivalenceForcingPresentation`. -/
noncomputable def directDGGeneratedPresentationIso :
    directDGGeneratedPresentation ≅ directDGEquivalenceForcingPresentation where
  hom := pushout.desc
    (pushout.inl directDGWeakIntervalsToCoherentNerve relativeCategory.weakIntervalsToEquivalences)
    (pushout.inr directDGWeakIntervalsToCoherentNerve relativeCategory.weakIntervalsToEquivalences)
    (by rw [directDGWeakArrowFamily_desc_eq]; exact pushout.condition)
  inv := pushout.desc
    (pushout.inl _ _)
    (pushout.inr _ _)
    (by rw [← directDGWeakArrowFamily_desc_eq]; exact pushout.condition)
  hom_inv_id := by
    apply pushout.hom_ext
    · rw [← Category.assoc]; erw [pushout.inl_desc, pushout.inl_desc]; rw [Category.comp_id]; rfl
    · rw [← Category.assoc]; erw [pushout.inr_desc, pushout.inr_desc]; rw [Category.comp_id]
  inv_hom_id := by
    apply pushout.hom_ext
    · rw [← Category.assoc]; erw [pushout.inl_desc, pushout.inl_desc]; rw [Category.comp_id]
    · rw [← Category.assoc]; erw [pushout.inr_desc, pushout.inr_desc]; rw [Category.comp_id]

/-- The inner-anodyne map `directDGGeneratedPresentation ⟶ Fun(Δ[0], L_dg)` factoring
`directDGCoherentNerveToLocalizedQCatMap` through `directDGGeneratedPresentation`. -/
noncomputable def directDGGeneratedPresentationToDeltaZeroLocalized :
    directDGGeneratedPresentation ⟶
      (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj :=
  directDGGeneratedPresentationIso.hom ≫
    toInnerFibrantReplacement directDGEquivalenceForcingPresentation ≫
    (ihomDeltaZeroIso directDGEquivalenceForcingQCat.obj).inv

private lemma directDGGeneratedPresentationToDeltaZeroLocalized_innerAnodyne :
    SSet.innerAnodyneExtensions directDGGeneratedPresentationToDeltaZeroLocalized := by
  dsimp only [directDGGeneratedPresentationToDeltaZeroLocalized]
  exact SSet.innerAnodyneExtensions.comp_mem _ _
    (SSet.innerAnodyneExtensions.of_isIso directDGGeneratedPresentationIso.hom)
    (SSet.innerAnodyneExtensions.comp_mem _ _
      (toInnerFibrantReplacement_innerAnodyne directDGEquivalenceForcingPresentation)
      (SSet.innerAnodyneExtensions.of_isIso
        (ihomDeltaZeroIso directDGEquivalenceForcingQCat.obj).inv))

private lemma directDGGeneratedPresentation_inl_comp :
    pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized =
      directDGCoherentNerveToLocalizedQCatMap.hom ≫
        (ihomDeltaZeroIso directDGEquivalenceForcingQCat.obj).inv := by
  dsimp only [directDGGeneratedPresentationToDeltaZeroLocalized, directDGGeneratedPresentationIso]
  rw [← Category.assoc]
  erw [pushout.inl_desc]
  rfl

/-- Canonical isomorphism between the Stage-1 pullback of `directDGHomotopyCoherentNerveQCat`
along `p = internalHomPrecomp v L_dg` and `arrowVertexBaseChangeQCat v ell`. -/
noncomputable def directDGArrowVertexBaseChangeIso
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    pullback
        (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj) ≅
      (arrowVertexBaseChangeQCat v directDGCoherentNerveToLocalizedQCatMap).obj where
  hom := pullback.lift
    (pullback.fst _ _ ≫ (ihomDeltaZeroIso directDGHomotopyCoherentNerveQCat.obj).inv)
    (pullback.snd _ _) (by
      rw [Category.assoc, internalHomPrecomp_id_baseChange, Category.comp_id,
        ihomDeltaZeroIso_inv_naturality, ← directDGGeneratedPresentation_inl_comp]
      exact pullback.condition)
  inv := pullback.lift
    (pullback.fst _ _ ≫ (ihomDeltaZeroIso directDGHomotopyCoherentNerveQCat.obj).hom)
    (pullback.snd _ _) (by
      dsimp only [arrowVertexBaseChangeQCat, pushoutBaseChangeQCat]
      rw [directDGGeneratedPresentation_inl_comp, Category.assoc,
        ← ihomDeltaZeroIso_inv_naturality, Iso.hom_inv_id_assoc]
      calc pullback.fst
              ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
                internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
              (internalHomPrecomp v directDGEquivalenceForcingQCat.obj) ≫
            (ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom
          = pullback.fst _ _ ≫
              ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫ 𝟙 _) := by
              rw [Category.comp_id]
        _ = pullback.fst _ _ ≫
              ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
                internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj) := by
              rw [internalHomPrecomp_id_baseChange]
        _ = pullback.snd _ _ ≫
              internalHomPrecomp v directDGEquivalenceForcingQCat.obj := pullback.condition)
  hom_inv_id := by
    apply pullback.hom_ext
    · dsimp only [arrowVertexBaseChangeQCat, pushoutBaseChangeQCat]
      rw [Category.assoc]
      erw [pullback.lift_fst]
      rw [← Category.assoc]
      erw [pullback.lift_fst]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · dsimp only [arrowVertexBaseChangeQCat, pushoutBaseChangeQCat]
      rw [Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd]
      rw [Category.id_comp]
  inv_hom_id := by
    dsimp only [arrowVertexBaseChangeQCat, pushoutBaseChangeQCat]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      erw [pullback.lift_fst]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd]
      erw [pullback.lift_snd]
      rw [Category.id_comp]

/-- Stage 1 pullback map `arrowVertexBaseChangeQCat v ell ⟶ pullback fP p` for direct-DG. -/
noncomputable def directDGArrowVertexBaseChangeStage1Map
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    (arrowVertexBaseChangeQCat v directDGCoherentNerveToLocalizedQCatMap).obj ⟶
      pullback directDGGeneratedPresentationToDeltaZeroLocalized
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj) :=
  (directDGArrowVertexBaseChangeIso v).inv ≫
    pullback.lift (pullback.fst _ _ ≫ pushout.inl _ _) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)

/-- Strict Stage 1 / Stage 2 factorization of `arrowVertexBaseChangeSecondMap` for direct-DG. -/
theorem directDGArrowVertexBaseChangeStage1_comp_snd
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    directDGArrowVertexBaseChangeStage1Map v ≫
      pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj) =
      (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap).hom := by
  rw [arrowVertexBaseChangeSecondMap_hom_eq_snd]
  dsimp only [directDGArrowVertexBaseChangeStage1Map, directDGArrowVertexBaseChangeIso,
    arrowVertexBaseChangeQCat, pushoutBaseChangeQCat]
  rw [Category.assoc, pullback.lift_snd]
  erw [pullback.lift_snd]

private lemma directDGArrowVertexBaseChangeIso_marking_iff
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v]
    (e : (pullback (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
      (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)) _⦋1⦌) :
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj) :=
      quasicategory_ihom
    (directDGQCatEdgeMarking.marked
        ((pullback.fst (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e) ∧
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e))) ↔
    (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
      directDGCoherentNerveToLocalizedQCatMap).marked
      ((directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌) e) := by
  have hfst :
      (ihomDeltaZeroIso directDGHomotopyCoherentNerveQCat.obj).hom.app (op ⦋1⦌)
        ((pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
              internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
            (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌)
          ((directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌) e)) =
      (pullback.fst (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e := by
    change (((directDGArrowVertexBaseChangeIso v).hom ≫
      pullback.fst
        ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
          internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)) ≫
      (ihomDeltaZeroIso directDGHomotopyCoherentNerveQCat.obj).hom).app (op ⦋1⦌) e = _
    dsimp only [directDGArrowVertexBaseChangeIso]
    erw [pullback.lift_fst]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsnd :
      (pullback.snd
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌)
        ((directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌) e) =
      (pullback.snd (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e := by
    change ((directDGArrowVertexBaseChangeIso v).hom ≫
      pullback.snd
        ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
          internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
        (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e = _
    dsimp only [directDGArrowVertexBaseChangeIso]
    erw [pullback.lift_snd]
  dsimp only [arrowVertexBaseChangeEdgeMarking, pushoutBaseChangeEdgeMarking]
  rw [pointwiseEdgeMarking_deltaZero_iff, hfst]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, edgeIsEquivalence_of_edge_eq_any (e₁ := SSet.Edge.mk' _) hsnd.symm h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, edgeIsEquivalence_of_edge_eq_any (e₁ := (SSet.Edge.mk' _).map _) hsnd h2⟩

/-- `directDGArrowVertexBaseChangeStage1Map v` inverts every edge in
`arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap`. -/
lemma directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    InvertsMarkedEdges
      (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap)
      (directDGArrowVertexBaseChangeStage1Map v) := by
  intro e he
  let e' := (directDGArrowVertexBaseChangeIso v).inv.app (op ⦋1⦌) e
  have he'_hom : (directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌) e' = e := by
    change ((directDGArrowVertexBaseChangeIso v).inv ≫
      (directDGArrowVertexBaseChangeIso v).hom).app (op ⦋1⦌) e = e
    rw [Iso.inv_hom_id]; rfl
  have he' : directDGQCatEdgeMarking.marked
        ((pullback.fst (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e') ∧
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e')) :=
    (directDGArrowVertexBaseChangeIso_marking_iff v e').2 (by rw [he'_hom]; exact he)
  have hinv := functorRestriction_presentation_pullback_invertsMarkedEdges
    v directDGEquivalenceForcingQCat directDGQCatEdgeMarking directDGWeakArrowFamily
    directDGWeakArrowFamily_gen directDGGeneratedPresentationToDeltaZeroLocalized e' he'
  have hedge : ((SSet.Edge.mk' e').map
      (pullback.lift
        (pullback.fst (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj) ≫ pushout.inl _ _)
        (pullback.snd (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized)
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
        (by rw [Category.assoc]; exact pullback.condition))).edge =
      ((SSet.Edge.mk' e).map (directDGArrowVertexBaseChangeStage1Map v)).edge := rfl
  exact edgeIsEquivalence_of_edge_eq_any hedge hinv

set_option maxHeartbeats 400000 in
/-- **Unconditional Stage 1 pullback localization for direct-DG `arrowVertexBaseChangeSecondMap`**:
for every vertex inclusion `v : Δ[0] ⟶ Δ[1]` (`v = δ 0` or `v = δ 1`) and every quasicategory `Q`,
precomposition along `directDGArrowVertexBaseChangeStage1Map v` induces a bicategorical equivalence
`Fun(E_P, Q) ⟶ Fun_{W_BC}(arrowVertexBaseChangeQCat v ell, Q)`. -/
theorem directDG_arrowVertexBaseChangeSecondMap_presentation_isBicategoricalEquivalence
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v]
    (Q : SSet.QCat.{1}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative
          (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
            directDGCoherentNerveToLocalizedQCatMap)
          (directDGArrowVertexBaseChangeStage1Map v) Q.obj
          (directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v)) :
        internalHomQCat
            (pullback directDGGeneratedPresentationToDeltaZeroLocalized
              (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
            Q.obj inferInstance ⟶
          relativeInternalHomQCat
            (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap)
            Q.obj (relativeInternalHom_quasicategory_of_quasicategory _)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj) :=
    quasicategory_ihom
  dsimp only
  let p := internalHomPrecomp v directDGEquivalenceForcingQCat.obj
  let E_X := pullback (pushout.inl _ _ ≫ directDGGeneratedPresentationToDeltaZeroLocalized) p
  let E_P := pullback directDGGeneratedPresentationToDeltaZeroLocalized p
  let pull_X : E_X ⟶ E_P :=
    pullback.lift (pullback.fst _ p ≫ pushout.inl _ _) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let W_EX : EdgeMarking E_X :=
    { marked e := directDGQCatEdgeMarking.marked ((pullback.fst _ p).app (op ⦋1⦌) e) ∧
        EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd _ p).app (op ⦋1⦌) e))
      id_marked x := ⟨by
        have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.fst _ p))
        change directDGQCatEdgeMarking.marked ((SSet.Edge.id x).map (pullback.fst _ p)).edge
        rw [h]; exact directDGQCatEdgeMarking.id_marked _, by
        have h := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.snd _ p))
        change EdgeIsEquivalence (SSet.Edge.mk' ((SSet.Edge.id x).map (pullback.snd _ p)).edge)
        rw [h]; exact edgeIsEquivalence_id_local _⟩ }
  let W_BC := arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
    directDGCoherentNerveToLocalizedQCatMap
  have hStage1 := functorRestriction_presentation_pullback_isBicategoricalEquivalence
    v directDGEquivalenceForcingQCat directDGQCatEdgeMarking directDGWeakArrowFamily
    directDGWeakArrowFamily_mem directDGWeakArrowFamily_gen
    directDGGeneratedPresentationToDeltaZeroLocalized Q
  -- Transfer along `directDGArrowVertexBaseChangeIso v : E_X ≅ BC`.
  have hPresInv : ∀ e : (arrowVertexBaseChangeQCat v directDGCoherentNerveToLocalizedQCatMap).obj _⦋1⦌,
      W_BC.marked e → W_EX.marked ((directDGArrowVertexBaseChangeIso v).inv.app (op ⦋1⦌) e) := by
    intro e he
    have he_hom : (directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌)
        ((directDGArrowVertexBaseChangeIso v).inv.app (op ⦋1⦌) e) = e := by
      change ((directDGArrowVertexBaseChangeIso v).inv ≫
        (directDGArrowVertexBaseChangeIso v).hom).app (op ⦋1⦌) e = e
      rw [Iso.inv_hom_id]; rfl
    exact (directDGArrowVertexBaseChangeIso_marking_iff v _).2 (by rw [he_hom]; exact he)
  have hPresHom : ∀ e : E_X _⦋1⦌,
      W_EX.marked e → W_BC.marked ((directDGArrowVertexBaseChangeIso v).hom.app (op ⦋1⦌) e) :=
    fun e he ↦ (directDGArrowVertexBaseChangeIso_marking_iff v e).1 he
  have hIsoEq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (directDGArrowVertexBaseChangeIso v).inv hPresInv Q) :=
    isWLocalizationEquivalence_of_iso (directDGArrowVertexBaseChangeIso v).symm hPresInv hPresHom Q
  have hEq :
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W_BC (directDGArrowVertexBaseChangeStage1Map v) Q.obj
          (directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v)) :
        internalHomQCat E_P Q.obj inferInstance ⟶
          relativeInternalHomQCat W_BC Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_BC)) =
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W_EX pull_X Q.obj
          (functorRestriction_presentation_pullback_invertsMarkedEdges v
            directDGEquivalenceForcingQCat directDGQCatEdgeMarking directDGWeakArrowFamily
            directDGWeakArrowFamily_gen directDGGeneratedPresentationToDeltaZeroLocalized)) :
        internalHomQCat E_P Q.obj inferInstance ⟶
          relativeInternalHomQCat W_EX Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_EX)) ≫
        relativeInternalHomPrecompQCatOfMarking (directDGArrowVertexBaseChangeIso v).inv hPresInv Q := by
    apply ObjectProperty.hom_ext
    apply (cancel_mono (relativeInternalHom W_BC Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomQCat,
      ObjectProperty.FullSubcategory.obj]
    change internalHomPrecompToRelative W_BC (directDGArrowVertexBaseChangeStage1Map v) Q.obj
        (directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v) ≫
        (relativeInternalHom W_BC Q.obj).ι =
      (internalHomPrecompToRelative W_EX pull_X Q.obj
        (functorRestriction_presentation_pullback_invertsMarkedEdges v
          directDGEquivalenceForcingQCat directDGQCatEdgeMarking directDGWeakArrowFamily
          directDGWeakArrowFamily_gen directDGGeneratedPresentationToDeltaZeroLocalized) ≫
        relativeInternalHomPrecompOfMarking (directDGArrowVertexBaseChangeIso v).inv hPresInv Q) ≫
        (relativeInternalHom W_BC Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      internalHomPrecompToRelative_comp_inclusion]
    exact internalHomPrecomp_comp (directDGArrowVertexBaseChangeIso v).inv pull_X Q.obj
  rw [hEq]
  exact IsBicategoricalEquivalence.comp hStage1 hIsoEq

/-- **Stage 1 (unconditional) + Stage 2 (inner-anodyne pullback) reduction for direct-DG
`arrowVertexBaseChangeSecondMap`**:
discharges `MappingQuasicategoryLocalizationProperty` of `arrowVertexBaseChangeSecondMap v`
(for either `v = δ 0` or `v = δ 1`) from the elementary simplex inner-horn pullback
bicategorical-equivalence condition for `p = internalHomPrecomp v L_dg`. -/
theorem directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v]
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap) := by
  have hInverts : InvertsMarkedEdges
      (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap).hom := by
    intro e he
    have h1 := directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v e he
    have h2 := h1.map (pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
      (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
    have hfac := directDGArrowVertexBaseChangeStage1_comp_snd v
    have hedge : ((SSet.Edge.mk' e).map (directDGArrowVertexBaseChangeStage1Map v) |>.map
        (pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))).edge =
      ((SSet.Edge.mk' e).map
        (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap).hom).edge := by
      change (directDGArrowVertexBaseChangeStage1Map v ≫
        pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj)).app (op ⦋1⦌) e = _
      rw [hfac]; rfl
    exact edgeIsEquivalence_of_edge_eq_any hedge h2
  refine ⟨hInverts, ?_⟩
  · intro Q
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have hStage1 :=
      directDG_arrowVertexBaseChangeSecondMap_presentation_isBicategoricalEquivalence v Q
    have hStage2 :=
      functorRestriction_pullback_innerAnodyne_isBicategoricalEquivalence_of_simplex_horn
        v directDGEquivalenceForcingQCat
        directDGGeneratedPresentationToDeltaZeroLocalized_innerAnodyne Q (hhorn Q)
    have hComp :
        (ObjectProperty.homMk
          (internalHomPrecompToRelative
            (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap)
            (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap).hom Q.obj
            hInverts) :
          internalHomQCat
              (functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
                (@quasicategory_ihom (Δ[1] : SSet.{1})
                  directDGEquivalenceForcingQCat.obj directDGEquivalenceForcingQCat.property)).obj
              Q.obj inferInstance ⟶
            relativeInternalHomQCat
              (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
                directDGCoherentNerveToLocalizedQCatMap)
              Q.obj (relativeInternalHom_quasicategory_of_quasicategory _)) =
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
              (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
            Q.obj) :
          internalHomQCat
              ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj)
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback directDGGeneratedPresentationToDeltaZeroLocalized
                (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance) ≫
        (ObjectProperty.homMk
          (internalHomPrecompToRelative
            (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
              directDGCoherentNerveToLocalizedQCatMap)
            (directDGArrowVertexBaseChangeStage1Map v) Q.obj
            (directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v)) :
          internalHomQCat
              (pullback directDGGeneratedPresentationToDeltaZeroLocalized
                (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            relativeInternalHomQCat
              (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
                directDGCoherentNerveToLocalizedQCatMap)
              Q.obj (relativeInternalHom_quasicategory_of_quasicategory _)) := by
      apply ObjectProperty.hom_ext
      apply (cancel_mono (relativeInternalHom
        (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
          directDGCoherentNerveToLocalizedQCatMap) Q.obj).ι).1
      change internalHomPrecompToRelative _
          (arrowVertexBaseChangeSecondMap v directDGCoherentNerveToLocalizedQCatMap).hom Q.obj
          hInverts ≫
          (relativeInternalHom _ Q.obj).ι =
        (internalHomPrecomp _ Q.obj ≫
          internalHomPrecompToRelative _ (directDGArrowVertexBaseChangeStage1Map v) Q.obj
            (directDGArrowVertexBaseChangeStage1Map_invertsMarkedEdges v)) ≫
          (relativeInternalHom _ Q.obj).ι
      rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc,
        internalHomPrecompToRelative_comp_inclusion]
      dsimp only [functorQCat]
      rw [← directDGArrowVertexBaseChangeStage1_comp_snd v]
      exact internalHomPrecomp_comp
        (directDGArrowVertexBaseChangeStage1Map v)
        (pullback.snd directDGGeneratedPresentationToDeltaZeroLocalized
          (internalHomPrecomp v directDGEquivalenceForcingQCat.obj))
        Q.obj
    refine ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInverts ?_⟩
    rw [hComp]
    exact IsBicategoricalEquivalence.comp hStage2 hStage1

/-- Transport `IsWLocalizationEquivalence` along equality of morphisms. -/
private lemma isWLocalizationEquivalence_congr {X Y : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y} {f g : X ⟶ Y}
    (hfg : f = g)
    {hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e)}
    {hg : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (g.app (op ⦋1⦌) e)}
    (h : IsWLocalizationEquivalence WX WY f hf) :
    IsWLocalizationEquivalence WX WY g hg := by
  subst hfg
  exact h

/-- Right-roof-to-target-base-change comparison map
`directDGRightRoofQCat ⟶ arrowVertexBaseChangeQCat (δ 0) ell`. -/
noncomputable abbrev directDGRightRoofToTargetBaseChange :
    directDGRightRoofQCat ⟶
      arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap :=
  directDGRightRoofToArrow ≫
    arrowVertexBaseChangeFirstMap
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap

lemma directDGRightRoofToTargetBaseChange_preservesMarking :
    ∀ e : directDGRightRoofQCat.obj _⦋1⦌,
      directDGRightRoofMarking.marked e →
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (directDGRightRoofToTargetBaseChange.hom.app (op ⦋1⦌) e) :=
  fun e he ↦
    pushoutBaseChangeFirstMap_preservesMarking
      (IsPushout.id_horiz (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGQCat_invertsMarkedEdges _
      (rightRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat
        directDGRoofBaseMarking e he)

/-- **Target (`δ 0`) arrow base-change first-map equivalence iff right-roof base-change
equivalence**: uses the unconditional marked homotopy equivalence
`Fun(Δ[1], N_dg) ≃_W directDGRightRoofQCat` from `MetrizableDGDirectDiagramLocalization`. -/
theorem directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_iff_rightRoof :
    IsWLocalizationEquivalence
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom
        (pushoutBaseChangeFirstMap_preservesMarking
          (IsPushout.id_horiz
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
          directDGQCat_invertsMarkedEdges) ↔
      IsWLocalizationEquivalence
        directDGRightRoofMarking
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        directDGRightRoofToTargetBaseChange.hom
        directDGRightRoofToTargetBaseChange_preservesMarking := by
  constructor
  · intro hFirst
    exact isWLocalizationEquivalence_comp
      (u := directDGRightRoofToArrow.hom)
      (v := (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom)
      (rightRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges)
      directDGRightRoofToArrow_isWLocalizationEquivalence hFirst
  · intro hRight
    have hcomp := isWLocalizationEquivalence_comp
      (u := directDGArrowToRightRoof.hom)
      (v := directDGRightRoofToTargetBaseChange.hom)
      (arrowToRightRoof_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      directDGRightRoofToTargetBaseChange_preservesMarking
      directDGArrowToRightRoof_isWLocalizationEquivalence hRight
    have hsec : directDGArrowToRightRoof.hom ≫ directDGRightRoofToTargetBaseChange.hom =
        (arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom := by
      have hsec0 : directDGArrowToRightRoof.hom ≫ directDGRightRoofToArrow.hom = 𝟙 _ :=
        congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow
          directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      change directDGArrowToRightRoof.hom ≫ (directDGRightRoofToArrow.hom ≫
        (arrowVertexBaseChangeFirstMap _ _).hom) = _
      rw [← Category.assoc, hsec0, Category.id_comp]
    exact isWLocalizationEquivalence_congr hsec hcomp

/-- Left-roof-to-source-base-change comparison map
`directDGLeftRoofQCat ⟶ arrowVertexBaseChangeQCat (δ 1) ell`. -/
noncomputable abbrev directDGLeftRoofToSourceBaseChange :
    directDGLeftRoofQCat ⟶
      arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap :=
  directDGLeftRoofToArrow ≫
    arrowVertexBaseChangeFirstMap
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap

lemma directDGLeftRoofToSourceBaseChange_preservesMarking :
    ∀ e : directDGLeftRoofQCat.obj _⦋1⦌,
      directDGLeftRoofMarking.marked e →
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (directDGLeftRoofToSourceBaseChange.hom.app (op ⦋1⦌) e) :=
  fun e he ↦
    pushoutBaseChangeFirstMap_preservesMarking
      (IsPushout.id_horiz (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGQCat_invertsMarkedEdges _
      (leftRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat
        directDGRoofBaseMarking e he)

/-- **Source (`δ 1`) arrow base-change first-map equivalence iff left-roof base-change
equivalence**: uses the unconditional marked homotopy equivalence
`Fun(Δ[1], N_dg) ≃_W directDGLeftRoofQCat` from `MetrizableDGDirectDiagramLocalization`. -/
theorem directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_iff_leftRoof :
    IsWLocalizationEquivalence
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom
        (pushoutBaseChangeFirstMap_preservesMarking
          (IsPushout.id_horiz
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
          directDGQCat_invertsMarkedEdges) ↔
      IsWLocalizationEquivalence
        directDGLeftRoofMarking
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        directDGLeftRoofToSourceBaseChange.hom
        directDGLeftRoofToSourceBaseChange_preservesMarking := by
  constructor
  · intro hFirst
    exact isWLocalizationEquivalence_comp
      (u := directDGLeftRoofToArrow.hom)
      (v := (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom)
      (leftRoofToArrow_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges)
      directDGLeftRoofToArrow_isWLocalizationEquivalence hFirst
  · intro hLeft
    have hcomp := isWLocalizationEquivalence_comp
      (u := directDGArrowToLeftRoof.hom)
      (v := directDGLeftRoofToSourceBaseChange.hom)
      (arrowToLeftRoof_preservesMarking directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      directDGLeftRoofToSourceBaseChange_preservesMarking
      directDGArrowToLeftRoof_isWLocalizationEquivalence hLeft
    have hsec : directDGArrowToLeftRoof.hom ≫ directDGLeftRoofToSourceBaseChange.hom =
        (arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom := by
      have hsec0 : directDGArrowToLeftRoof.hom ≫ directDGLeftRoofToArrow.hom = 𝟙 _ :=
        congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow
          directDGHomotopyCoherentNerveQCat directDGRoofBaseMarking)
      change directDGArrowToLeftRoof.hom ≫ (directDGLeftRoofToArrow.hom ≫
        (arrowVertexBaseChangeFirstMap _ _).hom) = _
      rw [← Category.assoc, hsec0, Category.id_comp]
    exact isWLocalizationEquivalence_congr hsec hcomp

/-- **End-to-end direct-DG arrow localization from right-roof target base-change and
simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_rightRoofBaseChange_and_simplex_horn
    (hRight : IsWLocalizationEquivalence
      directDGRightRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGRightRoofToTargetBaseChange.hom
      directDGRightRoofToTargetBaseChange_preservesMarking)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange
    (directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_iff_rightRoof.2 hRight)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG arrows from right-roof target base-change
and simplex inner-horn pullback equivalence. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_rightRoofBaseChange_and_simplex_horn
    (hRight : IsWLocalizationEquivalence
      directDGRightRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGRightRoofToTargetBaseChange.hom
      directDGRightRoofToTargetBaseChange_preservesMarking)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_arrow_of_rightRoofBaseChange_and_simplex_horn hRight hhorn)

/-- **End-to-end direct-DG arrow localization from left-roof source base-change and
simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_leftRoofBaseChange_and_simplex_horn
    (hLeft : IsWLocalizationEquivalence
      directDGLeftRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGLeftRoofToSourceBaseChange.hom
      directDGLeftRoofToSourceBaseChange_preservesMarking)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange
    (directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_iff_leftRoof.2 hLeft)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG arrows from left-roof source base-change
and simplex inner-horn pullback equivalence. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_leftRoofBaseChange_and_simplex_horn
    (hLeft : IsWLocalizationEquivalence
      directDGLeftRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGLeftRoofToSourceBaseChange.hom
      directDGLeftRoofToSourceBaseChange_preservesMarking)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_arrow_of_leftRoofBaseChange_and_simplex_horn hLeft hhorn)

/-- **PullbackCornerShape `IsWhiskerLeftFullyFaithful` corollary** (re-exported for direct-DG
corner base-change closure alongside arrow base-change). -/
theorem directDG_isWhiskerLeftFullyFaithful_pullbackCorner_of_pushoutBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_pullbackCorner hFirst hSecond

/-- **PushoutCornerShape `IsWhiskerLeftFullyFaithful` corollary** (re-exported for direct-DG
corner base-change closure alongside arrow base-change). -/
theorem directDG_isWhiskerLeftFullyFaithful_pushoutCorner_of_pushoutBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_pushoutCorner hFirst hSecond

/-- **SquareShape `IsWhiskerLeftFullyFaithful` corollary** from iterated arrow localization. -/
theorem directDG_isWhiskerLeftFullyFaithful_squareShape_of_iteratedArrow_baseChange
    (hIter : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGCoherentNerveEdgeMarking))
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_squareShape hIter

end DirectDGArrowBaseChangeAndRoofClosure

end Infinity
end LeanLCAExactChallenge
