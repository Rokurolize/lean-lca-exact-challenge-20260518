/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGHigherChainHomotopyLocalization
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing

/-!
# Higher-dimensional chain-homotopy localization equivalence (Lurie HA 1.3.4.5)

This module develops the left-fibration initial-object recognition criterion and
localization-invariance machinery for the comparison map
`chainHomotopyLocalizationToDirectDGQCatMap : chainHomotopyLocalizationQCat ⟶
directDGHomotopyCoherentNerveQCat` of Lurie HA 1.3.4.5:

1. **Section 1 (Left-fibration initial-object recognition)**:
   - Proves that for any left fibration `p : X ⟶ Y` between quasicategories and vertex
     `x : X _⦋0⦌`, `edgeSourceFiberMap p x` has the right lifting property against all
     monomorphisms (hence is a bicategorical equivalence), and `underSliceMap p x` is a
     bicategorical equivalence.
   - Proves that a map `α : E₁ ⟶ E₂` between left fibrations over a quasicategory `B` is a
     bicategorical equivalence (and induces bicategorical equivalences on every fiber over `B`)
     whenever `e₁ : E₁ _⦋0⦌` and `α(e₁) : E₂ _⦋0⦌` are initial (i.e. their under-slice
     projections are bicategorical equivalences).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Left-fibration initial-object recognition -/

section LeftFibrationInitialRecognition

/-- Functorial map on `edgeSourceFiber` induced by `p : X ⟶ Y`. -/
def edgeSourceFiberMap {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeSourceFiber X x ⟶ edgeSourceFiber Y (p.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex X x) (internalHomEdgeEval₀ X))
    (pullback.snd (endpointVertex X x) (internalHomEdgeEval₀ X) ≫
      (ihom (Δ[1] : SSet.{u})).map p)
    (by
      have hEval : (ihom (Δ[1] : SSet.{u})).map p ≫ internalHomEdgeEval₀ Y =
          internalHomEdgeEval₀ X ≫ p := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
        change (MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map p)).app U
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, f) =
          p.app U ((MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))).app U
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, f))
        rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map p),
          MonoidalClosed.uncurry_natural_right]
        rfl
      have hVert : endpointVertex X x ≫ p = endpointVertex Y (p.app (op ⦋0⦌) x) :=
        SSet.const_comp x p
      rw [Category.assoc, hEval, ← Category.assoc,
        ← pullback.condition (f := endpointVertex X x) (g := internalHomEdgeEval₀ X),
        Category.assoc, hVert])

private lemma horn10_app_eq_vertex0 {U : SimplexCategoryᵒᵖ}
    (t : (SSet.horn.{u} 1 (0 : Fin 2) : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι.app U t =
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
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

private lemma edgeSourceFiberMap_hasLiftingProperty_boundary
    {X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p] (x : X _⦋0⦌) (m : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} m).ι (edgeSourceFiberMap p x) := by
  constructor
  intro u v sq
  let T := SSet.horn.{u} 1 (0 : Fin 2)
  let S := SSet.boundary.{u} m
  have han : leftAnodyneExtensions (T.unionProd S).ι :=
    leftAnodyneExtensions_unionProd_ι (0 : Fin 1) m
  have : HasLiftingProperty (T.unionProd S).ι p :=
    leftAnodyneExtensions_hasLiftingProperty han
  let uHom : (S : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    u ≫ pullback.snd (endpointVertex X x) (internalHomEdgeEval₀ X)
  let vHom : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
    v ≫ pullback.snd (endpointVertex Y (p.app (op ⦋0⦌) x)) (internalHomEdgeEval₀ Y)
  let f₁ : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ X := MonoidalClosed.uncurry uHom
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ X := SSet.const x
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change (MonoidalClosed.uncurry uHom).app U (T.ι.app U z.1, z.2) =
      X.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
    rw [horn10_app_eq_vertex0 z.1]
    change (uHom ≫ internalHomEdgeEval₀ X).app U z.2 = _
    dsimp only [uHom]
    rw [Category.assoc,
      ← pullback.condition (f := endpointVertex X x) (g := internalHomEdgeEval₀ X)]
    rfl
  let top : (T.unionProd S : SSet.{u}) ⟶ X :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  have hsq : CommSq top (T.unionProd S).ι p (MonoidalClosed.uncurry vHom) := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      dsimp only [f₁]
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
      congr 1
      have hsq_snd := congrArg (· ≫ pullback.snd (endpointVertex Y (p.app (op ⦋0⦌) x))
        (internalHomEdgeEval₀ Y)) sq.w
      simp only [Category.assoc, edgeSourceFiberMap, pullback.lift_snd] at hsq_snd
      exact hsq_snd
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change p.app U (X.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x) =
        (MonoidalClosed.uncurry vHom).app U (T.ι.app U z.1, z.2)
      rw [horn10_app_eq_vertex0 z.1]
      change _ = (vHom ≫ internalHomEdgeEval₀ Y).app U z.2
      dsimp only [vHom]
      rw [Category.assoc,
        ← pullback.condition (f := endpointVertex Y (p.app (op ⦋0⦌) x))
          (g := internalHomEdgeEval₀ Y)]
      exact (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.const U.unop ⦋0⦌ 0).op) x)
  let liftMap : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ X := hsq.lift
  let liftCurry : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    MonoidalClosed.curry liftMap
  have hEval₀ : liftCurry ≫ internalHomEdgeEval₀ X =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ endpointVertex X x := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    let t₀ : (T : SSet.{u}).obj U :=
      ⟨((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, by
        rw [SSet.mem_horn_iff]
        intro h
        have h1 : (1 : Fin 2) ∈ Set.range
            (SSet.stdSimplex.objEquiv
              (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit)).toOrderHom ∪
              {(0 : Fin 2)} := h.symm ▸ Set.mem_univ (1 : Fin 2)
        rcases h1 with ⟨a, ha⟩ | h10
        · change (0 : Fin 2) = 1 at ha; exact absurd ha (by decide)
        · exact absurd h10 (by decide)⟩
    have hl2 : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ liftMap = f₂ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hl2 U)
      ((t₀, z) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
    change (MonoidalClosed.uncurry liftCurry).app U (T.ι.app U t₀, z) = _
    rw [MonoidalClosed.uncurry_curry]
    exact hpt
  let l : (Δ[m] : SSet.{u}) ⟶ edgeSourceFiber X x :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u})) liftCurry hEval₀.symm
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [l, Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [liftCurry]
      rw [MonoidalClosed.uncurry_curry]
      have hl1 : ((Δ[1] : SSet.{u}) ◁ S.ι) ≫ liftMap = f₁ := by
        have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
        rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
        exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
      exact hl1
  · apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [l, edgeSourceFiberMap, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right]
      dsimp only [liftCurry]
      rw [MonoidalClosed.uncurry_curry]
      exact hsq.fac_right

/-- For any left fibration `p : X ⟶ Y` and vertex `x : X _⦋0⦌`, `edgeSourceFiberMap p x`
has the right lifting property against all monomorphisms (it is a trivial Kan fibration). -/
theorem edgeSourceFiberMap_mem_monomorphisms_rlp
    {X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p] (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (edgeSourceFiberMap p x) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  exact edgeSourceFiberMap_hasLiftingProperty_boundary p x m

/-- Turn a simplicial homotopy `H : Δ[1] ⊗ X.obj ⟶ Y.obj` from `f` to `g` whose components
at all vertices `x : X.obj _⦋0⦌` are equivalence edges in `Y.obj` into a `2`-isomorphism
`f ≅ g` in `SSet.QCat.bicategory`. -/
noncomputable def homotopyToTwoIso
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ Y.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = f.hom)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = g.hom)
    (hpt : ∀ x : X.obj _⦋0⦌,
      EdgeIsEquivalence
        (SSet.Edge.mk' (H.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
            ((Δ[1] : SSet.{u}) ⊗ X.obj).obj (op ⦋1⦌))))) :
    letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
    f ≅ g := by
  let Hcurry : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
    MonoidalClosed.curry ((β_ X.obj (Δ[1] : SSet.{u})).hom ≫ H)
  have hH0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hcurry =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hcurry]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hp2 : p.2 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have h0p := ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    change H.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2, p.1) = f.hom.app U p.1
    rw [hp2]
    exact h0p
  have hH1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hcurry =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hcurry]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hp2 : p.2 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have h1p := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    change H.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p.2, p.1) = g.hom.app U p.1
    rw [hp2]
    exact h1p
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom)) :=
    { edge := SSet.yonedaEquiv Hcurry
      src_eq := by
        change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ Hcurry) = _
        rw [hH0, Equiv.apply_symm_apply]
      tgt_eq := by
        change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ Hcurry) = _
        rw [hH1, Equiv.apply_symm_apply] }
  refine twoIsoOfInternalHomPointwiseEquivalence e fun x ↦ ?_
  let pt : ((Δ[1] : SSet.{u}) ⊗ X.obj).obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)
  have hedge : (internalHomEdgeApp e x).edge = H.app (op ⦋1⦌) pt := by
    rw [internalHomEdgeApp, SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge]
    have hun : MonoidalClosed.uncurry Hcurry = (β_ X.obj (Δ[1] : SSet.{u})).hom ≫ H :=
      MonoidalClosed.uncurry_curry _
    let pt' : (X.obj ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌) :=
      (X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hun (op ⦋1⦌)) pt'
  have hcast :
      SSet.Edge.castEndpoints
        (by rw [← (internalHomEdgeApp e x).src_eq, hedge])
        (by rw [← (internalHomEdgeApp e x).tgt_eq, hedge])
        (SSet.Edge.mk' (H.app (op ⦋1⦌) pt)) =
      internalHomEdgeApp e x := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    exact hedge.symm
  rw [← hcast]
  exact (hpt x).castEndpoints _ _

/-- `underSliceToEdgeSourceFiber Q x` is a bicategorical equivalence for any quasicategory `Q`
and vertex `x : Q _⦋0⦌`. -/
theorem underSliceToEdgeSourceFiber_isBicategoricalEquivalence
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    haveI : SSet.Quasicategory (underSlice Q x) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection Q x)
    haveI : SSet.Quasicategory (edgeSourceFiber Q x) :=
      SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget Q x)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceToEdgeSourceFiber Q x) :
        (⟨underSlice Q x, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeSourceFiber Q x, inferInstance⟩) := by
  have : SSet.Quasicategory (underSlice Q x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection Q x)
  have : SSet.Quasicategory (edgeSourceFiber Q x) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget Q x)
  obtain ⟨Ψ, K, hΨ_proj, hΦΨ, hK_proj, hK0, hK1⟩ :=
    exists_underSliceRetraction_and_homotopy Q x
  let QU : SSet.QCat.{u} := ⟨underSlice Q x, inferInstance⟩
  let QE : SSet.QCat.{u} := ⟨edgeSourceFiber Q x, inferInstance⟩
  let f : QU ⟶ QE := ObjectProperty.homMk (underSliceToEdgeSourceFiber Q x)
  let g : QE ⟶ QU := ObjectProperty.homMk Ψ
  have hfg : f ≫ g = 𝟙 QU := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hΦΨ
  let unit : @Iso (QU ⟶ QU) (SSet.QCat.bicategory.homCategory QU QU) (𝟙 QU) (f ≫ g) :=
    eqToIso hfg.symm
  let counit : @Iso (QE ⟶ QE) (SSet.QCat.bicategory.homCategory QE QE) (g ≫ f) (𝟙 QE) :=
    homotopyToTwoIso (f := g ≫ f) (g := 𝟙 QE) K hK0 hK1 fun z ↦ by
    apply LeftFibration.edgeIsEquivalence_of_map (edgeSourceFiberTarget Q x)
    let pt : ((Δ[1] : SSet.{u}) ⊗ QE.obj).obj (op ⦋1⦌) :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        QE.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    have hdeg : ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget Q x)).edge =
        (SSet.Edge.id ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)).edge := by
      have hproj : (edgeSourceFiberTarget Q x).app (op ⦋1⦌) (K.app (op ⦋1⦌) pt) =
          (edgeSourceFiberTarget Q x).app (op ⦋1⦌)
            (QE.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hK_proj (op ⦋1⦌)) pt
      have hnat : (edgeSourceFiberTarget Q x).app (op ⦋1⦌)
            (QE.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) =
          Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z) :=
        ConcreteCategory.congr_hom
          ((edgeSourceFiberTarget Q x).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) z
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change (edgeSourceFiberTarget Q x).app (op ⦋1⦌) (K.app (op ⦋1⦌) pt) =
        Q.map (SimplexCategory.σ (0 : Fin 1)).op ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)
      rw [hproj, hnat, hσ]
    have hcast :
        SSet.Edge.castEndpoints
          (by
            rw [← ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget Q x)).src_eq, hdeg]
            exact (SSet.Edge.id ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)).src_eq)
          (by
            rw [← ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget Q x)).tgt_eq, hdeg]
            exact (SSet.Edge.id ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)).tgt_eq)
          (SSet.Edge.id ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)) =
        (SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget Q x) := by
      apply SSet.Edge.ext
      rw [SSet.Edge.castEndpoints_edge]
      exact hdeg.symm
    rw [← hcast]
    exact (edgeIsEquivalence_id ((edgeSourceFiberTarget Q x).app (op ⦋0⦌) z)).castEndpoints _ _
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- Naturality of `underSliceToEdgeSourceFiber` with respect to `p : X ⟶ Y`. -/
lemma underSliceToEdgeSourceFiber_naturality {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    underSliceMap p x ≫ underSliceToEdgeSourceFiber Y (p.app (op ⦋0⦌) x) =
      underSliceToEdgeSourceFiber X x ≫ edgeSourceFiberMap p x := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · dsimp only [underSliceToEdgeSourceFiber, edgeSourceFiberMap]
    rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      ← Category.assoc, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; rcases U with ⟨m⟩
    apply ConcreteCategory.hom_ext; intro z
    rcases z with ⟨t, u⟩
    change (underSliceSimplexToCone Y (p.app (op ⦋0⦌) x)
        ((underSliceMap p x).app (op m) u)).app (op m)
        ((leftConeCollapseMap m.len).app (op m) (t, SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
      p.app (op m) ((underSliceSimplexToCone X x u).app (op m)
        ((leftConeCollapseMap m.len).app (op m) (t, SSet.stdSimplex.objEquiv.symm (𝟙 m))))
    have hcone : underSliceSimplexToCone Y (p.app (op ⦋0⦌) x)
        ((underSliceMap p x).app (op m) u) =
        underSliceSimplexToCone X x u ≫ p := by
      let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
      dsimp only [underSliceSimplexToCone]
      rw [show SSet.yonedaEquiv.symm ((underSliceMap p x).app (op m) u) =
          SSet.yonedaEquiv.symm u ≫ underSliceMap p x by
        apply SSet.yonedaEquiv.injective; simp [SSet.yonedaEquiv_comp]]
      rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
      rw [Functor.map_comp]
      have hR : forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Y)
            (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
            (underSliceMap p x)).1 =
          forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ p := by
        unfold underSliceMap
        rw [Equiv.apply_symm_apply]
        exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
      rw [hR, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Category.assoc]
      congr 1
      have h1 := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0
        (emptyAugmentation.{u}.obj X)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
        (SSet.yonedaEquiv.symm u) (𝟙 (underSlice X x))
      simp only [Category.comp_id] at h1
      have h2 := (congrArg forgetAugmentation.{u}.map h1).symm
      rw [Functor.map_comp] at h2
      exact h2
    rw [hcone]
    rfl

/-- For any left fibration `p : X ⟶ Y` between quasicategories and vertex `x : X _⦋0⦌`,
`underSliceMap p x : underSlice X x ⟶ underSlice Y (p x)` is a bicategorical equivalence. -/
theorem underSliceMap_isBicategoricalEquivalence_of_leftFibration
    {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (p : X ⟶ Y) [LeftFibration p] (x : X _⦋0⦌) :
    haveI : SSet.Quasicategory (underSlice X x) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection X x)
    haveI : SSet.Quasicategory (underSlice Y (p.app (op ⦋0⦌) x)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection Y (p.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceMap p x) :
        (⟨underSlice X x, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨underSlice Y (p.app (op ⦋0⦌) x), inferInstance⟩) := by
  have : SSet.Quasicategory (underSlice X x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection X x)
  have : SSet.Quasicategory (underSlice Y (p.app (op ⦋0⦌) x)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection Y (p.app (op ⦋0⦌) x))
  have : SSet.Quasicategory (edgeSourceFiber X x) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget X x)
  have : SSet.Quasicategory (edgeSourceFiber Y (p.app (op ⦋0⦌) x)) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget Y (p.app (op ⦋0⦌) x))
  let fU : (⟨underSlice X x, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSlice Y (p.app (op ⦋0⦌) x), inferInstance⟩ :=
    ObjectProperty.homMk (underSliceMap p x)
  let hX : (⟨underSlice X x, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨edgeSourceFiber X x, inferInstance⟩ :=
    ObjectProperty.homMk (underSliceToEdgeSourceFiber X x)
  let hY : (⟨underSlice Y (p.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨edgeSourceFiber Y (p.app (op ⦋0⦌) x), inferInstance⟩ :=
    ObjectProperty.homMk (underSliceToEdgeSourceFiber Y (p.app (op ⦋0⦌) x))
  let fE : (⟨edgeSourceFiber X x, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨edgeSourceFiber Y (p.app (op ⦋0⦌) x), inferInstance⟩ :=
    ObjectProperty.homMk (edgeSourceFiberMap p x)
  have hhX : IsBicategoricalEquivalence hX :=
    underSliceToEdgeSourceFiber_isBicategoricalEquivalence X x
  have hhY : IsBicategoricalEquivalence hY :=
    underSliceToEdgeSourceFiber_isBicategoricalEquivalence Y (p.app (op ⦋0⦌) x)
  have hfE : IsBicategoricalEquivalence fE :=
    monoRLP_isBicategoricalEquivalence fE (edgeSourceFiberMap_mem_monomorphisms_rlp p x)
  have hsq : fU ≫ hY = hX ≫ fE := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact underSliceToEdgeSourceFiber_naturality p x
  exact IsBicategoricalEquivalence.of_comp_right hhY (by rw [hsq]; exact hhX.comp hfE)

private lemma underSliceMap_comp_eq
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) =
      underSliceMap (f ≫ g) x := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
    (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm
      ((f ≫ g).app (op ⦋0⦌) x)))).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
  have hR : ∀ {A B : SSet.{u}} (h : A ⟶ B) (a : A _⦋0⦌),
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
          (underSlice A a) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (h.app (op ⦋0⦌) a))))
          (underSliceMap h a)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone A a).1 ≫ h := by
    intro A B h a
    unfold underSliceMap
    rw [Equiv.apply_symm_apply]
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  rw [Functor.map_comp, hR (f ≫ g) x]
  have hRg : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
        (underSlice Y (f.app (op ⦋0⦌) x))
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm ((f ≫ g).app (op ⦋0⦌) x))))
        (underSliceMap g (f.app (op ⦋0⦌) x))).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone Y (f.app (op ⦋0⦌) x)).1 ≫ g :=
    hR g (f.app (op ⦋0⦌) x)
  rw [hRg, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ g) ?_
  have h1 := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0
    (emptyAugmentation.{u}.obj Y)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x)))
    (underSliceMap f x) (𝟙 (underSlice Y (f.app (op ⦋0⦌) x)))
  simp only [Category.comp_id] at h1
  have h2 := congrArg forgetAugmentation.{u}.map h1
  rw [Functor.map_comp] at h2
  exact h2.symm.trans (hR f x)

/-- **Initial-object recognition for left fibrations (Theorem A)**:
Given left fibrations `p₁ : E₁ ⟶ B` and `p₂ : E₂ ⟶ B` over a quasicategory `B` and a map
`α : E₁ ⟶ E₂` over `B` (`α ≫ p₂ = p₁`), if `e₁ : E₁ _⦋0⦌` and `α(e₁) : E₂ _⦋0⦌` are initial
(their under-slice projections are bicategorical equivalences), then `α` is a bicategorical
equivalence. -/
theorem leftFibrationMap_isBicategoricalEquivalence_of_initial
    {E₁ E₂ B : SSet.{u}} [SSet.Quasicategory B]
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} [LeftFibration p₁] [LeftFibration p₂]
    (α : E₁ ⟶ E₂) (hα : α ≫ p₂ = p₁) (e₁ : E₁ _⦋0⦌)
    (hinit₁ :
      haveI : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
      haveI : SSet.Quasicategory (underSlice E₁ e₁) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E₁ e₁)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E₁ e₁) :
          (⟨underSlice E₁ e₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₁, inferInstance⟩))
    (hinit₂ :
      haveI : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
      haveI : SSet.Quasicategory (underSlice E₂ (α.app (op ⦋0⦌) e₁)) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection E₂ (α.app (op ⦋0⦌) e₁))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection E₂ (α.app (op ⦋0⦌) e₁)) :
          (⟨underSlice E₂ (α.app (op ⦋0⦌) e₁), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨E₂, inferInstance⟩)) :
    haveI : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
    haveI : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk α :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) := by
  have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  have : SSet.Quasicategory (underSlice E₁ e₁) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E₁ e₁)
  have : SSet.Quasicategory (underSlice E₂ (α.app (op ⦋0⦌) e₁)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E₂ (α.app (op ⦋0⦌) e₁))
  have : SSet.Quasicategory (underSlice B (p₁.app (op ⦋0⦌) e₁)) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection B (p₁.app (op ⦋0⦌) e₁))
  have hb_eq : p₂.app (op ⦋0⦌) (α.app (op ⦋0⦌) e₁) = p₁.app (op ⦋0⦌) e₁ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hα (op ⦋0⦌)) e₁
  have : SSet.Quasicategory (underSlice B (p₂.app (op ⦋0⦌) (α.app (op ⦋0⦌) e₁))) :=
    SSet.quasicategory_of_innerFibration
      (underSliceProjection B (p₂.app (op ⦋0⦌) (α.app (op ⦋0⦌) e₁)))
  let uα : (⟨underSlice E₁ e₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSlice E₂ (α.app (op ⦋0⦌) e₁), inferInstance⟩ :=
    ObjectProperty.homMk (underSliceMap α e₁)
  let up₂ : (⟨underSlice E₂ (α.app (op ⦋0⦌) e₁), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSlice B (p₂.app (op ⦋0⦌) (α.app (op ⦋0⦌) e₁)), inferInstance⟩ :=
    ObjectProperty.homMk (underSliceMap p₂ (α.app (op ⦋0⦌) e₁))
  let hup₁ : IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceMap p₁ e₁) :
        (⟨underSlice E₁ e₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨underSlice B (p₁.app (op ⦋0⦌) e₁), inferInstance⟩) :=
    underSliceMap_isBicategoricalEquivalence_of_leftFibration p₁ e₁
  have hup₂ : IsBicategoricalEquivalence up₂ :=
    underSliceMap_isBicategoricalEquivalence_of_leftFibration p₂ (α.app (op ⦋0⦌) e₁)
  have hcomp_eq : uα ≫ up₂ =
      (ObjectProperty.homMk (underSliceMap p₁ e₁) :
        (⟨underSlice E₁ e₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨underSlice B (p₁.app (op ⦋0⦌) e₁), inferInstance⟩) ≫
        (eqToIso (congrArg (fun b ↦ (⟨underSlice B b,
          SSet.quasicategory_of_innerFibration (underSliceProjection B b)⟩ : SSet.QCat.{u}))
            hb_eq.symm)).hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change underSliceMap α e₁ ≫ underSliceMap p₂ (α.app (op ⦋0⦌) e₁) =
      underSliceMap p₁ e₁ ≫ _
    rw [underSliceMap_comp_eq]
    subst hα
    simp
  have huα : IsBicategoricalEquivalence uα := by
    apply IsBicategoricalEquivalence.of_comp_right hup₂
    rw [hcomp_eq]
    refine hup₁.comp ?_
    let eIso := eqToIso (congrArg (fun b ↦ (⟨underSlice B b,
      SSet.quasicategory_of_innerFibration (underSliceProjection B b)⟩ : SSet.QCat.{u}))
        hb_eq.symm)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso eIso.hom_inv_id.symm) (eqToIso eIso.inv_hom_id), rfl⟩
  let q₁ : (⟨underSlice E₁ e₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₁, inferInstance⟩ :=
    ObjectProperty.homMk (underSliceProjection E₁ e₁)
  let q₂ : (⟨underSlice E₂ (α.app (op ⦋0⦌) e₁), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨E₂, inferInstance⟩ :=
    ObjectProperty.homMk (underSliceProjection E₂ (α.app (op ⦋0⦌) e₁))
  let αQ : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩ :=
    ObjectProperty.homMk α
  have hsq : q₁ ≫ αQ = uα ≫ q₂ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (underSliceMap_comp_projection α e₁).symm
  exact IsBicategoricalEquivalence.of_comp_left hinit₁ (by rw [hsq]; exact huα.comp hinit₂)

end LeftFibrationInitialRecognition

/-! ## Section 2: Contraction homotopies and localization preservation of initial objects -/

section ContractionAndInitialObjects

/-- Pointwise maximum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def maxDeltaOne : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ max (SSet.stdSimplex.asOrderHom p.1 i) (SSet.stdSimplex.asOrderHom p.2 i),
         fun i j hij ↦ max_le_max
          (SSet.stdSimplex.monotone_apply p.1 hij)
          (SSet.stdSimplex.monotone_apply p.2 hij)⟩)
  naturality U V α := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro i
    rfl

/-- Any homotopy `K : Δ[1] ⊗ edgeSourceFiber E e₀ ⟶ edgeSourceFiber E e₀` that is fiberwise over
`E` (i.e. `K ≫ edgeSourceFiberTarget E e₀ = snd ≫ edgeSourceFiberTarget E e₀`) has equivalence
components at every vertex. -/
private lemma edgeSourceFiberTarget_fiberwiseHomotopy_equiv
    {E : SSet.{u}} [SSet.Quasicategory E] (e₀ : E _⦋0⦌)
    (K : (Δ[1] : SSet.{u}) ⊗ edgeSourceFiber E e₀ ⟶ edgeSourceFiber E e₀)
    (hKp : K ≫ edgeSourceFiberTarget E e₀ =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (edgeSourceFiber E e₀) ≫
        edgeSourceFiberTarget E e₀)
    (z : (edgeSourceFiber E e₀) _⦋0⦌) :
    haveI : SSet.Quasicategory (edgeSourceFiber E e₀) :=
      SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget E e₀)
    EdgeIsEquivalence (SSet.Edge.mk' (K.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        (edgeSourceFiber E e₀).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :
        ((Δ[1] : SSet.{u}) ⊗ edgeSourceFiber E e₀).obj (op ⦋1⦌)))) := by
  have : SSet.Quasicategory (edgeSourceFiber E e₀) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget E e₀)
  apply LeftFibration.edgeIsEquivalence_of_map (edgeSourceFiberTarget E e₀)
  let pt : ((Δ[1] : SSet.{u}) ⊗ edgeSourceFiber E e₀).obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      (edgeSourceFiber E e₀).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  have hdeg : ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget E e₀)).edge =
      (SSet.Edge.id ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)).edge := by
    have hproj : (edgeSourceFiberTarget E e₀).app (op ⦋1⦌) (K.app (op ⦋1⦌) pt) =
        (edgeSourceFiberTarget E e₀).app (op ⦋1⦌)
          ((edgeSourceFiber E e₀).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hKp (op ⦋1⦌)) pt
    have hnat : (edgeSourceFiberTarget E e₀).app (op ⦋1⦌)
          ((edgeSourceFiber E e₀).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) =
        E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z) :=
      ConcreteCategory.congr_hom
        ((edgeSourceFiberTarget E e₀).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) z
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change (edgeSourceFiberTarget E e₀).app (op ⦋1⦌) (K.app (op ⦋1⦌) pt) =
      E.map (SimplexCategory.σ (0 : Fin 1)).op
        ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)
    rw [hproj, hnat, hσ]
  have hcast :
      SSet.Edge.castEndpoints
        (by
          rw [← ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget E e₀)).src_eq,
            hdeg]
          exact (SSet.Edge.id ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)).src_eq)
        (by
          rw [← ((SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget E e₀)).tgt_eq,
            hdeg]
          exact (SSet.Edge.id ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)).tgt_eq)
        (SSet.Edge.id ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)) =
      (SSet.Edge.mk' (K.app (op ⦋1⦌) pt)).map (edgeSourceFiberTarget E e₀) := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    exact hdeg.symm
  rw [← hcast]
  exact (edgeIsEquivalence_id ((edgeSourceFiberTarget E e₀).app (op ⦋0⦌) z)).castEndpoints _ _

/-- A strict contraction homotopy `H : Δ[1] ⊗ E.obj ⟶ E.obj` from `const(e₀)` to `𝟙 E.obj`
fixing `e₀` strictly makes `edgeSourceFiberTarget E.obj e₀ : edgeSourceFiber E.obj e₀ ⟶ E.obj`
a bicategorical equivalence. -/
theorem edgeSourceFiberTarget_isBicategoricalEquivalence_of_strictContraction
    (E : SSet.QCat.{u}) (e₀ : E.obj _⦋0⦌)
    (H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H =
      SSet.const e₀)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H =
      𝟙 E.obj)
    (hbase : ((Δ[1] : SSet.{u}) ◁ endpointVertex E.obj e₀) ≫ H = SSet.const e₀) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory (edgeSourceFiber E.obj e₀) :=
      SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget E.obj e₀)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (edgeSourceFiberTarget E.obj e₀) :
        (⟨edgeSourceFiber E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory (edgeSourceFiber E.obj e₀) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget E.obj e₀)
  let QE : SSet.QCat.{u} := ⟨edgeSourceFiber E.obj e₀, inferInstance⟩
  let proj : QE ⟶ E := ObjectProperty.homMk (edgeSourceFiberTarget E.obj e₀)
  let Hcurry : E.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj E.obj := MonoidalClosed.curry H
  have hHcurry0 : Hcurry ≫ internalHomEdgeEval₀ E.obj =
      SSet.stdSimplex.isTerminalObj₀.from E.obj ≫ endpointVertex E.obj e₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have h0x := ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) x
    change (MonoidalClosed.uncurry Hcurry).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, x) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]
    exact h0x
  let sHom : E.obj ⟶ edgeSourceFiber E.obj e₀ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E.obj) Hcurry hHcurry0.symm
  let s : E ⟶ QE := ObjectProperty.homMk sHom
  have hsproj : s ≫ proj = 𝟙 E := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change sHom ≫ edgeSourceFiberTarget E.obj e₀ = 𝟙 E.obj
    dsimp only [sHom, edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [← Category.assoc, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have h1x := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) x
    change (MonoidalClosed.uncurry Hcurry).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, x) = x
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]
    exact h1x
  -- Helper: evaluate `edgeSourceFiberToHom` as `(t, u) ↦ f_u(t)`
  let evalF : (Δ[1] : SSet.{u}) ⊗ QE.obj ⟶ E.obj :=
    MonoidalClosed.uncurry (edgeSourceFiberToHom E.obj e₀)
  have hevalF_zero : ∀ (U : SimplexCategoryᵒᵖ) (u : QE.obj.obj U),
      evalF.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex0, u) =
      E.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op e₀ := by
    intro U u
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]
    change (edgeSourceFiberToHom E.obj e₀ ≫ internalHomEdgeEval₀ E.obj).app U u = _
    dsimp only [edgeSourceFiberToHom]
    rw [← pullback.condition (f := endpointVertex E.obj e₀) (g := internalHomEdgeEval₀ E.obj)]
    rfl
  have hevalF_one : ∀ (U : SimplexCategoryᵒᵖ) (u : QE.obj.obj U),
      evalF.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex1, u) =
      (edgeSourceFiberTarget E.obj e₀).app U u := by
    intro U u
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]
    rfl
  -- Diagonal endomorphism `d_fun : QE ⟶ QE` sending `f ↦ (t ↦ H(t, f(t)))`.
  let diagRaw : (Δ[1] : SSet.{u}) ⊗ QE.obj ⟶ E.obj :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) QE.obj) evalF ≫ H
  have hdiag0 : MonoidalClosed.curry diagRaw ≫ internalHomEdgeEval₀ E.obj =
      SSet.stdSimplex.isTerminalObj₀.from QE.obj ≫ endpointVertex E.obj e₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro u
    change (MonoidalClosed.uncurry (MonoidalClosed.curry diagRaw)).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, u) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change H.app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit,
          evalF.app U (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, u)) = _
    rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) _
  let dFun : QE ⟶ QE := ObjectProperty.homMk
    (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from QE.obj) (MonoidalClosed.curry diagRaw)
      hdiag0.symm)
  -- Coordinate projections on `Δ[1] ⊗ (Δ[1] ⊗ QE.obj)` with `(t, (r, u))`
  let projT : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ QE.obj) ⟶ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ QE.obj)
  let projR : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ QE.obj) ⟶ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ QE.obj) ≫
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) QE.obj
  let projU : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ QE.obj) ⟶ QE.obj :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ QE.obj) ≫
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) QE.obj
  -- Homotopy 1: `Ψ₁(t, (r, u)) = H(t, f_u(max(r, t)))` from `dFun` to `proj ≫ s`, fiberwise over `E`.
  let psi1Raw : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ QE.obj) ⟶ E.obj :=
    CartesianMonoidalCategory.lift projT
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift projR projT ≫ maxDeltaOne) projU ≫ evalF) ≫ H
  have hpsi1_0 : MonoidalClosed.curry psi1Raw ≫ internalHomEdgeEval₀ E.obj =
      SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ QE.obj) ≫ endpointVertex E.obj e₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry (MonoidalClosed.curry psi1Raw)).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, p) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change H.app U (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, _) = _
    rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) _
  let psi1 : (Δ[1] : SSet.{u}) ⊗ QE.obj ⟶ QE.obj :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (MonoidalClosed.curry psi1Raw) hpsi1_0.symm
  have hmax_zero : ∀ (U : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj U),
      maxDeltaOne.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex0, t) = t := by
    intro U t; apply SSet.stdSimplex.ext; intro i
    change max (0 : Fin 2) (SSet.stdSimplex.asOrderHom t i) = SSet.stdSimplex.asOrderHom t i
    exact max_eq_right (Fin.zero_le _)
  have hmax_one : ∀ (U : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj U),
      maxDeltaOne.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex1, t) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
    intro U t; apply SSet.stdSimplex.ext; intro i
    change max (1 : Fin 2) (SSet.stdSimplex.asOrderHom t i) = (1 : Fin 2)
    exact max_eq_left (Fin.le_last _)
  have hmax_one_right : ∀ (U : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj U),
      maxDeltaOne.app U (r, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        stdSimplex1Vertex1) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
    intro U r; apply SSet.stdSimplex.ext; intro i
    change max (SSet.stdSimplex.asOrderHom r i) (1 : Fin 2) = (1 : Fin 2)
    exact max_eq_right (Fin.le_last _)
  have hpsi1_start : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QE.obj) ≫
      psi1 = dFun.hom := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QE.obj) ≫
          psi1 ≫ pullback.snd _ _ =
        pullback.lift (SSet.stdSimplex.isTerminalObj₀.from QE.obj) (MonoidalClosed.curry diagRaw)
          hdiag0.symm ≫ pullback.snd _ _
      rw [pullback.lift_snd, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change H.app U (p.1, evalF.app U (maxDeltaOne.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, p.1),
        p.2)) = H.app U (p.1, evalF.app U (p.1, p.2))
      rw [hmax_zero]
  have hpsi1_end : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 QE.obj) ≫
      psi1 = (proj ≫ s).hom := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 QE.obj) ≫
          psi1 ≫ pullback.snd _ _ =
        edgeSourceFiberTarget E.obj e₀ ≫ sHom ≫ pullback.snd _ _
      rw [pullback.lift_snd, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change H.app U (p.1, evalF.app U (maxDeltaOne.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, p.1),
        p.2)) = H.app U (p.1, (edgeSourceFiberTarget E.obj e₀).app U p.2)
      rw [hmax_one, hevalF_one]
  have hpsi1_proj : psi1 ≫ edgeSourceFiberTarget E.obj e₀ =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) QE.obj ≫ edgeSourceFiberTarget E.obj e₀ := by
    dsimp only [psi1, edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [← Category.assoc, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry (MonoidalClosed.curry psi1Raw)).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, p) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change H.app U (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit,
      evalF.app U (maxDeltaOne.app U (p.1,
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit), p.2)) = _
    rw [hv, hmax_one_right, hevalF_one]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) _
  -- Homotopy 2: `Ψ₂(t, (r, u)) = H(max(r, t), f_u(t))` from `dFun` to `𝟙 QE`, fiberwise over `E`.
  let psi2Raw : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ QE.obj) ⟶ E.obj :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift projR projT ≫ maxDeltaOne)
      (CartesianMonoidalCategory.lift projT projU ≫ evalF) ≫ H
  have hpsi2_0 : MonoidalClosed.curry psi2Raw ≫ internalHomEdgeEval₀ E.obj =
      SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ QE.obj) ≫ endpointVertex E.obj e₀ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry (MonoidalClosed.curry psi2Raw)).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, p) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change H.app U (maxDeltaOne.app U (p.1,
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit),
      evalF.app U (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit,
        p.2)) = _
    rw [hv, hevalF_zero]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hbase U)
      ((maxDeltaOne.app U (p.1,
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0),
        SSet.stdSimplex.const 0 0 U) : ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U)
  let psi2 : (Δ[1] : SSet.{u}) ⊗ QE.obj ⟶ QE.obj :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (MonoidalClosed.curry psi2Raw) hpsi2_0.symm
  have hpsi2_start : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QE.obj) ≫
      psi2 = dFun.hom := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 QE.obj) ≫
          psi2 ≫ pullback.snd _ _ =
        pullback.lift (SSet.stdSimplex.isTerminalObj₀.from QE.obj) (MonoidalClosed.curry diagRaw)
          hdiag0.symm ≫ pullback.snd _ _
      rw [pullback.lift_snd, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change H.app U (maxDeltaOne.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, p.1),
        evalF.app U (p.1, p.2)) = H.app U (p.1, evalF.app U (p.1, p.2))
      rw [hmax_zero]
  have hpsi2_end : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 QE.obj) ≫
      psi2 = 𝟙 QE.obj := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [psi2]; rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change H.app U (maxDeltaOne.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, p.1),
        evalF.app U (p.1, p.2)) = evalF.app U (p.1, p.2)
      rw [hmax_one]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) _
  have hpsi2_proj : psi2 ≫ edgeSourceFiberTarget E.obj e₀ =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) QE.obj ≫ edgeSourceFiberTarget E.obj e₀ := by
    dsimp only [psi2, edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [← Category.assoc, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change (MonoidalClosed.uncurry (MonoidalClosed.curry psi2Raw)).app U
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, p) = _
    rw [MonoidalClosed.uncurry_curry]
    have hv : ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change H.app U (maxDeltaOne.app U (p.1,
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit),
      evalF.app U (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit,
        p.2)) = _
    rw [hv, hmax_one_right, hevalF_one]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) _
  let iso1 : @Iso (QE ⟶ QE) (SSet.QCat.bicategory.homCategory QE QE) dFun (proj ≫ s) :=
    homotopyToTwoIso psi1 hpsi1_start hpsi1_end
      (edgeSourceFiberTarget_fiberwiseHomotopy_equiv e₀ psi1 hpsi1_proj)
  let iso2 : @Iso (QE ⟶ QE) (SSet.QCat.bicategory.homCategory QE QE) dFun (𝟙 QE) :=
    homotopyToTwoIso psi2 hpsi2_start hpsi2_end
      (edgeSourceFiberTarget_fiberwiseHomotopy_equiv e₀ psi2 hpsi2_proj)
  let unit : @Iso (QE ⟶ QE) (SSet.QCat.bicategory.homCategory QE QE) (𝟙 QE) (proj ≫ s) :=
    @Iso.trans _ (SSet.QCat.bicategory.homCategory QE QE) _ _ _ iso2.symm iso1
  let counit : @Iso (E ⟶ E) (SSet.QCat.bicategory.homCategory E E) (s ≫ proj) (𝟙 E) :=
    eqToIso hsproj
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- A strict contraction homotopy `H : Δ[1] ⊗ E.obj ⟶ E.obj` makes `underSliceProjection E.obj e₀`
a bicategorical equivalence. -/
theorem underSliceProjection_isBicategoricalEquivalence_of_strictContraction
    (E : SSet.QCat.{u}) (e₀ : E.obj _⦋0⦌)
    (H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H =
      SSet.const e₀)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H =
      𝟙 E.obj)
    (hbase : ((Δ[1] : SSet.{u}) ◁ endpointVertex E.obj e₀) ≫ H = SSet.const e₀) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory (underSlice E.obj e₀) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj e₀)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj e₀) :
        (⟨underSlice E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory (underSlice E.obj e₀) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection E.obj e₀)
  have : SSet.Quasicategory (edgeSourceFiber E.obj e₀) :=
    SSet.quasicategory_of_innerFibration (edgeSourceFiberTarget E.obj e₀)
  have h1' := underSliceToEdgeSourceFiber_isBicategoricalEquivalence E.obj e₀
  have h2' := edgeSourceFiberTarget_isBicategoricalEquivalence_of_strictContraction
    E e₀ H h0 h1 hbase
  have hcomp :
      ((ObjectProperty.homMk (underSliceToEdgeSourceFiber E.obj e₀) :
          (⟨underSlice E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨edgeSourceFiber E.obj e₀, inferInstance⟩) ≫
        (ObjectProperty.homMk (edgeSourceFiberTarget E.obj e₀) :
          (⟨edgeSourceFiber E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E)) =
      (ObjectProperty.homMk (underSliceProjection E.obj e₀) :
        (⟨underSlice E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact underSliceToEdgeSourceFiber_target E.obj e₀
  rw [← hcomp]
  exact h1'.comp h2'

private lemma delta1_app_eq_const0 {X : SSet.{u}} (U : SimplexCategoryᵒᵖ)
    (z : (Δ[0] : SSet.{u}).obj U) (x : X.obj U) :
    (SSet.stdSimplex.δ (1 : Fin 2)).app U z = (SSet.const stdSimplex1Vertex0).app U x := by
  apply SSet.stdSimplex.ext; intro i
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom z i) = (0 : Fin 2)
  rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom z i)]
  rfl

private lemma delta0_app_eq_const1 {X : SSet.{u}} (U : SimplexCategoryᵒᵖ)
    (z : (Δ[0] : SSet.{u}).obj U) (x : X.obj U) :
    (SSet.stdSimplex.δ (0 : Fin 2)).app U z = (SSet.const stdSimplex1Vertex1).app U x := by
  apply SSet.stdSimplex.ext; intro i
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom z i) = (1 : Fin 2)
  rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom z i)]
  rfl

/-- Given an equivalence edge `e : SSet.Edge e₀ e₀` in a quasicategory `E`, produce a `2`-simplex
`σBase : Δ[2] ⟶ E` whose `d₀`-face is `e`, whose `d₁`-face is `const e₀`, and whose `d₂`-face
starts and ends at `e₀`. -/
private lemma equivalenceInterval_invCompTriangle
    {E : SSet.{u}} [SSet.Quasicategory E] {e₀ : E _⦋0⦌}
    (e : SSet.Edge e₀ e₀) (he : EdgeIsEquivalence e) :
    ∃ σBase : (Δ[2] : SSet.{u}) ⟶ E,
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σBase = SSet.yonedaEquiv.symm e.edge ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ σBase = SSet.const e₀ := by
  let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence e he
  let φ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E := ext.map
  let fBack : equivalenceIntervalOne.{u} ⟶ equivalenceIntervalZero.{u} :=
    inv equivalenceIntervalForward.{u}
  let σBaseSimplex : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
    ComposableArrows.mk₂ fBack equivalenceIntervalForward.{u}
  let σBase : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm σBaseSimplex ≫ φ
  refine ⟨σBase, ?_, ?_⟩
  · have hface : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σBaseSimplex =
        equivalenceIntervalInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, equivalenceIntervalInclusion, Equiv.apply_symm_apply]
      exact ComposableArrows.ext
        (fun i ↦ by fin_cases i <;> rfl)
        (fun i hi ↦ by exact PUnit.ext _ _)
    rw [← Category.assoc, hface]
    exact ext.restrict
  · let v1 : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌ :=
      CategoryTheory.nerveEquiv.symm equivalenceIntervalOne.{u}
    have hface : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σBaseSimplex =
        SSet.const v1 := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext
        (fun i ↦ by fin_cases i <;> rfl)
        (fun i hi ↦ by exact PUnit.ext _ _)
    have hv1 : φ.app (op ⦋0⦌) v1 = e₀ := by
      have hr := congrArg (fun g ↦ g.app (op ⦋0⦌) stdSimplex1Vertex1) ext.restrict
      have h1_inc : equivalenceIntervalInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1 = v1 :=
        ComposableArrows.ext
          (fun i ↦ by fin_cases i; rfl)
          (fun i hi ↦ by exact PUnit.ext _ _)
      change φ.app (op ⦋0⦌) (equivalenceIntervalInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1) =
        (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 at hr
      rw [h1_inc] at hr
      have h1_e : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 =
          E.map (SimplexCategory.δ (0 : Fin 2)).op e.edge := by
        have hconst : SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} =
            SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
        change E.map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op e.edge = _
        rw [hconst]
      exact hr.trans (h1_e.trans e.tgt_eq)
    rw [← Category.assoc, hface, SSet.const_comp, hv1]

private lemma mono_endpointVertex {X : SSet.{u}} (x : X _⦋0⦌) :
    Mono (endpointVertex X x) := by
  refine ⟨fun {Z} a b _ ↦ ?_⟩
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext a b

private lemma stdSimplex_δ1_comp_δ1 :
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.δ (1 : Fin 3) =
    SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1; ext i; fin_cases i; rfl

private lemma stdSimplex_δ0_comp_δ1 :
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.δ (1 : Fin 3) =
    SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1

private lemma stdSimplex_δ0_comp_δ2 :
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.δ (2 : Fin 3) =
    SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
    SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1; ext i; fin_cases i; rfl

private lemma edgeIsEquivalence_of_edge_eq' {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    {e : SSet.Edge x y} {e' : SSet.Edge x' y'} (h : e.edge = e'.edge)
    (he : EdgeIsEquivalence e) : EdgeIsEquivalence e' := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (X.δ (1 : Fin 2)) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ (0 : Fin 2)) h).trans e'.tgt_eq)
  subst hx; subst hy
  have : e = e' := SSet.Edge.ext h
  exact this ▸ he

private lemma uncurry_comp_whisker_pre
    {A B C Q : SSet.{u}} (f : C ⟶ (ihom B).obj Q) (i : A ⟶ B) :
    MonoidalClosed.uncurry (f ≫ (MonoidalClosed.pre i).app Q) =
      (i ▷ C) ≫ MonoidalClosed.uncurry f :=
  MonoidalClosed.uncurry_pre_app Q f i

private lemma yonedaEquiv_δ_comp_symm {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (x : X _⦋n + 1⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x) =
      X.δ i x := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
  rfl

private lemma homotopy_from_edge_zero
    {X Y : SSet.{u}} {f g : X ⟶ Y}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g))) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫
      ((β_ (Δ[1] : SSet.{u}) X).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)) = f := by
  have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp_symm, Equiv.apply_symm_apply]
    exact e.src_eq
  have h0u := congrArg MonoidalClosed.uncurry h0
  rw [MonoidalClosed.uncurry_natural_left] at h0u
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h0u U)
    ((x, SSet.stdSimplex.const 0 0 U) : (X ⊗ (Δ[0] : SSet.{u})).obj U)
  change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)).app U
      (x, (SSet.const stdSimplex1Vertex0).app U x) = f.app U x
  rw [← delta1_app_eq_const0 U (SSet.stdSimplex.const 0 0 U) x]
  refine hpt.trans ?_
  change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
    (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)))).app U
    (x, SSet.stdSimplex.const 0 0 U) = f.app U x
  have hsimp : SSet.yonedaEquiv.symm
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply (SSet.unitHomEquiv ((ihom X).obj Y)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p
    rfl
  rw [hsimp, MonoidalClosed.uncurry_curry]
  rfl

private lemma homotopy_from_edge_one
    {X Y : SSet.{u}} {f g : X ⟶ Y}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g))) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫
      ((β_ (Δ[1] : SSet.{u}) X).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)) = g := by
  have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g)) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp_symm, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have h1u := congrArg MonoidalClosed.uncurry h1
  rw [MonoidalClosed.uncurry_natural_left] at h1u
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h1u U)
    ((x, SSet.stdSimplex.const 0 0 U) : (X ⊗ (Δ[0] : SSet.{u})).obj U)
  change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)).app U
      (x, (SSet.const stdSimplex1Vertex1).app U x) = g.app U x
  rw [← delta0_app_eq_const1 U (SSet.stdSimplex.const 0 0 U) x]
  refine hpt.trans ?_
  have hsimp : SSet.yonedaEquiv.symm
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' g)) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ g) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply (SSet.unitHomEquiv ((ihom X).obj Y)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p
    rfl
  rw [hsimp, MonoidalClosed.uncurry_curry]
  rfl

/-- Any contraction homotopy `H : Δ[1] ⊗ E.obj ⟶ E.obj` from `SSet.const e₀` to `𝟙 E.obj`
whose component at `e₀` is an equivalence edge can be rectified (by lifting `Λ[2, 1] ↪ Δ[2]`
against the inner fibration `ev_{e₀} : E^E ⟶ E`) to a strict contraction fixing `e₀`. -/
theorem exists_strictContraction_of_contractionEdge
    (E : SSet.QCat.{u}) (e₀ : E.obj _⦋0⦌)
    (H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H =
      SSet.const e₀)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H =
      𝟙 E.obj)
    (hbaseEquiv :
      EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀) :
          ((Δ[1] : SSet.{u}) ⊗ E.obj).obj (op ⦋1⦌))))) :
    ∃ H' : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj,
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H' =
        SSet.const e₀ ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H' =
        𝟙 E.obj ∧
      ((Δ[1] : SSet.{u}) ◁ endpointVertex E.obj e₀) ≫ H' = SSet.const e₀ := by
  have : SSet.Quasicategory E.obj := E.property
  let pt₁ : ((Δ[1] : SSet.{u}) ⊗ E.obj).obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀)
  have hsrc : E.obj.δ (1 : Fin 2) (H.app (op ⦋1⦌) pt₁) = e₀ := by
    have hnat : H.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ E.obj).map (SimplexCategory.δ (1 : Fin 2)).op pt₁) =
        E.obj.δ (1 : Fin 2) (H.app (op ⦋1⦌) pt₁) :=
      ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (1 : Fin 2)).op) pt₁
    rw [← hnat]
    have hpt : ((Δ[1] : SSet.{u}) ⊗ E.obj).map (SimplexCategory.δ (1 : Fin 2)).op pt₁ =
        ((SSet.const stdSimplex1Vertex0).app (op ⦋0⦌) e₀, e₀) := by
      apply Prod.ext
      · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      · change E.obj.map (SimplexCategory.δ (1 : Fin 2)).op
            (E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀) = e₀
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by
            ext i; fin_cases i; rfl, op_id, CategoryTheory.Functor.map_id]
        rfl
    rw [hpt]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) e₀).trans (by
      change E.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op e₀ = e₀
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl)
  have htgt : E.obj.δ (0 : Fin 2) (H.app (op ⦋1⦌) pt₁) = e₀ := by
    have hnat : H.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ E.obj).map (SimplexCategory.δ (0 : Fin 2)).op pt₁) =
        E.obj.δ (0 : Fin 2) (H.app (op ⦋1⦌) pt₁) :=
      ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (0 : Fin 2)).op) pt₁
    rw [← hnat]
    have hpt : ((Δ[1] : SSet.{u}) ⊗ E.obj).map (SimplexCategory.δ (0 : Fin 2)).op pt₁ =
        ((SSet.const stdSimplex1Vertex1).app (op ⦋0⦌) e₀, e₀) := by
      apply Prod.ext
      · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      · change E.obj.map (SimplexCategory.δ (0 : Fin 2)).op
            (E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀) = e₀
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by
            ext i; fin_cases i; rfl, op_id, CategoryTheory.Functor.map_id]
        rfl
    rw [hpt]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) e₀
  let e : SSet.Edge e₀ e₀ := { edge := H.app (op ⦋1⦌) pt₁, src_eq := hsrc, tgt_eq := htgt }
  have he : EdgeIsEquivalence e :=
    edgeIsEquivalence_of_edge_eq' (e := SSet.Edge.mk' (H.app (op ⦋1⦌) pt₁)) rfl hbaseEquiv
  obtain ⟨σBase, hσ0, hσ1⟩ := equivalenceInterval_invCompTriangle e he
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ (ihom E.obj).obj E.obj :=
    MonoidalClosed.curry
      (CartesianMonoidalCategory.snd E.obj (Δ[1] : SSet.{u}) ≫
        SSet.stdSimplex.δ (2 : Fin 3) ≫ σBase)
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ (ihom E.obj).obj E.obj :=
    MonoidalClosed.curry ((β_ E.obj (Δ[1] : SSet.{u})).hom ≫ H)
  have hcompat : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    dsimp only [f₀₁, f₁₂]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h02 : (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫ σBase) =
        endpointVertex E.obj e₀ := by
      rw [← Category.assoc, stdSimplex_δ0_comp_δ2, Category.assoc, hσ0]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp_symm]
      refine e.src_eq.trans ?_
      change e₀ = E.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op e₀
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl
    have hl : ((E.obj ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫
        CartesianMonoidalCategory.snd E.obj (Δ[1] : SSet.{u}) ≫
        SSet.stdSimplex.δ (2 : Fin 3) ≫ σBase).app U p =
        (endpointVertex E.obj e₀).app U p.2 := by
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫ σBase).app U p.2 = _
      rw [h02]
    have hr : ((E.obj ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫
        (β_ E.obj (Δ[1] : SSet.{u})).hom ≫ H).app U p =
        (SSet.const e₀).app U p.1 := by
      change H.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2, p.1) = _
      rw [delta1_app_eq_const0 U p.2 p.1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    exact hl.trans hr.symm
  let hornMap : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ (ihom E.obj).obj E.obj :=
    SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat
  let bot : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj E.obj :=
    MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[2] : SSet.{u}) ≫ σBase)
  have : Mono (endpointVertex E.obj e₀) := mono_endpointVertex e₀
  have : SSet.InnerFibration ((MonoidalClosed.pre (endpointVertex E.obj e₀)).app E.obj) :=
    innerFibration_precomp_of_mono (endpointVertex E.obj e₀)
  have hface₀₁ : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hface₁₂ : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hsq : CommSq hornMap (SSet.horn.{u} 2 (1 : Fin 3)).ι
      ((MonoidalClosed.pre (endpointVertex E.obj e₀)).app E.obj) bot := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, ← Category.assoc, hface₀₁]
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_comp_whisker_pre, MonoidalClosed.uncurry_natural_left]
      dsimp only [f₀₁, bot]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      rfl
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, ← Category.assoc, hface₁₂]
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_comp_whisker_pre, MonoidalClosed.uncurry_natural_left]
      dsimp only [f₁₂, bot]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rcases p with ⟨p1, p2⟩
      change H.app U (p2, E.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op e₀) =
        (SSet.stdSimplex.δ (0 : Fin 3) ≫ σBase).app U p2
      rw [hσ0]
      change _ = E.obj.map (SSet.stdSimplex.objEquiv p2).op (H.app (op ⦋1⦌) pt₁)
      have hnat : H.app U (((Δ[1] : SSet.{u}) ⊗ E.obj).map (SSet.stdSimplex.objEquiv p2).op pt₁) =
          E.obj.map (SSet.stdSimplex.objEquiv p2).op (H.app (op ⦋1⦌) pt₁) :=
        ConcreteCategory.congr_hom (H.naturality (SSet.stdSimplex.objEquiv p2).op) pt₁
      rw [← hnat]
      congr 1
      apply Prod.ext
      · apply SSet.stdSimplex.ext; intro i; rfl
      · change E.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op e₀ =
          E.obj.map (SSet.stdSimplex.objEquiv p2).op
            (E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀)
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        congr 2
  have : HasLiftingProperty (SSet.horn.{u} 2 (1 : Fin 3)).ι
      ((MonoidalClosed.pre (endpointVertex E.obj e₀)).app E.obj) :=
    SSet.InnerFibration.mem (SSet.horn.{u} 2 (1 : Fin 3)).ι
      (SSet.horn_ι_mem_innerHornInclusions
        (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2))
  let σLift : (Δ[2] : SSet.{u}) ⟶ (ihom E.obj).obj E.obj := hsq.lift
  have hσLift2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σLift = f₀₁ := by
    rw [← hface₀₁, Category.assoc, hsq.fac_left]
    exact SSet.horn₂₁.isPushout.inl_desc _ _ _
  have hσLift0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σLift = f₁₂ := by
    rw [← hface₁₂, Category.assoc, hsq.fac_left]
    exact SSet.horn₂₁.isPushout.inr_desc _ _ _
  let H' : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj :=
    (β_ (Δ[1] : SSet.{u}) E.obj).hom ≫ MonoidalClosed.uncurry (SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift)
  refine ⟨H', ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₁ := by
      rw [← Category.assoc, stdSimplex_δ1_comp_δ1, Category.assoc, hσLift2]
    have hδu := congrArg MonoidalClosed.uncurry hδ
    simp only [MonoidalClosed.uncurry_natural_left] at hδu
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hδu U)
      ((x, SSet.stdSimplex.const 0 0 U) : (E.obj ⊗ (Δ[0] : SSet.{u})).obj U)
    change (MonoidalClosed.uncurry (SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift)).app U
        (x, (SSet.const stdSimplex1Vertex0).app U x) = (SSet.const e₀).app U x
    rw [← delta1_app_eq_const0 U (SSet.stdSimplex.const 0 0 U) x]
    rw [MonoidalClosed.uncurry_natural_left]
    refine hpt.trans ?_
    dsimp only [f₀₁]
    rw [MonoidalClosed.uncurry_curry]
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫ σBase).app U
        (SSet.stdSimplex.const 0 0 U) = _
    rw [← Category.assoc, ← stdSimplex_δ1_comp_δ1, Category.assoc, hσ1]
    rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have hδ : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ f₁₂ := by
      rw [← Category.assoc, stdSimplex_δ0_comp_δ1, Category.assoc, hσLift0]
    have hδu := congrArg MonoidalClosed.uncurry hδ
    simp only [MonoidalClosed.uncurry_natural_left] at hδu
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hδu U)
      ((x, SSet.stdSimplex.const 0 0 U) : (E.obj ⊗ (Δ[0] : SSet.{u})).obj U)
    change (MonoidalClosed.uncurry (SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift)).app U
        (x, (SSet.const stdSimplex1Vertex1).app U x) = x
    rw [← delta0_app_eq_const1 U (SSet.stdSimplex.const 0 0 U) x]
    rw [MonoidalClosed.uncurry_natural_left]
    refine hpt.trans ?_
    dsimp only [f₁₂]
    rw [MonoidalClosed.uncurry_curry]
    change H.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), x) = x
    rw [delta0_app_eq_const1 U (SSet.stdSimplex.const 0 0 U) x]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) x
  · have hbase_eq : SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift ≫
        (MonoidalClosed.pre (endpointVertex E.obj e₀)).app E.obj =
        SSet.stdSimplex.δ (1 : Fin 3) ≫ bot := by
      rw [hsq.fac_right]
    have hbase_u := congrArg MonoidalClosed.uncurry hbase_eq
    rw [← Category.assoc, uncurry_comp_whisker_pre] at hbase_u
    simp only [MonoidalClosed.uncurry_natural_left] at hbase_u
    dsimp only [bot] at hbase_u
    rw [MonoidalClosed.uncurry_curry] at hbase_u
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hbase_u U)
      ((p.2, p.1) : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
    change (MonoidalClosed.uncurry (SSet.stdSimplex.δ (1 : Fin 3) ≫ σLift)).app U
        ((endpointVertex E.obj e₀).app U p.2, p.1) =
      E.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op e₀
    rw [MonoidalClosed.uncurry_natural_left]
    refine hpt.trans ?_
    change (SSet.stdSimplex.δ (1 : Fin 3) ≫ σBase).app U p.1 = _
    rw [hσ1]
    rfl

/-- Corollary: any contraction homotopy on `E` whose component at `e₀` is an equivalence edge
makes `underSliceProjection E.obj e₀` a bicategorical equivalence (i.e. `e₀` is initial in `E`). -/
theorem underSliceProjection_isBicategoricalEquivalence_of_contractionEdge
    (E : SSet.QCat.{u}) (e₀ : E.obj _⦋0⦌)
    (H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H =
      SSet.const e₀)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H =
      𝟙 E.obj)
    (hbaseEquiv :
      EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀) :
          ((Δ[1] : SSet.{u}) ⊗ E.obj).obj (op ⦋1⦌))))) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory (underSlice E.obj e₀) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj e₀)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj e₀) :
        (⟨underSlice E.obj e₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
  obtain ⟨H', h0', h1', hbase'⟩ :=
    exists_strictContraction_of_contractionEdge E e₀ H h0 h1 hbaseEquiv
  exact underSliceProjection_isBicategoricalEquivalence_of_strictContraction E e₀ H' h0' h1' hbase'

private lemma underSliceContraction_zero_lift
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (underSlice Q x)) ≫
      underSliceContraction Q x = SSet.const (underSliceBasepoint Q x) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro u
  have h0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceContraction_zero Q x) U)
    ((SSet.stdSimplex.const 0 0 U, u) : ((Δ[0] : SSet.{u}) ⊗ underSlice Q x).obj U)
  change (underSliceContraction Q x).app U ((SSet.const stdSimplex1Vertex0).app U u, u) = _
  rw [← delta1_app_eq_const0 U (SSet.stdSimplex.const 0 0 U) u]
  exact h0

private lemma underSliceContraction_basepoint
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ◁ endpointVertex (underSlice Q x) (underSliceBasepoint Q x)) ≫
      underSliceContraction Q x =
    SSet.const (underSliceBasepoint Q x) := by
  obtain ⟨Ψ, _, _, hΦΨ, _, _, _⟩ := exists_underSliceRetraction_and_homotopy Q x
  have hedge_base :
      ((Δ[1] : SSet.{u}) ◁ endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x)) ≫
        edgeSourceFiberContraction Q x =
      SSet.const (edgeSourceFiberBasepoint Q x) := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [edgeSourceFiberContraction]
      rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have hbp_eq : endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) =
          pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x))
            (by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl) := by
        apply SSet.yonedaEquiv.injective
        have h0id : SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) =
            SSet.stdSimplex.const 0 0 (op ⦋0⦌) := by
          apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
        change (edgeSourceFiber Q x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
            (edgeSourceFiberBasepoint Q x) =
          (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x)) _).app
            (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [h0id, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
          op_id, CategoryTheory.Functor.map_id]
        rfl
      have hbp_snd : endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) ≫
          edgeSourceFiberToHom Q x =
          MonoidalClosed.curry (SSet.const x) := by
        rw [hbp_eq]
        exact pullback.lift_snd _ _ _
      have hconst_snd :
          SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))
            (edgeSourceFiberBasepoint Q x) ≫ edgeSourceFiberToHom Q x =
          MonoidalClosed.curry (SSet.const x) := by
        have hfac : SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))
              (edgeSourceFiberBasepoint Q x) =
            SSet.stdSimplex.isTerminalObj₀.from _ ≫
              endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
        rw [hfac, Category.assoc, hbp_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
      change ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
          endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x))) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x) =
        MonoidalClosed.uncurry (SSet.const (edgeSourceFiberBasepoint Q x) ≫
          edgeSourceFiberToHom Q x)
      rw [hconst_snd, MonoidalClosed.uncurry_curry]
      have hbp_u := congrArg MonoidalClosed.uncurry hbp_snd
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hbp_u
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change (MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)).app U
        (minDeltaOne.app U (p.1, p.2.1),
          (endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x)).app U p.2.2) = _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hbp_u U)
        ((minDeltaOne.app U (p.1, p.2.1), p.2.2) :
          ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U)
  have hcomp :
      (((Δ[1] : SSet.{u}) ◁ endpointVertex (underSlice Q x) (underSliceBasepoint Q x)) ≫
        underSliceContraction Q x) ≫ underSliceToEdgeSourceFiber Q x =
      SSet.const (underSliceBasepoint Q x) ≫ underSliceToEdgeSourceFiber Q x := by
    have hmap : endpointVertex (underSlice Q x) (underSliceBasepoint Q x) ≫
        underSliceToEdgeSourceFiber Q x =
        endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) := by
      dsimp only [endpointVertex]
      rw [SSet.const_comp, underSliceBasepoint_map_toEdgeSourceFiber]
    rw [Category.assoc, underSliceContraction_comp_toEdgeSourceFiber, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hmap, hedge_base, SSet.const_comp,
      underSliceBasepoint_map_toEdgeSourceFiber]
  have hret := congrArg (· ≫ Ψ) hcomp
  simpa only [Category.assoc, hΦΨ, Category.comp_id] using hret

/-- The canonical basepoint `underSliceBasepoint Q x` is initial in `underSlice Q x`. -/
theorem underSliceBasepoint_initial
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    haveI : SSet.Quasicategory (underSlice Q x) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection Q x)
    haveI : SSet.Quasicategory (underSlice (underSlice Q x) (underSliceBasepoint Q x)) :=
      SSet.quasicategory_of_innerFibration
        (underSliceProjection (underSlice Q x) (underSliceBasepoint Q x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection (underSlice Q x) (underSliceBasepoint Q x)) :
        (⟨underSlice (underSlice Q x) (underSliceBasepoint Q x), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨underSlice Q x, inferInstance⟩) := by
  have : SSet.Quasicategory (underSlice Q x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection Q x)
  have : SSet.Quasicategory (underSlice (underSlice Q x) (underSliceBasepoint Q x)) :=
    SSet.quasicategory_of_innerFibration
      (underSliceProjection (underSlice Q x) (underSliceBasepoint Q x))
  exact underSliceProjection_isBicategoricalEquivalence_of_strictContraction
    ⟨underSlice Q x, inferInstance⟩ (underSliceBasepoint Q x) (underSliceContraction Q x)
    (underSliceContraction_zero_lift Q x) (underSliceContraction_one Q x)
    (underSliceContraction_basepoint Q x)

private lemma precomp_vertex_curry_eq
    {A E : SSet.{u}} (u : A ⟶ E) (f : E ⟶ E) :
    SSet.yonedaEquiv.symm ((internalHomPrecomp u E).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom E).obj E) (MonoidalClosed.curry' f))) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u}) ≫ u ≫ f) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  have h1 : SSet.yonedaEquiv.symm ((internalHomPrecomp u E).app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom E).obj E) (MonoidalClosed.curry' f))) =
      SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom E).obj E) (MonoidalClosed.curry' f)) ≫
        internalHomPrecomp u E := by
    apply SSet.yonedaEquiv.injective; simp
  rw [h1, internalHomPrecomp, uncurry_comp_whisker_pre]
  have hv : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom E).obj E) (MonoidalClosed.curry' f)) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst E (Δ[0] : SSet.{u}) ≫ f) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    apply (SSet.unitHomEquiv ((ihom E).obj E)).symm.injective
    rw [Equiv.symm_apply_apply]; apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p; rfl
  rw [hv, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p; rfl

/-- **Localization preserves initial objects (contraction form, Theorem B)**:
if `u : A ⟶ E` satisfies `MappingQuasicategoryLocalizationProperty W u`, and `A` admits a
contraction homotopy `HA : Δ[1] ⊗ A.obj ⟶ A.obj` from `const a₀` to `𝟙 A.obj` whose image under
`u` at `a₀` is an equivalence edge in `E`, then `u(a₀)` is initial in `E`. -/
theorem mappingLocalization_preserves_initial_of_contraction
    {A E : SSet.QCat.{u}} {W : EdgeMarking A.obj} (u : A ⟶ E)
    (hloc : MappingQuasicategoryLocalizationProperty W u)
    (a₀ : A.obj _⦋0⦌)
    (HA : (Δ[1] : SSet.{u}) ⊗ A.obj ⟶ A.obj)
    (hA0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A.obj) ≫ HA =
      SSet.const a₀)
    (hA1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A.obj) ≫ HA =
      𝟙 A.obj)
    (hAbase :
      EdgeIsEquivalence (SSet.Edge.mk' ((HA ≫ u.hom).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀) :
          ((Δ[1] : SSet.{u}) ⊗ A.obj).obj (op ⦋1⦌))))) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory (underSlice E.obj (u.hom.app (op ⦋0⦌) a₀)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj (u.hom.app (op ⦋0⦌) a₀))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj (u.hom.app (op ⦋0⦌) a₀)) :
        (⟨underSlice E.obj (u.hom.app (op ⦋0⦌) a₀), inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
  have : SSet.Quasicategory E.obj := E.property
  let e₀ : E.obj _⦋0⦌ := u.hom.app (op ⦋0⦌) a₀
  obtain ⟨d⟩ := hloc.universal E
  let : SSet.Quasicategory ((ihom E.obj).obj E.obj) := d.sourceQuasicategory
  let : SSet.Quasicategory (relativeInternalHom W E.obj : SSet.{u}) := d.targetQuasicategory
  have : (SSet.hoFunctor.map d.comparison).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence d.isEquivalence
  let v0 : ((ihom E.obj).obj E.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (SSet.const e₀ : E.obj ⟶ E.obj))
  let v1 : ((ihom E.obj).obj E.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (𝟙 E.obj))
  let ηA_map : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj E.obj :=
    MonoidalClosed.curry ((β_ A.obj (Δ[1] : SSet.{u})).hom ≫ HA ≫ u.hom)
  have hηA0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ ηA_map =
      SSet.yonedaEquiv.symm ((internalHomPrecomp u.hom E.obj).app (op ⦋0⦌) v0) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [ηA_map]
    rw [MonoidalClosed.uncurry_curry]
    rw [precomp_vertex_curry_eq u.hom (SSet.const e₀), MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change u.hom.app U (HA.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2, p.1)) = _
    rw [delta1_app_eq_const0 U p.2 p.1]
    have h0p := ConcreteCategory.congr_hom (NatTrans.congr_app hA0 U) p.1
    change HA.app U ((SSet.const stdSimplex1Vertex0).app U p.1, p.1) = _ at h0p
    rw [h0p]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp a₀ u.hom) U) p.1
  have hηA1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ ηA_map =
      SSet.yonedaEquiv.symm ((internalHomPrecomp u.hom E.obj).app (op ⦋0⦌) v1) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [ηA_map]
    rw [MonoidalClosed.uncurry_curry]
    rw [precomp_vertex_curry_eq u.hom (𝟙 E.obj), MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change u.hom.app U (HA.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p.2, p.1)) =
      u.hom.app U p.1
    rw [delta0_app_eq_const1 U p.2 p.1]
    have h1p := ConcreteCategory.congr_hom (NatTrans.congr_app hA1 U) p.1
    change HA.app U ((SSet.const stdSimplex1Vertex1).app U p.1, p.1) = p.1 at h1p
    rw [h1p]
  have hηA0_pt : ((ihom A.obj).obj E.obj).δ (1 : Fin 2) (SSet.yonedaEquiv ηA_map) =
      (internalHomPrecomp u.hom E.obj).app (op ⦋0⦌) v0 := by
    have h0' := congrArg SSet.yonedaEquiv hηA0
    rw [Equiv.apply_symm_apply] at h0'
    exact (yonedaEquiv_δ_comp_symm (1 : Fin 2) (SSet.yonedaEquiv ηA_map)).symm.trans
      (by simpa only [Equiv.symm_apply_apply] using h0')
  have hηA1_pt : ((ihom A.obj).obj E.obj).δ (0 : Fin 2) (SSet.yonedaEquiv ηA_map) =
      (internalHomPrecomp u.hom E.obj).app (op ⦋0⦌) v1 := by
    have h1' := congrArg SSet.yonedaEquiv hηA1
    rw [Equiv.apply_symm_apply] at h1'
    exact (yonedaEquiv_δ_comp_symm (0 : Fin 2) (SSet.yonedaEquiv ηA_map)).symm.trans
      (by simpa only [Equiv.symm_apply_apply] using h1')
  have hmem : SSet.yonedaEquiv ηA_map ∈ (relativeInternalHom W E.obj).obj (op ⦋1⦌) := by
    intro i
    fin_cases i
    · change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
          (SSet.yonedaEquiv ηA_map)))
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) by
        ext j; fin_cases j; rfl]
      change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).δ (1 : Fin 2) (SSet.yonedaEquiv ηA_map)))
      rw [hηA0_pt, ← ConcreteCategory.congr_hom
        (NatTrans.congr_app d.comparison_comp_inclusion (op ⦋0⦌)) v0]
      have hp0 := (d.comparison.app (op ⦋0⦌) v0).property (0 : Fin 1)
      change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          ((d.comparison ≫ (relativeInternalHom W E.obj).ι).app (op ⦋0⦌) v0))) at hp0
      rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext j; fin_cases j; rfl,
        op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hp0
    · change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
          (SSet.yonedaEquiv ηA_map)))
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) by
        ext j; fin_cases j; rfl]
      change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).δ (0 : Fin 2) (SSet.yonedaEquiv ηA_map)))
      rw [hηA1_pt, ← ConcreteCategory.congr_hom
        (NatTrans.congr_app d.comparison_comp_inclusion (op ⦋0⦌)) v1]
      have hp1 := (d.comparison.app (op ⦋0⦌) v1).property (0 : Fin 1)
      change InvertsMarkedEdges W (internalHomVertexMap A.obj E.obj
        (((ihom A.obj).obj E.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          ((d.comparison ≫ (relativeInternalHom W E.obj).ι).app (op ⦋0⦌) v1))) at hp1
      rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext j; fin_cases j; rfl,
        op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hp1
  have hηR_src : ((relativeInternalHom W E.obj : SSet.{u}).δ (1 : Fin 2)
      (⟨SSet.yonedaEquiv ηA_map, hmem⟩ : (relativeInternalHom W E.obj).obj (op ⦋1⦌))) =
      d.comparison.app (op ⦋0⦌) v0 := by
    apply Subtype.ext
    change ((ihom A.obj).obj E.obj).δ (1 : Fin 2) (SSet.yonedaEquiv ηA_map) =
      (d.comparison ≫ (relativeInternalHom W E.obj).ι).app (op ⦋0⦌) v0
    rw [d.comparison_comp_inclusion]
    exact hηA0_pt
  have hηR_tgt : ((relativeInternalHom W E.obj : SSet.{u}).δ (0 : Fin 2)
      (⟨SSet.yonedaEquiv ηA_map, hmem⟩ : (relativeInternalHom W E.obj).obj (op ⦋1⦌))) =
      d.comparison.app (op ⦋0⦌) v1 := by
    apply Subtype.ext
    change ((ihom A.obj).obj E.obj).δ (0 : Fin 2) (SSet.yonedaEquiv ηA_map) =
      (d.comparison ≫ (relativeInternalHom W E.obj).ι).app (op ⦋0⦌) v1
    rw [d.comparison_comp_inclusion]
    exact hηA1_pt
  let ηR : SSet.Edge (d.comparison.app (op ⦋0⦌) v0) (d.comparison.app (op ⦋0⦌) v1) :=
    { edge := ⟨SSet.yonedaEquiv ηA_map, hmem⟩, src_eq := hηR_src, tgt_eq := hηR_tgt }
  obtain ⟨m, hm⟩ := Functor.Full.map_surjective (F := (SSet.hoFunctor.map d.comparison).toFunctor)
    (X := ⟨⟨v0⟩⟩) (Y := ⟨⟨v1⟩⟩)
    (edgeHomotopyClass ηR)
  let s := homotopyCategory_homMk_surjective_of_quasicategory m
  let ηE : SSet.Edge v0 v1 := SSet.Edge.ofTruncated s.choose
  have hηE_class : edgeHomotopyClass ηE = m := s.choose_spec
  let HE : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj :=
    (β_ (Δ[1] : SSet.{u}) E.obj).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ηE.edge)
  have hHE0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ HE =
      SSet.const e₀ :=
    homotopy_from_edge_zero ηE
  have hHE1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ HE =
      𝟙 E.obj :=
    homotopy_from_edge_one ηE
  refine underSliceProjection_isBicategoricalEquivalence_of_contractionEdge E e₀ HE hHE0 hHE1 ?_
  have hcomp_ev :
      d.comparison ≫ (relativeInternalHom W E.obj).ι ≫
        internalHomEvaluationAtVertex A.obj E.obj a₀ =
      internalHomEvaluationAtVertex E.obj E.obj e₀ := by
    rw [← Category.assoc, d.comparison_comp_inclusion]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
    change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f ≫
        internalHomPrecomp u.hom E.obj)).app U
      (A.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op a₀,
        SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = _
    rw [internalHomPrecomp, uncurry_comp_whisker_pre]
    change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
      (u.hom.app U (A.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op a₀),
        SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = _
    have hu_nat : u.hom.app U (A.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op a₀) =
        E.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op e₀ :=
      ConcreteCategory.congr_hom (u.hom.naturality (SimplexCategory.const U.unop ⦋0⦌ 0).op) a₀
    exact congrArg (fun z ↦ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
      ((z, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) :
        (E.obj ⊗ SSet.stdSimplex.obj U.unop).obj U)) hu_nat
  have hiso_R : IsIso (edgeHomotopyClass (ηR.map ((relativeInternalHom W E.obj).ι ≫
      internalHomEvaluationAtVertex A.obj E.obj a₀))) := by
    let ptA : ((Δ[1] : SSet.{u}) ⊗ A.obj).obj (op ⦋1⦌) :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀)
    have hedge : (ηR.map ((relativeInternalHom W E.obj).ι ≫
        internalHomEvaluationAtVertex A.obj E.obj a₀)).edge =
        (HA ≫ u.hom).app (op ⦋1⦌) ptA := by
      change (MonoidalClosed.uncurry ηA_map).app (op ⦋1⦌)
        (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
      dsimp only [ηA_map]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    exact edgeIsEquivalence_of_edge_eq'
      (e := SSet.Edge.mk' ((HA ≫ u.hom).app (op ⦋1⦌) ptA)) hedge.symm hAbase
  have hiso_E : EdgeIsEquivalence
      (ηE.map (internalHomEvaluationAtVertex E.obj E.obj e₀)) := by
    rw [← hcomp_ev]
    let g := (relativeInternalHom W E.obj).ι ≫ internalHomEvaluationAtVertex A.obj E.obj a₀
    have hmap : ηE.map (d.comparison ≫ g) = (ηE.map d.comparison).map g := by
      apply SSet.Edge.ext; rfl
    rw [hmap]
    change IsIso ((SSet.hoFunctor.map g).toFunctor.map (edgeHomotopyClass (ηE.map d.comparison)))
    have hcmp : edgeHomotopyClass (ηE.map d.comparison) = edgeHomotopyClass ηR := by
      change (SSet.hoFunctor.map d.comparison).toFunctor.map (edgeHomotopyClass ηE) = _
      rw [hηE_class, hm]
    rw [hcmp]
    exact hiso_R
  let ptE : ((Δ[1] : SSet.{u}) ⊗ E.obj).obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e₀)
  have hedgeE : (ηE.map (internalHomEvaluationAtVertex E.obj E.obj e₀)).edge =
      HE.app (op ⦋1⦌) ptE := by
    rfl
  exact edgeIsEquivalence_of_edge_eq' hedgeE hiso_E

/-- Every endomorphism of `underSliceBasepoint Q x` in `ho(underSlice Q x)` is the identity. -/
private lemma underSliceBasepoint_endomorphism_eq_id
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌)
    (m : homotopyObject (X := underSlice Q x) (underSliceBasepoint Q x) ⟶
      homotopyObject (X := underSlice Q x) (underSliceBasepoint Q x)) :
    m = 𝟙 _ := by
  have : SSet.Quasicategory (underSlice Q x) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection Q x)
  let u₀ := underSliceBasepoint Q x
  let s := homotopyCategory_homMk_surjective_of_quasicategory m
  let γ : SSet.Edge u₀ u₀ := SSet.Edge.ofTruncated s.choose
  have hγ : edgeHomotopyClass γ = m := s.choose_spec
  let K : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ underSlice Q x :=
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm γ.edge) ≫ underSliceContraction Q x
  let s₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
  let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
  let σ_low : (Δ[2] : SSet.{u}) ⟶ underSlice Q x := CartesianMonoidalCategory.lift s₁ s₀ ≫ K
  let σ_up : (Δ[2] : SSet.{u}) ⟶ underSlice Q x := CartesianMonoidalCategory.lift s₀ s₁ ≫ K
  have hδ2_s₁ : SSet.stdSimplex.δ (2 : Fin 3) ≫ s₁ = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ2_s₀ : SSet.stdSimplex.δ (2 : Fin 3) ≫ s₀ = SSet.const stdSimplex1Vertex0 := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ0_s₁ : SSet.stdSimplex.δ (0 : Fin 3) ≫ s₁ = SSet.const stdSimplex1Vertex1 := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ0_s₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ s₀ = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1_s₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ s₁ = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1_s₀ : SSet.stdSimplex.δ (1 : Fin 3) ≫ s₀ = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hγ0 : SSet.const (X := (Δ[1] : SSet.{u})) stdSimplex1Vertex0 ≫ SSet.yonedaEquiv.symm γ.edge =
      SSet.const u₀ := by
    have h1 : SSet.const (X := (Δ[1] : SSet.{u})) stdSimplex1Vertex0 =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          SSet.stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [h1, Category.assoc]
    have hsrc : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm γ.edge =
        endpointVertex (underSlice Q x) u₀ := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp_symm, γ.src_eq]
      change u₀ = (underSlice Q x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op u₀
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl
    rw [hsrc]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hγ1 : SSet.const (X := (Δ[1] : SSet.{u})) stdSimplex1Vertex1 ≫ SSet.yonedaEquiv.symm γ.edge =
      SSet.const u₀ := by
    have h1 : SSet.const (X := (Δ[1] : SSet.{u})) stdSimplex1Vertex1 =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          SSet.stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [h1, Category.assoc]
    have htgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm γ.edge =
        endpointVertex (underSlice Q x) u₀ := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp_symm, γ.tgt_eq]
      change u₀ = (underSlice Q x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op u₀
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl
    rw [htgt]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hlow_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_low = SSet.const u₀ := by
    dsimp only [σ_low, K]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ2_s₁, hδ2_s₀,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, hγ0]
    have hfac : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const u₀) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ endpointVertex (underSlice Q x) u₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
    rw [hfac, Category.assoc, underSliceContraction_basepoint]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hlow_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_low = SSet.yonedaEquiv.symm γ.edge := by
    dsimp only [σ_low, K]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ0_s₁, hδ0_s₀,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (SSet.yonedaEquiv.symm γ.edge) =
        SSet.yonedaEquiv.symm γ.edge ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (underSlice Q x)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [hfac, Category.assoc, underSliceContraction_one, Category.comp_id]
  have hup_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ_up = SSet.const u₀ := by
    dsimp only [σ_up, K]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ2_s₀, hδ2_s₁,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
          (SSet.yonedaEquiv.symm γ.edge) =
        SSet.yonedaEquiv.symm γ.edge ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (underSlice Q x)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [hfac, Category.assoc, underSliceContraction_zero_lift]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hup_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ_up = SSet.const u₀ := by
    dsimp only [σ_up, K]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ0_s₀, hδ0_s₁,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, hγ1]
    have hfac : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const u₀) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ endpointVertex (underSlice Q x) u₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
    rw [hfac, Category.assoc, underSliceContraction_basepoint]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hdiag : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_low = SSet.stdSimplex.δ (1 : Fin 3) ≫ σ_up := by
    dsimp only [σ_low, σ_up]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ1_s₁, hδ1_s₀]
    symm
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, hδ1_s₀, hδ1_s₁]
  have hconst_id : SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{u})) u₀) =
      (SSet.Edge.id u₀).edge := by
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    change (underSlice Q x).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op u₀ =
      (underSlice Q x).map (SimplexCategory.σ (0 : Fin 1)).op u₀
    rw [hσ]
  let d : SSet.Edge u₀ u₀ :=
    { edge := (underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)
      src_eq := by
        have h1 : (underSlice Q x).δ (1 : Fin 2)
            ((underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)) =
            (underSlice Q x).δ (1 : Fin 2)
            ((underSlice Q x).δ (2 : Fin 3) (SSet.yonedaEquiv σ_low)) := by
          rw [← yonedaEquiv_δ_comp_symm, ← yonedaEquiv_δ_comp_symm,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            ← yonedaEquiv_δ_comp_symm, ← yonedaEquiv_δ_comp_symm,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            ← Category.assoc, ← Category.assoc, stdSimplex_δ1_comp_δ1]
          simp only [Category.assoc, σ_low]
        change (underSlice Q x).δ (1 : Fin 2)
          ((underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)) = u₀
        rw [h1]
        have h2 : (underSlice Q x).δ (2 : Fin 3) (SSet.yonedaEquiv σ_low) =
            (SSet.Edge.id u₀).edge := by
          rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hlow_d2, hconst_id]
        rw [h2]
        exact (SSet.Edge.id u₀).src_eq
      tgt_eq := by
        have h1 : (underSlice Q x).δ (0 : Fin 2)
            ((underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)) =
            (underSlice Q x).δ (0 : Fin 2)
            ((underSlice Q x).δ (0 : Fin 3) (SSet.yonedaEquiv σ_low)) := by
          rw [← yonedaEquiv_δ_comp_symm, ← yonedaEquiv_δ_comp_symm,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            ← yonedaEquiv_δ_comp_symm, ← yonedaEquiv_δ_comp_symm,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            ← Category.assoc, ← Category.assoc, stdSimplex_δ0_comp_δ1]
          simp only [Category.assoc, σ_low]
        change (underSlice Q x).δ (0 : Fin 2)
          ((underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)) = u₀
        rw [h1]
        have h0 : (underSlice Q x).δ (0 : Fin 3) (SSet.yonedaEquiv σ_low) = γ.edge := by
          rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hlow_d0, Equiv.apply_symm_apply]
        rw [h0]
        exact γ.tgt_eq }
  let cs_low : SSet.Edge.CompStruct (SSet.Edge.id u₀) γ d :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ_low)
      (by rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hlow_d2, hconst_id])
      (by rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hlow_d0, Equiv.apply_symm_apply])
      rfl
  let cs_up : SSet.Edge.CompStruct (SSet.Edge.id u₀) (SSet.Edge.id u₀) d :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ_up)
      (by rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hup_d2, hconst_id])
      (by rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply, hup_d0, hconst_id])
      (by
        change (underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_up) =
          (underSlice Q x).δ (1 : Fin 3) (SSet.yonedaEquiv σ_low)
        rw [← yonedaEquiv_δ_comp_symm, ← yonedaEquiv_δ_comp_symm,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, hdiag])
  have hcomp_low : 𝟙 (homotopyObject (X := underSlice Q x) u₀) ≫ m = edgeHomotopyClass d := by
    dsimp only [homotopyObject]
    rw [← hγ, ← SSet.Truncated.HomotopyCategory.homMk_id]
    exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs_low.toTruncated
  have hcomp_up : 𝟙 (homotopyObject (X := underSlice Q x) u₀) ≫
      𝟙 (homotopyObject (X := underSlice Q x) u₀) = edgeHomotopyClass d := by
    dsimp only [homotopyObject]
    rw [← SSet.Truncated.HomotopyCategory.homMk_id]
    exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs_up.toTruncated
  rw [Category.id_comp] at hcomp_low hcomp_up
  exact hcomp_low.trans hcomp_up.symm

private lemma underSliceProjection_app_basepoint (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (underSliceProjection Q x).app (op ⦋0⦌) (underSliceBasepoint Q x) = x := by
  rw [← underSliceToEdgeSourceFiber_target Q x]
  change (edgeSourceFiberTarget Q x).app (op ⦋0⦌)
    ((underSliceToEdgeSourceFiber Q x).app (op ⦋0⦌) (underSliceBasepoint Q x)) = x
  rw [underSliceBasepoint_map_toEdgeSourceFiber]
  have hbp : endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) =
      pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x))
        (by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; rfl) := by
    apply SSet.yonedaEquiv.injective
    have h0id : SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) =
        SSet.stdSimplex.const 0 0 (op ⦋0⦌) := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    change (edgeSourceFiber Q x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (edgeSourceFiberBasepoint Q x) =
      (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x)) _).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rw [h0id, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  have hcomp : endpointVertex (edgeSourceFiber Q x) (edgeSourceFiberBasepoint Q x) ≫
      edgeSourceFiberTarget Q x = endpointVertex Q x := by
    dsimp only [edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [← Category.assoc, hbp, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change (MonoidalClosed.uncurry (MonoidalClosed.curry (SSet.const x))).app U
      (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, z) = _
    rw [MonoidalClosed.uncurry_curry]; rfl
  have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
  have hid : (edgeSourceFiber Q x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (edgeSourceFiberBasepoint Q x) = edgeSourceFiberBasepoint Q x := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  have hidx : Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]; rfl
  exact (congrArg ((edgeSourceFiberTarget Q x).app (op ⦋0⦌)) hid).symm.trans (hpt.trans hidx)

set_option maxHeartbeats 800000 in
/-- **Localization preserves initial objects (Theorem B, general form)**:
if `u : A ⟶ E` satisfies `MappingQuasicategoryLocalizationProperty W u` and `a₀ : A` is initial
in `A` (meaning `underSliceProjection A.obj a₀` is a bicategorical equivalence), then `u(a₀)` is
initial in `E`. -/
theorem mappingLocalization_preserves_initial
    {A E : SSet.QCat.{u}} {W : EdgeMarking A.obj} (u : A ⟶ E)
    (hloc : MappingQuasicategoryLocalizationProperty W u)
    (a₀ : A.obj _⦋0⦌)
    (hinit :
      haveI : SSet.Quasicategory A.obj := A.property
      haveI : SSet.Quasicategory (underSlice A.obj a₀) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection A.obj a₀)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection A.obj a₀) :
          (⟨underSlice A.obj a₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ A)) :
    haveI : SSet.Quasicategory E.obj := E.property
    haveI : SSet.Quasicategory (underSlice E.obj (u.hom.app (op ⦋0⦌) a₀)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection E.obj (u.hom.app (op ⦋0⦌) a₀))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection E.obj (u.hom.app (op ⦋0⦌) a₀)) :
        (⟨underSlice E.obj (u.hom.app (op ⦋0⦌) a₀), inferInstance⟩ : SSet.QCat.{u}) ⟶ E) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory (underSlice A.obj a₀) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection A.obj a₀)
  let U : SSet.QCat.{u} := ⟨underSlice A.obj a₀, inferInstance⟩
  let p : U ⟶ A := ObjectProperty.homMk (underSliceProjection A.obj a₀)
  let eqv := hinit.choose
  let s : A ⟶ U := eqv.inv
  have hp_eq : eqv.hom = p := hinit.choose_spec
  have hho_p : (SSet.hoFunctor.map p.hom).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hinit
  let u₀ : U.obj _⦋0⦌ := underSliceBasepoint A.obj a₀
  have hp_u₀ : p.hom.app (op ⦋0⦌) u₀ = a₀ := underSliceProjection_app_basepoint A.obj a₀
  -- Homotopy H₁ : const a₀ ⟶ s ≫ p
  let H₁ : (Δ[1] : SSet.{u}) ⊗ A.obj ⟶ A.obj :=
    ((Δ[1] : SSet.{u}) ◁ s.hom) ≫ underSliceContraction A.obj a₀ ≫ p.hom
  have hH₁0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A.obj) ≫ H₁ =
      SSet.const a₀ := by
    dsimp only [H₁]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      Category.id_comp]
    have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) s.hom =
        s.hom ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 U.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [hfac, Category.assoc, Category.assoc, ← Category.assoc (CartesianMonoidalCategory.lift _ _),
      underSliceContraction_zero_lift, SSet.const_comp, hp_u₀]
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro x; rfl
  have hH₁1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A.obj) ≫ H₁ =
      s.hom ≫ p.hom := by
    dsimp only [H₁]
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      Category.id_comp]
    have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) s.hom =
        s.hom ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 U.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [hfac, Category.assoc, Category.assoc, ← Category.assoc (CartesianMonoidalCategory.lift _ _),
      underSliceContraction_one, Category.id_comp]
  let v_const : ((ihom A.obj).obj A.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (SSet.const a₀ : A.obj ⟶ A.obj))
  let v_sp : ((ihom A.obj).obj A.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (s.hom ≫ eqv.hom.hom))
  let v_id : ((ihom A.obj).obj A.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (𝟙 A.obj))
  let e₁_map : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj A.obj :=
    MonoidalClosed.curry ((β_ A.obj (Δ[1] : SSet.{u})).hom ≫ H₁)
  have he₁_src : ((ihom A.obj).obj A.obj).δ (1 : Fin 2) (SSet.yonedaEquiv e₁_map) = v_const := by
    rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply]
    apply (SSet.unitHomEquiv ((ihom A.obj).obj A.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro q
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hH₁0 V) q.1
    change H₁.app V ((SSet.stdSimplex.δ (1 : Fin 2)).app V (SSet.stdSimplex.const 0 0 V), q.1) = _
    rw [delta1_app_eq_const0 V (SSet.stdSimplex.const 0 0 V) q.1]
    exact h0
  have he₁_tgt : ((ihom A.obj).obj A.obj).δ (0 : Fin 2) (SSet.yonedaEquiv e₁_map) = v_sp := by
    rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply]
    apply (SSet.unitHomEquiv ((ihom A.obj).obj A.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro q
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hH₁1 V) q.1
    change H₁.app V ((SSet.stdSimplex.δ (0 : Fin 2)).app V (SSet.stdSimplex.const 0 0 V), q.1) =
      eqv.hom.hom.app V (s.hom.app V q.1)
    rw [delta0_app_eq_const1 V (SSet.stdSimplex.const 0 0 V) q.1, hp_eq]
    exact h1
  let e₁ : SSet.Edge v_const v_sp :=
    { edge := SSet.yonedaEquiv e₁_map, src_eq := he₁_src, tgt_eq := he₁_tgt }
  let e₂ : SSet.Edge v_sp v_id := internalHomEdgeOfTwoIso eqv.counit
  have he₂ : EdgeIsEquivalence e₂ := internalHomEdgeOfTwoIso_isEquivalence eqv.counit
  have : SSet.Quasicategory ((ihom A.obj).obj A.obj) := inferInstance
  let mA := edgeHomotopyClass e₁ ≫ edgeHomotopyClass e₂
  let sA := homotopyCategory_homMk_surjective_of_quasicategory mA
  let eA : SSet.Edge v_const v_id := SSet.Edge.ofTruncated sA.choose
  have heA : edgeHomotopyClass eA = edgeHomotopyClass e₁ ≫ edgeHomotopyClass e₂ := sA.choose_spec
  let HA : (Δ[1] : SSet.{u}) ⊗ A.obj ⟶ A.obj :=
    (β_ (Δ[1] : SSet.{u}) A.obj).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm eA.edge)
  refine mappingLocalization_preserves_initial_of_contraction u hloc a₀ HA
    (homotopy_from_edge_zero eA) (homotopy_from_edge_one eA) ?_
  -- Show HA at a₀ is an equivalence edge in A, hence its image under u is an equivalence edge in E.
  have hev_eq :
      edgeHomotopyClass (eA.map (internalHomEvaluationAtVertex A.obj A.obj a₀)) =
      edgeHomotopyClass (e₁.map (internalHomEvaluationAtVertex A.obj A.obj a₀)) ≫
      edgeHomotopyClass (e₂.map (internalHomEvaluationAtVertex A.obj A.obj a₀)) := by
    change (SSet.hoFunctor.map (internalHomEvaluationAtVertex A.obj A.obj a₀)).toFunctor.map
        (edgeHomotopyClass eA) = _
    rw [heA, CategoryTheory.Functor.map_comp]
    rfl
  have hiso_e₂ : IsIso (edgeHomotopyClass (e₂.map (internalHomEvaluationAtVertex A.obj A.obj a₀))) :=
    he₂.map (internalHomEvaluationAtVertex A.obj A.obj a₀)
  have hiso_e₁ : IsIso (edgeHomotopyClass (e₁.map (internalHomEvaluationAtVertex A.obj A.obj a₀))) := by
    -- e₁ at a₀ is the image under p of the contraction edge u₀ ⟶ s(a₀) in U
    let ptU : ((Δ[1] : SSet.{u}) ⊗ U.obj).obj (op ⦋1⦌) :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        U.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (s.hom.app (op ⦋0⦌) a₀))
    let eu_map : (Δ[1] : SSet.{u}) ⟶ U.obj :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (s.hom.app (op ⦋0⦌) a₀)) ≫ underSliceContraction A.obj a₀
    let eu_raw : U.obj _⦋1⦌ := SSet.yonedaEquiv eu_map
    have heu_src : U.obj.δ (1 : Fin 2) eu_raw = u₀ := by
      change U.obj.δ (1 : Fin 2) (SSet.yonedaEquiv eu_map) = u₀
      rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply]
      have hcomp : SSet.stdSimplex.δ (1 : Fin 2) ≫ eu_map = SSet.const u₀ := by
        dsimp only [eu_map]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
        have hfac : CartesianMonoidalCategory.lift (SSet.stdSimplex.δ (1 : Fin 2))
              (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.const (s.hom.app (op ⦋0⦌) a₀)) =
            SSet.const (s.hom.app (op ⦋0⦌) a₀) ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 U.obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp; apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro y
            apply SSet.stdSimplex.ext; intro i
            have hy : SSet.stdSimplex.asOrderHom y i = 0 := Fin.eq_zero _
            change Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom y i) = (0 : Fin 2)
            rw [hy]; rfl
          · simp
        rw [hfac, Category.assoc, underSliceContraction_zero_lift]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro y; rfl
      rw [hcomp]
      change U.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op u₀ = u₀
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl
    have heu_tgt : U.obj.δ (0 : Fin 2) eu_raw = s.hom.app (op ⦋0⦌) a₀ := by
      change U.obj.δ (0 : Fin 2) (SSet.yonedaEquiv eu_map) = s.hom.app (op ⦋0⦌) a₀
      rw [← yonedaEquiv_δ_comp_symm, Equiv.symm_apply_apply]
      have hcomp : SSet.stdSimplex.δ (0 : Fin 2) ≫ eu_map = SSet.const (s.hom.app (op ⦋0⦌) a₀) := by
        dsimp only [eu_map]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
        have hfac : CartesianMonoidalCategory.lift (SSet.stdSimplex.δ (0 : Fin 2))
              (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.const (s.hom.app (op ⦋0⦌) a₀)) =
            SSet.const (s.hom.app (op ⦋0⦌) a₀) ≫
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 U.obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp; apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro y
            apply SSet.stdSimplex.ext; intro i
            have hy : SSet.stdSimplex.asOrderHom y i = 0 := Fin.eq_zero _
            change Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom y i) = (1 : Fin 2)
            rw [hy]; rfl
          · simp
        rw [hfac, Category.assoc, underSliceContraction_one, Category.comp_id]
      rw [hcomp]
      change U.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (s.hom.app (op ⦋0⦌) a₀) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
        op_id, CategoryTheory.Functor.map_id]; rfl
    let eu : SSet.Edge u₀ (s.hom.app (op ⦋0⦌) a₀) :=
      { edge := eu_raw, src_eq := heu_src, tgt_eq := heu_tgt }
    have heu_iso : EdgeIsEquivalence eu := by
      -- Since ho(p) is an equivalence and p(s(a₀)) ≅ a₀ = p(u₀), we have φ : s(a₀) ≅ u₀ in ho(U)
      let e₂a := internalHomEdgeApp e₂ a₀
      have he₂a : EdgeIsEquivalence e₂a := internalHomEdgeApp_isEquivalence e₂ he₂ a₀
      have hp_sa : (SSet.hoFunctor.map p.hom).toFunctor.obj
          (homotopyObject (X := U.obj) (s.hom.app (op ⦋0⦌) a₀)) =
          homotopyObject (X := A.obj) (eqv.hom.hom.app (op ⦋0⦌) (s.hom.app (op ⦋0⦌) a₀)) := by
        rw [hp_eq]; rfl
      have hp_u₀_obj : (SSet.hoFunctor.map p.hom).toFunctor.obj
          (homotopyObject (X := U.obj) u₀) = homotopyObject (X := A.obj) a₀ := by
        change homotopyObject (X := A.obj) (p.hom.app (op ⦋0⦌) u₀) = homotopyObject (X := A.obj) a₀
        rw [hp_u₀]
      let isoA : (SSet.hoFunctor.map p.hom).toFunctor.obj
          (homotopyObject (X := U.obj) (s.hom.app (op ⦋0⦌) a₀)) ≅
          (SSet.hoFunctor.map p.hom).toFunctor.obj (homotopyObject (X := U.obj) u₀) :=
        eqToIso hp_sa ≪≫ @asIso _ _ _ _ (edgeHomotopyClass e₂a) he₂a ≪≫ (eqToIso hp_u₀_obj).symm
      let φ : homotopyObject (X := U.obj) (s.hom.app (op ⦋0⦌) a₀) ≅
          homotopyObject (X := U.obj) u₀ :=
        (SSet.hoFunctor.map p.hom).toFunctor.preimageIso isoA
      have hcomp_id : edgeHomotopyClass eu ≫ φ.hom = 𝟙 _ :=
        underSliceBasepoint_endomorphism_eq_id A.obj a₀ (edgeHomotopyClass eu ≫ φ.hom)
      have heu_eq : edgeHomotopyClass eu = φ.inv := by
        rw [← Category.comp_id (edgeHomotopyClass eu), ← φ.hom_inv_id, ← Category.assoc,
          hcomp_id, Category.id_comp]
      change IsIso (edgeHomotopyClass eu)
      rw [heu_eq]
      infer_instance
    have hmap_edge : (eu.map p.hom).edge =
        (e₁.map (internalHomEvaluationAtVertex A.obj A.obj a₀)).edge := by
      change p.hom.app (op ⦋1⦌) ((underSliceContraction A.obj a₀).app (op ⦋1⦌) ptU) =
        (MonoidalClosed.uncurry e₁_map).app (op ⦋1⦌)
          (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      dsimp only [e₁_map]
      rw [MonoidalClosed.uncurry_curry]
      change p.hom.app (op ⦋1⦌) ((underSliceContraction A.obj a₀).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            U.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (s.hom.app (op ⦋0⦌) a₀))) =
        p.hom.app (op ⦋1⦌) ((underSliceContraction A.obj a₀).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            s.hom.app (op ⦋1⦌) (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀)))
      have hs_nat : U.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (s.hom.app (op ⦋0⦌) a₀) =
          s.hom.app (op ⦋1⦌) (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀) :=
        (ConcreteCategory.congr_hom (s.hom.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) a₀).symm
      exact congrArg (fun z ↦ p.hom.app (op ⦋1⦌) ((underSliceContraction A.obj a₀).app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z) : ((Δ[1] : SSet.{u}) ⊗ U.obj).obj (op ⦋1⦌))))
        hs_nat
    exact edgeIsEquivalence_of_edge_eq' hmap_edge (heu_iso.map p.hom)
  have hiso_eA : EdgeIsEquivalence (eA.map (internalHomEvaluationAtVertex A.obj A.obj a₀)) := by
    change IsIso (edgeHomotopyClass (eA.map (internalHomEvaluationAtVertex A.obj A.obj a₀)))
    rw [hev_eq]
    infer_instance
  have hiso_u : EdgeIsEquivalence ((eA.map (internalHomEvaluationAtVertex A.obj A.obj a₀)).map u.hom) :=
    hiso_eA.map u.hom
  exact edgeIsEquivalence_of_edge_eq'
    (e := (eA.map (internalHomEvaluationAtVertex A.obj A.obj a₀)).map u.hom) rfl hiso_u

end ContractionAndInitialObjects

/-!
## Section 3: Fiberwise Reduction and Obligation A Wiring (Lurie HA 1.3.4.5)
-/

section ObligationAWiring

private lemma equivalenceIntervalEval₀_uncurry_app'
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
  change (MonoidalClosed.uncurry
      (f ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q)).app U
      (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, x) = _
  rw [uncurry_comp_whisker_pre]
  rfl

/-- The target projection `edgeSourceFiberTarget Q x : edgeSourceFiber Q x ⟶ Q` is a
quasicategory isofibration. -/
theorem qcatIsofibration_edgeSourceFiberTarget
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    QCatIsofibration (edgeSourceFiberTarget Q x) := by
  refine ⟨inferInstance, ?_⟩
  constructor
  intro top bot sq
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let u' : (Δ[1] : SSet.{u}) ⟶ Q :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
      MonoidalClosed.uncurry (top ≫ edgeSourceFiberToHom Q x)
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a <;> simp
  have hconst_bd : ∀ {U : SimplexCategoryᵒᵖ} (y : (SSet.boundary.{u} 1).obj U)
      (k l : Fin (U.unop.len + 1)),
      SSet.stdSimplex.asOrderHom y.val k = SSet.stdSimplex.asOrderHom y.val l := by
    intro U y k l
    by_contra hne
    apply y.property
    intro t
    fin_cases t
    · rcases hfin2 (SSet.stdSimplex.asOrderHom y.val k) with hk | hk
      · exact ⟨k, hk⟩
      · rcases hfin2 (SSet.stdSimplex.asOrderHom y.val l) with hl | hl
        · exact ⟨l, hl⟩
        · exact absurd (hk.trans hl.symm) hne
    · rcases hfin2 (SSet.stdSimplex.asOrderHom y.val k) with hk | hk
      · rcases hfin2 (SSet.stdSimplex.asOrderHom y.val l) with hl | hl
        · exact absurd (hk.trans hl.symm) hne
        · exact ⟨l, hl⟩
      · exact ⟨k, hk⟩
  let g₀ : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj Q := MonoidalClosed.curry (SSet.const x)
  let g₁ : (Δ[0] : SSet.{u}) ⟶ (ihom J).obj Q :=
    MonoidalClosed.curry (CartesianMonoidalCategory.fst J (Δ[0] : SSet.{u}) ≫ bot)
  let v' : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ (ihom J).obj Q :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦
        if SSet.stdSimplex.asOrderHom y.val ⟨0, Nat.zero_lt_succ _⟩ = 0 then
          g₀.app U (SSet.stdSimplex.const 0 0 U)
        else
          g₁.app U (SSet.stdSimplex.const 0 0 U)
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro y
        have hval : SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f y)).val
              ⟨0, Nat.zero_lt_succ _⟩ =
            SSet.stdSimplex.asOrderHom y.val ⟨0, Nat.zero_lt_succ _⟩ :=
          hconst_bd y (f.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩) ⟨0, Nat.zero_lt_succ _⟩
        have hconst0 : (Δ[0] : SSet.{u}).map f (SSet.stdSimplex.const 0 0 U) =
            SSet.stdSimplex.const 0 0 V := by
          apply SSet.stdSimplex.ext; intro k; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change (if SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f y)).val
              ⟨0, Nat.zero_lt_succ _⟩ = 0 then _ else _) =
          ((ihom J).obj Q).map f
            (if SSet.stdSimplex.asOrderHom y.val ⟨0, Nat.zero_lt_succ _⟩ = 0 then _ else _)
        rw [hval]
        split_ifs
        · rw [← hconst0]
          exact (ConcreteCategory.congr_hom (g₀.naturality f) (SSet.stdSimplex.const 0 0 U)).symm
        · rw [← hconst0]
          exact (ConcreteCategory.congr_hom (g₁.naturality f) (SSet.stdSimplex.const 0 0 U)).symm }
  have hsq' : CommSq v' (SSet.boundary.{u} 1).ι (equivalenceIntervalEval₀ Q) u' := by
    constructor
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    change (equivalenceIntervalEval₀ Q).app U
      (if SSet.stdSimplex.asOrderHom y.val ⟨0, Nat.zero_lt_succ _⟩ = 0 then
        g₀.app U (SSet.stdSimplex.const 0 0 U)
      else
        g₁.app U (SSet.stdSimplex.const 0 0 U)) =
      (MonoidalClosed.uncurry (top ≫ edgeSourceFiberToHom Q x)).app U
        (y.val, SSet.stdSimplex.const 0 0 U)
    split_ifs with h0
    · have hy0 : y.val = ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U
          PUnit.unit := by
        apply SSet.stdSimplex.ext; intro k
        exact (hconst_bd y k ⟨0, Nat.zero_lt_succ _⟩).trans h0
      rw [hy0]
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := endpointVertex Q x)
          (g := internalHomEdgeEval₀ Q)) U)
        (top.app U (SSet.stdSimplex.const 0 0 U))
      have hev0 : (equivalenceIntervalEval₀ Q).app U (g₀.app U (SSet.stdSimplex.const 0 0 U)) =
          (SSet.const x).app U (SSet.stdSimplex.const 0 0 U) := by
        change (g₀ ≫ equivalenceIntervalEval₀ Q).app U (SSet.stdSimplex.const 0 0 U) = _
        rw [equivalenceIntervalEval₀_uncurry_app']
        dsimp only [g₀]
        rw [MonoidalClosed.uncurry_curry]
        rfl
      rw [hev0]
      have hnat : (MonoidalClosed.uncurry (top ≫ edgeSourceFiberToHom Q x)).app U
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit,
            SSet.stdSimplex.const 0 0 U) =
          (internalHomEdgeEval₀ Q).app U ((edgeSourceFiberToHom Q x).app U
            (top.app U (SSet.stdSimplex.const 0 0 U))) := by
        rw [MonoidalClosed.uncurry_natural_left]
        rfl
      have hcond' :
          (SSet.const x).app U (SSet.stdSimplex.const 0 0 U) =
          (internalHomEdgeEval₀ Q).app U ((edgeSourceFiberToHom Q x).app U
            (top.app U (SSet.stdSimplex.const 0 0 U))) := hcond
      rw [hnat]
      exact hcond'
    · have hy1 : y.val = ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U
          PUnit.unit := by
        apply SSet.stdSimplex.ext; intro k
        have hk := hconst_bd y k ⟨0, Nat.zero_lt_succ _⟩
        have h1 : SSet.stdSimplex.asOrderHom y.val ⟨0, Nat.zero_lt_succ _⟩ = 1 :=
          (hfin2 _).resolve_left h0
        exact hk.trans h1
      rw [hy1]
      have hsq_pt := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U)
        (SSet.stdSimplex.const 0 0 U)
      have hev1 : (equivalenceIntervalEval₀ Q).app U (g₁.app U (SSet.stdSimplex.const 0 0 U)) =
          (equivalenceIntervalZeroInclusion.{u} ≫ bot).app U (SSet.stdSimplex.const 0 0 U) := by
        change (g₁ ≫ equivalenceIntervalEval₀ Q).app U (SSet.stdSimplex.const 0 0 U) = _
        rw [equivalenceIntervalEval₀_uncurry_app']
        dsimp only [g₁]
        rw [MonoidalClosed.uncurry_curry]
        rfl
      rw [hev1, ← hsq_pt]
      rw [MonoidalClosed.uncurry_natural_left]
      rfl
  have : HasLiftingProperty (SSet.boundary.{u} 1).ι (equivalenceIntervalEval₀ Q) :=
    equivalenceIntervalEval₀_mem_monomorphisms_rlp Q (SSet.boundary.{u} 1).ι
      (monomorphisms.infer_property (SSet.boundary.{u} 1).ι)
  let l' : (Δ[1] : SSet.{u}) ⟶ (ihom J).obj Q := hsq'.lift
  let lHom : J ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) J).hom ≫ MonoidalClosed.uncurry l')
  have hlHom_eval₀ : toDeltaZero J ≫ endpointVertex Q x = lHom ≫ internalHomEdgeEval₀ Q := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro j
    let y0 : (SSet.boundary.{u} 1).obj U :=
      ⟨((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, by
        intro hsurj; obtain ⟨k, hk⟩ := hsurj 1
        change (0 : Fin 2) = 1 at hk; exact absurd hk (by decide)⟩
    have hl0 := ConcreteCategory.congr_hom (NatTrans.congr_app hsq'.fac_left U) y0
    have hl0_u := congrArg (fun f ↦ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
      (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) hl0
    have hEq0 : (lHom ≫ internalHomEdgeEval₀ Q).app U j =
        (MonoidalClosed.uncurry l').app U (j, y0.val) := by
      change (MonoidalClosed.uncurry lHom).app U (y0.val, j) = _
      dsimp only [lHom]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    rw [hEq0]
    have hL : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (l'.app U y0.val))).app U
        (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (MonoidalClosed.uncurry l').app U (j, y0.val) := by
      have hfac : SSet.yonedaEquiv.symm (l'.app U y0.val) =
          SSet.yonedaEquiv.symm y0.val ≫ l' := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hfac, MonoidalClosed.uncurry_natural_left]
      rfl
    have hR : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (v'.app U y0))).app U
        (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (toDeltaZero J ≫ endpointVertex Q x).app U j := by
      have hv0 : v'.app U y0 = g₀.app U (SSet.stdSimplex.const 0 0 U) := by
        change (if SSet.stdSimplex.asOrderHom y0.val ⟨0, Nat.zero_lt_succ _⟩ = 0 then
          g₀.app U (SSet.stdSimplex.const 0 0 U) else
          g₁.app U (SSet.stdSimplex.const 0 0 U)) = _
        have h0 : SSet.stdSimplex.asOrderHom y0.val ⟨0, Nat.zero_lt_succ _⟩ = 0 := rfl
        rw [h0]; rfl
      rw [hv0]
      have hfac : SSet.yonedaEquiv.symm (g₀.app U (SSet.stdSimplex.const 0 0 U)) =
          SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop) ≫ g₀ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have h0id : (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop)).app U
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = SSet.stdSimplex.const 0 0 U := by
          apply SSet.stdSimplex.ext; intro k; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change g₀.app U (SSet.stdSimplex.const 0 0 U) =
          g₀.app U ((SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop)).app U
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        rw [h0id]
      rw [hfac, MonoidalClosed.uncurry_natural_left]
      dsimp only [g₀]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    exact hR.symm.trans (hl0_u.symm.trans hL)
  let l : J ⟶ edgeSourceFiber Q x := pullback.lift (toDeltaZero J) lHom hlHom_eval₀
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [lHom]
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hp2 : p.2 = SSet.stdSimplex.const 0 0 U := by
        apply SSet.stdSimplex.ext; intro k; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have hr := ConcreteCategory.congr_hom (NatTrans.congr_app hsq'.fac_right U) p.1
      rw [equivalenceIntervalEval₀_uncurry_app'] at hr
      change (MonoidalClosed.uncurry l').app U
          (equivalenceIntervalZeroInclusion.{u}.app U p.2, p.1) =
        (MonoidalClosed.uncurry (top ≫ edgeSourceFiberToHom Q x)).app U (p.1, p.2)
      rw [hp2]
      exact hr
  · dsimp only [edgeSourceFiberTarget, edgeSourceFiberToHom, l]
    rw [← Category.assoc, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro j
    let y1 : (SSet.boundary.{u} 1).obj U :=
      ⟨((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, by
        intro hsurj; obtain ⟨k, hk⟩ := hsurj 0
        change (1 : Fin 2) = 0 at hk; exact absurd hk (by decide)⟩
    have hl1 := ConcreteCategory.congr_hom (NatTrans.congr_app hsq'.fac_left U) y1
    have hl1_u := congrArg (fun f ↦ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
      (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) hl1
    have hEq1 : (lHom ≫ internalHomEdgeEval₁ Q).app U j =
        (MonoidalClosed.uncurry l').app U (j, y1.val) := by
      change (MonoidalClosed.uncurry lHom).app U (y1.val, j) = _
      dsimp only [lHom]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    rw [hEq1]
    have hL : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (l'.app U y1.val))).app U
        (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (MonoidalClosed.uncurry l').app U (j, y1.val) := by
      have hfac : SSet.yonedaEquiv.symm (l'.app U y1.val) =
          SSet.yonedaEquiv.symm y1.val ≫ l' := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hfac, MonoidalClosed.uncurry_natural_left]
      rfl
    have hR : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (v'.app U y1))).app U
        (j, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = bot.app U j := by
      have hv1 : v'.app U y1 = g₁.app U (SSet.stdSimplex.const 0 0 U) := by
        change (if SSet.stdSimplex.asOrderHom y1.val ⟨0, Nat.zero_lt_succ _⟩ = 0 then
          g₀.app U (SSet.stdSimplex.const 0 0 U) else
          g₁.app U (SSet.stdSimplex.const 0 0 U)) = _
        have h1 : SSet.stdSimplex.asOrderHom y1.val ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
        rw [h1]; rfl
      rw [hv1]
      have hfac : SSet.yonedaEquiv.symm (g₁.app U (SSet.stdSimplex.const 0 0 U)) =
          SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop) ≫ g₁ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have h0id : (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop)).app U
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = SSet.stdSimplex.const 0 0 U := by
          apply SSet.stdSimplex.ext; intro k; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change g₁.app U (SSet.stdSimplex.const 0 0 U) =
          g₁.app U ((SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop)).app U
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        rw [h0id]
      rw [hfac, MonoidalClosed.uncurry_natural_left]
      dsimp only [g₁]
      rw [MonoidalClosed.uncurry_curry]
      rfl
    exact hL.symm.trans (hl1_u.trans hR)

/-- The under-slice projection `underSliceProjection Q x : underSlice Q x ⟶ Q` is a
quasicategory isofibration (as a retract over `Q` of `edgeSourceFiberTarget Q x`). -/
theorem qcatIsofibration_underSliceProjection
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    QCatIsofibration (underSliceProjection Q x) := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨Ψ, _, hΨproj, hΦΨ, _, _, _⟩ := exists_underSliceRetraction_and_homotopy Q x
  have hiso := (qcatIsofibration_edgeSourceFiberTarget Q x).liftEquivInterval
  constructor
  intro top bot sq
  have sq' : CommSq (top ≫ underSliceToEdgeSourceFiber Q x) equivalenceIntervalZeroInclusion.{u}
      (edgeSourceFiberTarget Q x) bot := by
    constructor
    rw [Category.assoc, underSliceToEdgeSourceFiber_target, sq.w]
  refine ⟨⟨{ l := sq'.lift ≫ Ψ
             fac_left := by rw [← Category.assoc, sq'.fac_left, Category.assoc, hΦΨ, Category.comp_id]
             fac_right := by rw [Category.assoc, hΨproj, sq'.fac_right] }⟩⟩

/-- Canonical basepoint `(x, underSliceBasepoint C (f(x)))` in the pullback
`pullback f (underSliceProjection C (f(x)))`. -/
noncomputable def pullbackUnderSliceBasepoint
    {B C : SSet.{u}} (f : B ⟶ C) (x : B _⦋0⦌) :
    (pullback f (underSliceProjection C (f.app (op ⦋0⦌) x))) _⦋0⦌ :=
  (pullback.lift
    (endpointVertex B x)
    (endpointVertex (underSlice C (f.app (op ⦋0⦌) x))
      (underSliceBasepoint C (f.app (op ⦋0⦌) x)))
    (by
      dsimp only [endpointVertex]
      rw [SSet.const_comp, SSet.const_comp, underSliceProjection_app_basepoint])).app (op ⦋0⦌)
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌))

/-- Canonical map `underSlice B x ⟶ pullback f (underSliceProjection C (f(x)))` over `B`. -/
noncomputable def underSliceToPullback
    {B C : SSet.{u}} (f : B ⟶ C) (x : B _⦋0⦌) :
    underSlice B x ⟶ pullback f (underSliceProjection C (f.app (op ⦋0⦌) x)) :=
  pullback.lift (underSliceProjection B x) (underSliceMap f x)
    (underSliceMap_comp_projection f x).symm

private lemma underSliceSimplexToCone_underSliceMap {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌)
    {n : ℕ} (u : (underSlice X x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Y (F.app (op ⦋0⦌) x) ((underSliceMap F x).app (op ⦋n⦌) u) =
      underSliceSimplexToCone X x u ≫ F := by
  unfold underSliceSimplexToCone
  have hy : SSet.yonedaEquiv.symm ((underSliceMap F x).app (op ⦋n⦌) u) =
      SSet.yonedaEquiv.symm u ≫ underSliceMap F x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, CategoryTheory.Functor.map_comp]
  unfold underSliceMap
  rw [Equiv.apply_symm_apply]
  have hjoin : ∀ hleft, forgetAugmentation.{u}.map
      (fixedBaseDayConvolutionMapOfJoin
        (forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ F)
        (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) x)) hleft).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ F := fun hleft ↦ by
    change forgetAugmentation.{u}.map (augmentedJoinMapOfUnderlying _ _ _ _) = _
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  rw [hjoin]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm u) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  have hu := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj X)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
    (SSet.yonedaEquiv.symm u) (𝟙 (underSlice X x))
  simp only [Category.comp_id] at hu
  rw [hu, CategoryTheory.Functor.map_comp, hT]
  simp only [Category.assoc]
  rfl

lemma underSliceToPullback_basepoint
    {B C : SSet.{u}} (f : B ⟶ C) (x : B _⦋0⦌) :
    (underSliceToPullback f x).app (op ⦋0⦌) (underSliceBasepoint B x) =
      pullbackUnderSliceBasepoint f x := by
  have hhom : endpointVertex (underSlice B x) (underSliceBasepoint B x) ≫
      underSliceToPullback f x =
      pullback.lift (endpointVertex B x)
        (endpointVertex (underSlice C (f.app (op ⦋0⦌) x))
          (underSliceBasepoint C (f.app (op ⦋0⦌) x)))
        (by dsimp only [endpointVertex]; rw [SSet.const_comp, SSet.const_comp,
          underSliceProjection_app_basepoint]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, underSliceToPullback, pullback.lift_fst, pullback.lift_fst]
      dsimp only [endpointVertex]
      rw [SSet.const_comp, underSliceProjection_app_basepoint]
    · rw [Category.assoc, underSliceToPullback, pullback.lift_snd, pullback.lift_snd]
      dsimp only [endpointVertex]
      rw [SSet.const_comp]
      congr 1
      apply underSliceSimplexToCone_injective C (f.app (op ⦋0⦌) x)
      rw [underSliceSimplexToCone_underSliceMap, underSliceBasepoint, underSliceBasepoint,
        underSliceSimplexToCone_ofCone, underSliceSimplexToCone_ofCone, SSet.const_comp]
  have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hhom (op ⦋0⦌))
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
  refine (congrArg ((underSliceToPullback f x).app (op ⦋0⦌)) ?_).symm.trans hpt
  change (underSlice B x).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (underSliceBasepoint B x) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
    op_id, CategoryTheory.Functor.map_id]; rfl

set_option maxHeartbeats 800000 in
/-- **Core fiberwise reduction (Theorem A + pullback invariance along isofibrations)**:
for any functor `F : B ⟶ C` of quasicategories and vertex `x : B`, if the canonical basepoint
`pullbackUnderSliceBasepoint F.hom x` is initial in the pullback
`pullback F.hom (underSliceProjection C.obj (F.hom(x)))`, then `F` induces a bicategorical
equivalence on left mapping spaces `leftMappingSpaceQCatMap F x y` for every `y : B`. -/
theorem leftMappingSpace_isBicategoricalEquivalence_of_pullbackInitial
    {B C : SSet.QCat.{u}} (F : B ⟶ C) (x : B.obj _⦋0⦌)
    (hinit :
      haveI : SSet.Quasicategory B.obj := B.property
      haveI : SSet.Quasicategory C.obj := C.property
      haveI : LeftFibration (pullback.fst F.hom
          (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback F.hom
          (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)))
      haveI : SSet.Quasicategory (pullback F.hom
          (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x))) :=
        SSet.quasicategory_of_innerFibration (pullback.fst F.hom
          (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)))
      haveI : SSet.Quasicategory (underSlice (pullback F.hom
          (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)))
          (pullbackUnderSliceBasepoint F.hom x)) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection _
          (pullbackUnderSliceBasepoint F.hom x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection
          (pullback F.hom (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)))
          (pullbackUnderSliceBasepoint F.hom x)) :
          (⟨underSlice (pullback F.hom (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)))
            (pullbackUnderSliceBasepoint F.hom x), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback F.hom (underSliceProjection C.obj (F.hom.app (op ⦋0⦌) x)), inferInstance⟩))
    (y : B.obj _⦋0⦌) :
    IsBicategoricalEquivalence (leftMappingSpaceQCatMap F x y) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory C.obj := C.property
  let fx := F.hom.app (op ⦋0⦌) x
  let fy := F.hom.app (op ⦋0⦌) y
  let E₁ := underSlice B.obj x
  let E₂ := pullback F.hom (underSliceProjection C.obj fx)
  let p₁ : E₁ ⟶ B.obj := underSliceProjection B.obj x
  let p₂ : E₂ ⟶ B.obj := pullback.fst F.hom (underSliceProjection C.obj fx)
  have hlf₂ : LeftFibration p₂ :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback F.hom (underSliceProjection C.obj fx))
  have hq₁ : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have hq₂ : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  let α : E₁ ⟶ E₂ := underSliceToPullback F.hom x
  have hαp : α ≫ p₂ = p₁ := pullback.lift_fst _ _ _
  have hα_equiv : IsBicategoricalEquivalence
      (ObjectProperty.homMk α : (⟨E₁, hq₁⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, hq₂⟩) := by
    refine leftFibrationMap_isBicategoricalEquivalence_of_initial α hαp
      (underSliceBasepoint B.obj x) (underSliceBasepoint_initial B.obj x) ?_
    rw [underSliceToPullback_basepoint F.hom x]
    exact hinit
  have hp₁_iso : QCatIsofibration p₁ := qcatIsofibration_underSliceProjection B.obj x
  have hp₂_iso : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst F.hom (underSliceProjection C.obj fx)
      (qcatIsofibration_underSliceProjection C.obj fx)
  have hpb₁ : IsPullback
      (pullback.snd (underSliceProjection B.obj x) (endpointVertex B.obj y))
      (leftMappingSpaceToUnderSlice B.obj x y)
      (endpointVertex B.obj y) p₁ :=
    (IsPullback.of_hasPullback (underSliceProjection B.obj x) (endpointVertex B.obj y)).flip
  have hpb_C : IsPullback
      (pullback.snd (underSliceProjection C.obj fx) (endpointVertex C.obj fy))
      (leftMappingSpaceToUnderSlice C.obj fx fy)
      (endpointVertex C.obj fy) (underSliceProjection C.obj fx) :=
    (IsPullback.of_hasPullback (underSliceProjection C.obj fx) (endpointVertex C.obj fy)).flip
  have hev_y : endpointVertex B.obj y ≫ F.hom = endpointVertex C.obj fy := by
    dsimp only [endpointVertex]; rw [SSet.const_comp]
  let toE₂ : leftMappingSpace C.obj fx fy ⟶ E₂ :=
    pullback.lift
      (pullback.snd (underSliceProjection C.obj fx) (endpointVertex C.obj fy) ≫ endpointVertex B.obj y)
      (leftMappingSpaceToUnderSlice C.obj fx fy)
      (by rw [Category.assoc, hev_y, hpb_C.w])
  have hpb₂ : IsPullback
      (pullback.snd (underSliceProjection C.obj fx) (endpointVertex C.obj fy))
      toE₂ (endpointVertex B.obj y) p₂ := by
    refine ⟨⟨by dsimp only [toE₂, p₂]; rw [pullback.lift_fst]⟩, ⟨?_⟩⟩
    exact PullbackCone.IsLimit.mk _
      (fun s ↦ hpb_C.lift s.fst (s.snd ≫ pullback.snd F.hom (underSliceProjection C.obj fx))
        (by rw [← hev_y, ← Category.assoc, s.condition, Category.assoc, pullback.condition, Category.assoc]))
      (fun s ↦ hpb_C.lift_fst _ _ _)
      (fun s ↦ by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hpb_C.lift_fst, s.condition]
        · rw [Category.assoc, pullback.lift_snd, hpb_C.lift_snd])
      (fun s m hm₁ hm₂ ↦ hpb_C.hom_ext
        (hm₁.trans (hpb_C.lift_fst _ _ _).symm)
        (by
          have h2 := congrArg (· ≫ pullback.snd F.hom (underSliceProjection C.obj fx)) hm₂
          simp only [Category.assoc, toE₂, pullback.lift_snd] at h2
          exact h2.trans (hpb_C.lift_snd _ _ _).symm))
  have hfiber := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb₁ hpb₂ hp₁_iso hp₂_iso α hαp hα_equiv
  have hmap_eq :
      hpb₂.lift
        (pullback.snd (underSliceProjection B.obj x) (endpointVertex B.obj y))
        (leftMappingSpaceToUnderSlice B.obj x y ≫ α)
        (by rw [Category.assoc, hαp, hpb₁.w]) =
      leftMappingSpaceMap F.hom x y := by
    apply pullback.hom_ext
    · have h1 := hpb₂.lift_snd
        (pullback.snd (underSliceProjection B.obj x) (endpointVertex B.obj y))
        (leftMappingSpaceToUnderSlice B.obj x y ≫ α)
        (by rw [Category.assoc, hαp, hpb₁.w])
      have h2 := congrArg (· ≫ pullback.snd F.hom (underSliceProjection C.obj fx)) h1
      simp only [Category.assoc, toE₂, pullback.lift_snd, α, underSliceToPullback] at h2
      rw [pullback.lift_snd] at h2
      rw [leftMappingSpaceMap, pullback.lift_fst]
      exact h2
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk (leftMappingSpaceMap F.hom x y) :
      (⟨leftMappingSpace B.obj x y, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨leftMappingSpace C.obj fx fy, inferInstance⟩)
  rw [← hmap_eq]
  exact hfiber

/-- **Wave 17 interface (Combining Theorems B, C, D)**:
if `u : A ⟶ E` is a `W`-localization (Theorem C) into `E := pullback f (underSliceProjection C (f(x)))`
and `a₀ : A` is initial in `A` (Theorem D) with `u(a₀) = pullbackUnderSliceBasepoint f x`, then
`pullbackUnderSliceBasepoint f x` is initial in `E`. -/
theorem pullbackInitial_of_leftFibrationLocalization_and_underSliceEquiv
    {B C : SSet.QCat.{u}} (f : B ⟶ C) (x : B.obj _⦋0⦌)
    {A : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    (hE_lf :
      haveI : SSet.Quasicategory B.obj := B.property
      haveI : SSet.Quasicategory C.obj := C.property
      LeftFibration (pullback.fst f.hom
        (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x))))
    (u : A ⟶
      (⟨pullback f.hom (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)),
        let _ : SSet.Quasicategory B.obj := B.property
        let _ : SSet.Quasicategory C.obj := C.property
        let _ : LeftFibration (pullback.fst f.hom
          (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x))) := hE_lf
        SSet.quasicategory_of_innerFibration (pullback.fst f.hom
          (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)))⟩ : SSet.QCat.{u}))
    (hloc : MappingQuasicategoryLocalizationProperty W u)
    (a₀ : A.obj _⦋0⦌)
    (ha₀ : u.hom.app (op ⦋0⦌) a₀ = pullbackUnderSliceBasepoint f.hom x)
    (hinitA :
      haveI : SSet.Quasicategory A.obj := A.property
      haveI : SSet.Quasicategory (underSlice A.obj a₀) :=
        SSet.quasicategory_of_innerFibration (underSliceProjection A.obj a₀)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceProjection A.obj a₀) :
          (⟨underSlice A.obj a₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ A)) :
    haveI : SSet.Quasicategory B.obj := B.property
    haveI : SSet.Quasicategory C.obj := C.property
    haveI : LeftFibration (pullback.fst f.hom
        (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x))) := hE_lf
    haveI : SSet.Quasicategory (pullback f.hom
        (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x))) :=
      SSet.quasicategory_of_innerFibration (pullback.fst f.hom
        (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)))
    haveI : SSet.Quasicategory (underSlice (pullback f.hom
        (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)))
        (pullbackUnderSliceBasepoint f.hom x)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection _
        (pullbackUnderSliceBasepoint f.hom x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceProjection
        (pullback f.hom (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)))
        (pullbackUnderSliceBasepoint f.hom x)) :
        (⟨underSlice (pullback f.hom (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)))
          (pullbackUnderSliceBasepoint f.hom x), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback f.hom (underSliceProjection C.obj (f.hom.app (op ⦋0⦌) x)), inferInstance⟩) := by
  have hpres := mappingLocalization_preserves_initial u hloc a₀ hinitA
  rw [ha₀] at hpres
  exact hpres

end ObligationAWiring

namespace MetrizableBoundedComplexes

/-- Initiality of the canonical basepoint in
`pullback chainHomotopyLocalizationToDirectDG (underSliceProjection directDGHomotopyCoherentNerve _)`. -/
def ChainHomotopyToDirectDGPullbackInitial (K : ComplexCategory) : Prop :=
  letI : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
    chainHomotopyLocalizationQCat.property
  letI : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  let hlf : LeftFibration (pullback.fst chainHomotopyLocalizationToDirectDG
      (underSliceProjection directDGHomotopyCoherentNerve
        (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
          (chainHomotopyLocalizationVertex K)))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback
      chainHomotopyLocalizationToDirectDG
      (underSliceProjection directDGHomotopyCoherentNerve
        (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
          (chainHomotopyLocalizationVertex K))))
  letI : LeftFibration (pullback.fst chainHomotopyLocalizationToDirectDG
      (underSliceProjection directDGHomotopyCoherentNerve
        (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
          (chainHomotopyLocalizationVertex K)))) := hlf
  let hqE : SSet.Quasicategory (pullback chainHomotopyLocalizationToDirectDG
      (underSliceProjection directDGHomotopyCoherentNerve
        (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
          (chainHomotopyLocalizationVertex K)))) :=
    SSet.quasicategory_of_innerFibration (pullback.fst chainHomotopyLocalizationToDirectDG
      (underSliceProjection directDGHomotopyCoherentNerve
        (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
          (chainHomotopyLocalizationVertex K))))
  letI := hqE
  let hqU : SSet.Quasicategory (underSlice
      (pullback chainHomotopyLocalizationToDirectDG
        (underSliceProjection directDGHomotopyCoherentNerve
          (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
            (chainHomotopyLocalizationVertex K))))
      (pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG
        (chainHomotopyLocalizationVertex K))) :=
    SSet.quasicategory_of_innerFibration (underSliceProjection _
      (pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG
        (chainHomotopyLocalizationVertex K)))
  IsBicategoricalEquivalence
    (ObjectProperty.homMk (underSliceProjection
      (pullback chainHomotopyLocalizationToDirectDG
        (underSliceProjection directDGHomotopyCoherentNerve
          (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
            (chainHomotopyLocalizationVertex K))))
      (pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG
        (chainHomotopyLocalizationVertex K))) :
      (⟨underSlice
        (pullback chainHomotopyLocalizationToDirectDG
          (underSliceProjection directDGHomotopyCoherentNerve
          (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
            (chainHomotopyLocalizationVertex K))))
        (pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG
          (chainHomotopyLocalizationVertex K)), hqU⟩ : SSet.QCat.{1}) ⟶
        ⟨pullback chainHomotopyLocalizationToDirectDG
          (underSliceProjection directDGHomotopyCoherentNerve
            (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
              (chainHomotopyLocalizationVertex K))), hqE⟩)

/-- **Obligation A reduction (Lurie HA 1.3.4.5)**:
if for every bounded complex `K : ComplexCategory`, the canonical basepoint
`pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG (chainHomotopyLocalizationVertex K)`
is initial in `pullback chainHomotopyLocalizationToDirectDG (underSliceProjection directDGHomotopyCoherentNerve _)`,
then `chainHomotopyLocalizationToDirectDGQCatMap` induces a bicategorical equivalence on all
complex-indexed left mapping spaces. -/
theorem leftMappingSpace_chainHomotopyLocalizationToDirectDG_of_pullbackInitial
    (hinit : ∀ K : ComplexCategory, ChainHomotopyToDirectDGPullbackInitial K) :
    ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap chainHomotopyLocalizationToDirectDGQCatMap
          (chainHomotopyLocalizationVertex K) (chainHomotopyLocalizationVertex L)) :=
  fun K L ↦
    leftMappingSpace_isBicategoricalEquivalence_of_pullbackInitial
      chainHomotopyLocalizationToDirectDGQCatMap
      (chainHomotopyLocalizationVertex K) (hinit K) (chainHomotopyLocalizationVertex L)

/-- Downstream Obligation A wiring: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`
follows directly from initiality of the pullback basepoint for every bounded complex `K`. -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_pullbackInitial
    (hinit : ∀ K : ComplexCategory, ChainHomotopyToDirectDGPullbackInitial K) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_chainHomotopyLeftMapping
    (leftMappingSpace_chainHomotopyLocalizationToDirectDG_of_pullbackInitial hinit)

/-- Downstream Obligation A wiring: `MetrizableDirectDGMappingLocalizationProperty`
follows directly from initiality of the pullback basepoint for every bounded complex `K`. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_pullbackInitial
    (hinit : ∀ K : ComplexCategory, ChainHomotopyToDirectDGPullbackInitial K) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_chainHomotopyLeftMapping
    (leftMappingSpace_chainHomotopyLocalizationToDirectDG_of_pullbackInitial hinit)

end MetrizableBoundedComplexes

end LeanLCAExactChallenge.Infinity
