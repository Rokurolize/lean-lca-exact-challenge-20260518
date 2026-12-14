/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofDescent
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofFiberEquiv
import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofFiberClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.QCatUniversalReflection
import LeanLCAExactChallenge.Infinity.InnerAnodyneVertices
import LeanLCAExactChallenge.Infinity.QCatDirectRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeMappingEquivalence

/-!
# Locally Constant Left & Right Fibrations and Over-`A` Localization Descent (`d_A`)

This module develops the theory of locally constant left and right fibrations (Cisinski 7.1.11 /
7.2.8) and proves the over-`A` localization descent theorems (`d_A`):

1. **Section 1 (`LocallyConstantFibrationsAndKanYoneda`)**:
   - `LocallyConstantLeftFibration` and `LocallyConstantRightFibration` along an edge marking `W`,
     their pullback stability, `SSet.opFunctor` duality, and automatic local constancy of
     pullbacks of fibrations over a target quasicategory `L` along a `W`-inverting map `ell`.
   - Yoneda recognition `isBicategoricalEquivalence_of_internalHomPrecomp` and
     `isBicategoricalEquivalence_of_allEdges_isWLocalizationEquivalence_kanComplex` converting
     `allEdges`-localization equivalences between Kan complexes into bicategorical equivalences.

2. **Section 2 (`SingleIntervalAndInnerHornExtension`)**:
   - Single-interval descent `singleInterval_locallyConstant_leftFibrantReplacement_isBicategoricalEquivalence`
     for Kan fibrations over `Δ[1]` along `Δ[1] ↪ nerve EquivalenceInterval`, plus its exact dual.
   - Inner-horn fiberwise extension for left fibrations along `Λ[n + 1, k] ↪ Δ[n + 1]` (`0 < k < n + 1`).

3. **Section 3 (`TrivialFibrationRealignment`)**:
   - Dependent-product realignment of trivial Kan fibrations along any monomorphism `i : A ↪ B`,
     strictifying a trivial fibration `v : E ↠ pullback i q` to a strict pullback `pullback i q' ≅ E`.

4. **Section 4 (`DescentFromOverLModel`)**:
   - General descent theorem: whenever `p_A : E_A ⟶ A.obj` is equivalent over `A` to the pullback
     of a left fibration `p' : E' ⟶ L.obj` whose pullback `A ×_L E' ⟶ E'` is a `p_pb⁻¹(W)`-localization,
     the canonical over-`L` lift `leftFibrantReplacement (p_A ≫ ell.hom) ⟶ E'` and the canonical
     over-`A` descent unit `d_A : E_A ⟶ pullback ell.hom (leftFibrantReplacementProj (p_A ≫ ell.hom))`
     are both bicategorical equivalences (plus exact dual for right fibrations).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace LocallyConstantFibrationDescent

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial
open scoped SSet.modelCategoryQuillen
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Locally Constant Left & Right Fibrations and Kan Yoneda Recognition -/

section LocallyConstantFibrationsAndKanYoneda

/-- A `LeftFibration p : E ⟶ B` is **locally constant** along an edge marking `W : EdgeMarking B`
if for every `W`-marked edge `w : B _⦋1⦌`, the pullback of `p` along `w : Δ[1] ⟶ B` is also a
`RightFibration` (and hence a Kan fibration over `Δ[1]`). -/
def LocallyConstantLeftFibration {E B : SSet.{u}} (W : EdgeMarking B) (p : E ⟶ B)
    [LeftFibration p] : Prop :=
  ∀ w : B _⦋1⦌, W.marked w → RightFibration (pullback.fst (SSet.yonedaEquiv.symm w) p)

/-- A `RightFibration p : E ⟶ B` is **locally constant** along an edge marking `W : EdgeMarking B`
if for every `W`-marked edge `w : B _⦋1⦌`, the pullback of `p` along `w : Δ[1] ⟶ B` is also a
`LeftFibration` (and hence a Kan fibration over `Δ[1]`). -/
def LocallyConstantRightFibration {E B : SSet.{u}} (W : EdgeMarking B) (p : E ⟶ B)
    [RightFibration p] : Prop :=
  ∀ w : B _⦋1⦌, W.marked w → LeftFibration (pullback.fst (SSet.yonedaEquiv.symm w) p)

/-- `LocallyConstantLeftFibration` is stable under pullback along any marking-preserving map. -/
theorem locallyConstantLeftFibration_pullback
    {E B A : SSet.{u}} {WA : EdgeMarking A} {WB : EdgeMarking B}
    (f : A ⟶ B) (hf : ∀ w, WA.marked w → WB.marked (f.app (op ⦋1⦌) w))
    (p : E ⟶ B) [LeftFibration p] (hlc : LocallyConstantLeftFibration WB p) :
    have : LeftFibration (pullback.fst f p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback f p)
    LocallyConstantLeftFibration WA (pullback.fst f p) := by
  dsimp only
  have : LeftFibration (pullback.fst f p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback f p)
  intro w hw
  have hRightB : RightFibration (pullback.fst (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p) :=
    hlc (f.app (op ⦋1⦌) w) (hf w hw)
  have hcomp : SSet.yonedaEquiv.symm w ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hpaste : IsPullback
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst f p))
      (pullback.snd (SSet.yonedaEquiv.symm w) (pullback.fst f p) ≫ pullback.snd f p)
      (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p := by
    rw [← hcomp]
    exact (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm w) (pullback.fst f p)).paste_vert
      (IsPullback.of_hasPullback f p)
  let hiso := hpaste.isoPullback
  have hsq : IsPullback hiso.hom
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst f p))
      (pullback.fst (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p)
      (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hpaste.isoPullback_hom_fst⟩
  exact rightFibration_of_isPullback hsq.flip

/-- `LocallyConstantRightFibration` is stable under pullback along any marking-preserving map. -/
theorem locallyConstantRightFibration_pullback
    {E B A : SSet.{u}} {WA : EdgeMarking A} {WB : EdgeMarking B}
    (f : A ⟶ B) (hf : ∀ w, WA.marked w → WB.marked (f.app (op ⦋1⦌) w))
    (p : E ⟶ B) [RightFibration p] (hlc : LocallyConstantRightFibration WB p) :
    have : RightFibration (pullback.fst f p) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback f p)
    LocallyConstantRightFibration WA (pullback.fst f p) := by
  dsimp only
  have : RightFibration (pullback.fst f p) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback f p)
  intro w hw
  have hLeftB : LeftFibration (pullback.fst (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p) :=
    hlc (f.app (op ⦋1⦌) w) (hf w hw)
  have hcomp : SSet.yonedaEquiv.symm w ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hpaste : IsPullback
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst f p))
      (pullback.snd (SSet.yonedaEquiv.symm w) (pullback.fst f p) ≫ pullback.snd f p)
      (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p := by
    rw [← hcomp]
    exact (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm w) (pullback.fst f p)).paste_vert
      (IsPullback.of_hasPullback f p)
  let hiso := hpaste.isoPullback
  have hsq : IsPullback hiso.hom
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst f p))
      (pullback.fst (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) w)) p)
      (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hpaste.isoPullback_hom_fst⟩
  exact leftFibration_of_isPullback hsq.flip

/-- Two `m`-simplices of `nerve EquivalenceInterval` with the same vertices are equal. -/
private lemma nerveEquivInterval_ext {m : ℕ}
    (x y : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋m⦌)
    (hobj : ∀ i : Fin (m + 1), x.obj i = y.obj i) : x = y := by
  apply ComposableArrows.ext hobj
  intro i hij
  rfl

/-- Evaluating vertex `i` of `SSet.yonedaEquiv f` for `f : Δ[m] ⟶ nerve EquivalenceInterval`. -/
private lemma nerveEquivInterval_yonedaEquiv_obj {m : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u}) (i : Fin (m + 1)) :
    (SSet.yonedaEquiv f).obj i =
      (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)).obj 0 := by
  have hnat := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op
    (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋m⦌))
  have hconst : (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋m⦌)) = SSet.stdSimplex.obj₀Equiv.symm i := by
    apply SSet.stdSimplex.ext; intro j; rfl
  rw [hconst] at hnat
  exact (congrArg (fun z ↦ z.obj 0) hnat).symm

/-- `nerve EquivalenceInterval` is a Kan complex. -/
private instance kanComplex_nerve_equivInterval :
    SSet.KanComplex (CategoryTheory.nerve EquivalenceInterval.{u}) := by
  apply quasicategory_all_edges_equivalences_kan
  intro s
  exact edgeIsEquivalence_nerve_equivInterval (SSet.Edge.mk' s)

/-- Any `LeftFibration p : E ⟶ nerve EquivalenceInterval` is also a `RightFibration` (hence a
Kan fibration), because `E` is a Kan complex and `nerve EquivalenceInterval` is 0-coskeletal. -/
theorem rightFibration_of_leftFibration_over_equivInterval
    {E : SSet.{u}} (p : E ⟶ CategoryTheory.nerve EquivalenceInterval.{u}) [LeftFibration p] :
    RightFibration p := by
  have hKanE : SSet.KanComplex E := kanComplex_of_leftFibration p
  refine ⟨?_⟩
  intro A B i hi
  rcases hi with @⟨n, k, hk⟩
  by_cases hkn : k.val < n + 1
  · exact LeftFibration.hasLiftingProperty p (Fin.lt_def.2 hkn)
  · have hkeq : k = Fin.last (n + 1) := Fin.ext (by
      change k.val = n + 1
      have := k.isLt
      omega)
    subst hkeq
    cases n with
    | zero =>
      -- `Λ[1, 1] ↪ Δ[1]`: lift the reverse edge forward via `LeftFibration`, then invert in Kan `E`.
      constructor
      intro u v sq
      let vSimp := SSet.yonedaEquiv v
      have h1Mem : SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) ∈
          (SSet.horn.{u} 1 (1 : Fin 2)).obj (op ⦋0⦌) := by
        intro h
        have h0 : (0 : Fin 2) ∈ Set.univ := trivial
        rw [← h] at h0
        rcases h0 with ⟨j, hj⟩ | h0
        · fin_cases j
          exact absurd hj (by decide)
        · exact absurd h0 (by decide)
      let e₁ : E _⦋0⦌ := u.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), h1Mem⟩
      have he₁_p : p.app (op ⦋0⦌) e₁ =
          v.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        have h1 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) sq.w)
          ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), h1Mem⟩
        exact h1
      let vRev : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋1⦌ :=
        ComposableArrows.mkOfObjOfMapSucc
          (fun i : Fin 2 ↦ if i = 0 then vSimp.obj 1 else vSimp.obj 0) (fun _ ↦ PUnit.unit)
      have hsqRev : CommSq (SSet.yonedaEquiv.symm e₁)
          (SSet.stdSimplex.δ (1 : Fin 2)) p (SSet.yonedaEquiv.symm vRev) := by
        refine ⟨?_⟩
        apply SSet.yonedaEquiv.injective
        apply nerveEquivInterval_ext
        intro i
        fin_cases i
        rw [nerveEquivInterval_yonedaEquiv_obj, nerveEquivInterval_yonedaEquiv_obj]
        have h1 : (SSet.yonedaEquiv.symm e₁ ≫ p).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) e₁ := by
          have h0 : (SSet.yonedaEquiv.symm e₁).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = e₁ := by
            simp
          exact congrArg (p.app (op ⦋0⦌)) h0
        have h2 : ((SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm vRev).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm 0)).obj 0 = vSimp.obj 1 := by
          have hδ : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
              SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
            apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
          change ((SSet.yonedaEquiv.symm vRev).app (op ⦋0⦌)
            ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).obj 0 = vSimp.obj 1
          rw [hδ, ← nerveEquivInterval_yonedaEquiv_obj, Equiv.apply_symm_apply]
          rfl
        change ((SSet.yonedaEquiv.symm e₁ ≫ p).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0)).obj 0 =
          ((SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm vRev).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm 0)).obj 0
        rw [h1, he₁_p, h2, ← nerveEquivInterval_yonedaEquiv_obj]
      have : HasLiftingProperty (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p :=
        leftAnodyneExtensions_hasLiftingProperty deltaOne_mem_leftAnodyneExtensions
      let fMap : (Δ[1] : SSet.{u}) ⟶ E := hsqRev.lift
      have : SSet.Quasicategory E := inferInstance
      let fEdge := SSet.Edge.mk' (SSet.yonedaEquiv fMap)
      have hfEq : EdgeIsEquivalence fEdge := edgeIsEquivalence_of_kan E fEdge
      obtain ⟨γE, hγE⟩ := exists_equivIntervalMap_of_edgeIsEquivalence fEdge hfEq
      let revEdge : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
        SSet.yonedaEquiv.symm (ComposableArrows.mkOfObjOfMapSucc
          (fun i : Fin 2 ↦ if i = 0 then equivalenceIntervalOne.{u} else equivalenceIntervalZero.{u})
          (fun _ ↦ PUnit.unit))
      let l : (Δ[1] : SSet.{u}) ⟶ E := revEdge ≫ γE
      have hγE_f : equivalenceIntervalInclusion.{u} ≫ γE = fMap := by
        rw [hγE]
        exact Equiv.symm_apply_apply SSet.yonedaEquiv fMap
      have hl1 : l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = e₁ := by
        have hrev1 : revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
            equivalenceIntervalInclusion.{u}.app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          apply nerveEquivInterval_ext; intro i; fin_cases i
          change (revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).obj 0 =
            (equivalenceIntervalInclusion.{u}.app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).obj 0
          rw [← nerveEquivInterval_yonedaEquiv_obj revEdge (1 : Fin 2),
            ← nerveEquivInterval_yonedaEquiv_obj equivalenceIntervalInclusion.{u} (0 : Fin 2)]
          rfl
        change γE.app (op ⦋0⦌) (revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = e₁
        rw [hrev1]
        have hf0 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hγE_f)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
        have hfl := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hsqRev.fac_left)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
        have hδ1 : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
            SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
          apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
        have h0 : (SSet.yonedaEquiv.symm e₁).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = e₁ := by
          simp
        have hfl : fMap.app (op ⦋0⦌) ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e₁ :=
          hfl.trans h0
        rw [hδ1] at hfl
        exact hf0.trans hfl
      have hl0 : l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          fMap.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        have hrev0 : revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
            equivalenceIntervalInclusion.{u}.app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          apply nerveEquivInterval_ext; intro i; fin_cases i
          change (revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).obj 0 =
            (equivalenceIntervalInclusion.{u}.app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).obj 0
          rw [← nerveEquivInterval_yonedaEquiv_obj revEdge (0 : Fin 2),
            ← nerveEquivInterval_yonedaEquiv_obj equivalenceIntervalInclusion.{u} (1 : Fin 2)]
          rfl
        change γE.app (op ⦋0⦌) (revEdge.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = _
        rw [hrev0]
        exact congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hγE_f)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      refine ⟨⟨{
        l := l
        fac_left := by
          ext U ⟨x, hx⟩
          have hxconst : x = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            apply SSet.stdSimplex.ext
            intro j
            have hmem : ∀ i, (SSet.stdSimplex.objEquiv x).toOrderHom i = (1 : Fin 2) := by
              intro i
              by_contra hne
              have h0 : (SSet.stdSimplex.objEquiv x).toOrderHom i = (0 : Fin 2) := by
                have hval : ((SSet.stdSimplex.objEquiv x).toOrderHom i).val < 2 :=
                  ((SSet.stdSimplex.objEquiv x).toOrderHom i).isLt
                have hne' : ((SSet.stdSimplex.objEquiv x).toOrderHom i).val ≠ 1 :=
                  fun hv ↦ hne (Fin.ext hv)
                exact Fin.ext (by omega)
              apply hx
              ext k
              simp only [Set.mem_univ, iff_true]
              fin_cases k
              · exact Or.inl ⟨i, h0⟩
              · exact Or.inr rfl
            exact hmem j
          have hxSub : (⟨x, hx⟩ : (SSet.horn.{u} (0 + 1) (Fin.last (0 + 1))).toSSet.obj U) =
              (SSet.horn.{u} (0 + 1) (Fin.last (0 + 1))).toSSet.map
                (SimplexCategory.const U.unop ⦋0⦌ 0).op
                ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), h1Mem⟩ :=
            Subtype.ext hxconst
          rw [hxSub]
          have hu1 : u.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), h1Mem⟩ = e₁ := rfl
          have hnatL := NatTrans.naturality_apply l (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
          have hnatU := NatTrans.naturality_apply u (SimplexCategory.const U.unop ⦋0⦌ 0).op
            ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), h1Mem⟩
          change l.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = _
          rw [hnatL, hl1, ← hu1, ← hnatU]
          rfl
        fac_right := by
          apply SSet.yonedaEquiv.injective
          apply nerveEquivInterval_ext
          intro i
          rw [nerveEquivInterval_yonedaEquiv_obj, nerveEquivInterval_yonedaEquiv_obj]
          fin_cases i
          · change (p.app (op ⦋0⦌) (l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).obj 0 = _
            rw [hl0]
            have hfr := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hsqRev.fac_right)
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
            change ((fMap ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).obj 0 = _
            rw [hfr, ← nerveEquivInterval_yonedaEquiv_obj, ← nerveEquivInterval_yonedaEquiv_obj]
            rfl
          · change (p.app (op ⦋0⦌) (l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).obj 0 = _
            rw [hl1, he₁_p]; rfl }⟩⟩
    | succ m =>
      constructor
      intro u v sq
      obtain ⟨l, hl⟩ := hKanE.hornFilling u
      refine ⟨⟨{
        l := l
        fac_left := hl.symm
        fac_right := by
          apply SSet.yonedaEquiv.injective
          apply nerveEquivInterval_ext
          intro i
          rw [nerveEquivInterval_yonedaEquiv_obj, nerveEquivInterval_yonedaEquiv_obj]
          have hiMem : SSet.stdSimplex.obj₀Equiv.symm i ∈
              (SSet.horn.{u} (m + 2) (Fin.last (m + 2))).obj (op ⦋0⦌) := by
            intro h
            by_cases hi0 : i = (0 : Fin (m + 3))
            · have h1 : (1 : Fin (m + 3)) ∈ Set.univ := trivial
              rw [← h] at h1
              rcases h1 with ⟨j, hj⟩ | h1
              · fin_cases j
                have : (i : Fin (m + 3)) = (1 : Fin (m + 3)) := hj
                rw [hi0] at this; exact absurd (congrArg Fin.val this) (by simp)
              · exact absurd (congrArg Fin.val h1) (by simp)
            · have h0 : (0 : Fin (m + 3)) ∈ Set.univ := trivial
              rw [← h] at h0
              rcases h0 with ⟨j, hj⟩ | h0
              · fin_cases j
                exact hi0 hj
              · exact absurd (congrArg Fin.val h0) (by simp)
          have h1 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hl.symm)
            ⟨SSet.stdSimplex.obj₀Equiv.symm i, hiMem⟩
          have h2 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) sq.w)
            ⟨SSet.stdSimplex.obj₀Equiv.symm i, hiMem⟩
          have h3 : (l ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
              v.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) := by
            change p.app (op ⦋0⦌) (l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) = _
            rw [show l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
              u.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm i, hiMem⟩ from h1]
            exact h2
          exact congrArg (fun z ↦ z.obj 0) h3 }⟩⟩

/-- Pulling back any `LeftFibration p' : E' ⟶ L.obj` along a `W`-inverting map `ell : A ⟶ L`
produces a `W`-locally constant `LeftFibration` over `A.obj`. -/
theorem locallyConstantLeftFibration_pullback_of_invertsMarkedEdges
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hinv : InvertsMarkedEdges W ell.hom)
    {E' : SSet.{u}} (p' : E' ⟶ L.obj) [LeftFibration p'] :
    have : LeftFibration (pullback.fst ell.hom p') :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
    LocallyConstantLeftFibration W (pullback.fst ell.hom p') := by
  dsimp only
  have : LeftFibration (pullback.fst ell.hom p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
  intro w hw
  have heq : EdgeIsEquivalence ((SSet.Edge.mk' w).map ell.hom) := hinv w hw
  obtain ⟨γ, hγ⟩ := exists_equivIntervalMap_of_edgeIsEquivalence ((SSet.Edge.mk' w).map ell.hom) heq
  have hcomp : SSet.yonedaEquiv.symm w ≫ ell.hom = equivalenceIntervalInclusion.{u} ≫ γ := by
    rw [hγ]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have : LeftFibration (pullback.fst γ p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback γ p')
  have hRightJ : RightFibration (pullback.fst γ p') :=
    rightFibration_of_leftFibration_over_equivInterval (pullback.fst γ p')
  have hRightD1 : RightFibration (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p')) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have hpaste1 : IsPullback
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p'))
      (pullback.snd (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') ≫ pullback.snd ell.hom p')
      (equivalenceIntervalInclusion.{u} ≫ γ) p' := by
    rw [← hcomp]
    exact (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p')).paste_vert
      (IsPullback.of_hasPullback ell.hom p')
  have hpaste2 : IsPullback
      (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p'))
      (pullback.snd equivalenceIntervalInclusion.{u} (pullback.fst γ p') ≫ pullback.snd γ p')
      (equivalenceIntervalInclusion.{u} ≫ γ) p' :=
    (IsPullback.of_hasPullback equivalenceIntervalInclusion.{u} (pullback.fst γ p')).paste_vert
      (IsPullback.of_hasPullback γ p')
  let hiso : pullback (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') ≅
      pullback equivalenceIntervalInclusion.{u} (pullback.fst γ p') :=
    hpaste1.isoIsPullback _ _ hpaste2
  have hfst : hiso.hom ≫ pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p') =
      pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') :=
    hpaste1.isoIsPullback_hom_fst _ _ hpaste2
  have hsq : IsPullback hiso.hom
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p'))
      (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p'))
      (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hfst⟩
  exact rightFibration_of_isPullback hsq.flip

/-- Exact dual: any `RightFibration p : E ⟶ nerve EquivalenceInterval` is also a `LeftFibration`. -/
theorem leftFibration_of_rightFibration_over_equivInterval
    {E : SSet.{u}} (p : E ⟶ CategoryTheory.nerve EquivalenceInterval.{u}) [RightFibration p] :
    LeftFibration p := by
  have hOp : LeftFibration (SSet.opFunctor.{u}.map p) :=
    (rightFibration_iff_leftFibration_op p).1 ‹RightFibration p›
  let opIso : SSet.opFunctor.{u}.obj (CategoryTheory.nerve EquivalenceInterval.{u}) ≅
      CategoryTheory.nerve EquivalenceInterval.{u} :=
    NatIso.ofComponents (fun U ↦
      Equiv.toIso
        { toFun := fun x ↦ ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ x.obj i.rev) (fun _ ↦ PUnit.unit)
          invFun := fun y ↦ ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ y.obj i.rev) (fun _ ↦ PUnit.unit)
          left_inv := fun x ↦ by
            apply nerveEquivInterval_ext
            intro i; simp [ComposableArrows.mkOfObjOfMapSucc]
          right_inv := fun y ↦ by
            apply nerveEquivInterval_ext
            intro i; simp [ComposableArrows.mkOfObjOfMapSucc] })
      (fun {U V} α ↦ by
        ext x
        apply nerveEquivInterval_ext
        intro i
        change ((CategoryTheory.nerve EquivalenceInterval.{u}).map
          (SimplexCategory.rev.map α.unop).op x).obj i.rev =
          x.obj (α.unop.toOrderHom i).rev
        exact congrArg x.obj (by
          change (α.unop.toOrderHom i.rev.rev).rev = (α.unop.toOrderHom i).rev
          rw [Fin.rev_rev]))
  have : LeftFibration (SSet.opFunctor.{u}.map p ≫ opIso.hom) :=
    leftFibration_of_isPullback
      (IsPullback.of_horiz_isIso
        (fst := 𝟙 _) (snd := SSet.opFunctor.{u}.map p ≫ opIso.hom)
        (f := SSet.opFunctor.{u}.map p) (g := opIso.inv)
        ⟨by rw [Category.id_comp, Category.assoc, opIso.hom_inv_id, Category.comp_id]⟩).flip
  have hRight : RightFibration (SSet.opFunctor.{u}.map p ≫ opIso.hom) :=
    rightFibration_of_leftFibration_over_equivInterval (SSet.opFunctor.{u}.map p ≫ opIso.hom)
  have hRightOp : RightFibration (SSet.opFunctor.{u}.map p) :=
    rightFibration_of_isPullback
      (IsPullback.of_horiz_isIso
        (fst := 𝟙 _) (snd := SSet.opFunctor.{u}.map p)
        (f := SSet.opFunctor.{u}.map p ≫ opIso.hom) (g := opIso.hom)
        ⟨by rw [Category.id_comp]⟩).flip
  have hLeftOpOp : LeftFibration (SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map p)) :=
    (rightFibration_iff_leftFibration_op (SSet.opFunctor.{u}.map p)).1 hRightOp
  have hpb : IsPullback
      (SSet.opFunctorCompOpFunctorIso.app E).inv
      p
      (SSet.opFunctor.map (SSet.opFunctor.map p))
      (SSet.opFunctorCompOpFunctorIso.app (CategoryTheory.nerve EquivalenceInterval.{u})).inv :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.inv.naturality p).symm⟩
  exact leftFibration_of_isPullback hpb.flip

/-- Exact dual: pulling back any `RightFibration p' : E' ⟶ L.obj` along a `W`-inverting map
`ell : A ⟶ L` produces a `W`-locally constant `RightFibration` over `A.obj`. -/
theorem locallyConstantRightFibration_pullback_of_invertsMarkedEdges
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hinv : InvertsMarkedEdges W ell.hom)
    {E' : SSet.{u}} (p' : E' ⟶ L.obj) [RightFibration p'] :
    have : RightFibration (pullback.fst ell.hom p') :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
    LocallyConstantRightFibration W (pullback.fst ell.hom p') := by
  dsimp only
  have : RightFibration (pullback.fst ell.hom p') :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
  intro w hw
  have heq : EdgeIsEquivalence ((SSet.Edge.mk' w).map ell.hom) := hinv w hw
  obtain ⟨γ, hγ⟩ := exists_equivIntervalMap_of_edgeIsEquivalence ((SSet.Edge.mk' w).map ell.hom) heq
  have hcomp : SSet.yonedaEquiv.symm w ≫ ell.hom = equivalenceIntervalInclusion.{u} ≫ γ := by
    rw [hγ]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have : RightFibration (pullback.fst γ p') :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback γ p')
  have hLeftJ : LeftFibration (pullback.fst γ p') :=
    leftFibration_of_rightFibration_over_equivInterval (pullback.fst γ p')
  have hLeftD1 : LeftFibration (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p')) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have hpaste1 : IsPullback
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p'))
      (pullback.snd (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') ≫ pullback.snd ell.hom p')
      (equivalenceIntervalInclusion.{u} ≫ γ) p' := by
    rw [← hcomp]
    exact (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p')).paste_vert
      (IsPullback.of_hasPullback ell.hom p')
  have hpaste2 : IsPullback
      (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p'))
      (pullback.snd equivalenceIntervalInclusion.{u} (pullback.fst γ p') ≫ pullback.snd γ p')
      (equivalenceIntervalInclusion.{u} ≫ γ) p' :=
    (IsPullback.of_hasPullback equivalenceIntervalInclusion.{u} (pullback.fst γ p')).paste_vert
      (IsPullback.of_hasPullback γ p')
  let hiso : pullback (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') ≅
      pullback equivalenceIntervalInclusion.{u} (pullback.fst γ p') :=
    hpaste1.isoIsPullback _ _ hpaste2
  have hfst : hiso.hom ≫ pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p') =
      pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p') :=
    hpaste1.isoIsPullback_hom_fst _ _ hpaste2
  have hsq : IsPullback hiso.hom
      (pullback.fst (SSet.yonedaEquiv.symm w) (pullback.fst ell.hom p'))
      (pullback.fst equivalenceIntervalInclusion.{u} (pullback.fst γ p'))
      (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hfst⟩
  exact leftFibration_of_isPullback hsq.flip

/-- Every edge in a `LeftFibration p : E ⟶ B` over a quasicategory `B` whose image in `B` is an
equivalence is itself an equivalence in `E`. -/
theorem edgeIsEquivalence_of_leftFibration_map
    {E B : SSet.{u}} [SSet.Quasicategory B] (p : E ⟶ B) [LeftFibration p]
    {x y : E _⦋0⦌} (e : SSet.Edge x y)
    (he : EdgeIsEquivalence (e.map p)) :
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    EdgeIsEquivalence e := by
  dsimp only
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  exact LeftFibration.edgeIsEquivalence_of_map p e he

/-- Exact dual: every edge in a `RightFibration p : E ⟶ B` over a quasicategory `B` whose image
in `B` is an equivalence is itself an equivalence in `E`. -/
theorem edgeIsEquivalence_of_rightFibration_map
    {E B : SSet.{u}} [SSet.Quasicategory B] (p : E ⟶ B) [RightFibration p]
    {x y : E _⦋0⦌} (e : SSet.Edge x y)
    (he : EdgeIsEquivalence (e.map p)) :
    have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
    EdgeIsEquivalence e := by
  dsimp only
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  exact RightFibration.edgeIsEquivalence_of_map p e he

end LocallyConstantFibrationsAndKanYoneda

/-! ## Section 2: `QCat` Yoneda, Kan `allEdges` Recognition, and Single-Interval Descent (`Δ[1] ↪ J`) -/

section YonedaAndSingleIntervalDescent

private lemma kanComplex_stdSimplex0_local : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma quasicategory_stdSimplex1_local : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma quasicategory_stdSimplex0_local : SSet.Quasicategory (Δ[0] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 0).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 0).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma isBicategoricalEquivalence_of_iso_local {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory _ _
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private lemma edgeIsEquivalence_of_edge_eq_local {X : SSet.{u}} [SSet.Quasicategory X]
    {a₁ b₁ a₂ b₂ : X _⦋0⦌} (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂)
    (heq : e₁.edge = e₂.edge) (h₁ : EdgeIsEquivalence e₁) : EdgeIsEquivalence e₂ := by
  have ha : a₁ = a₂ := by rw [← e₁.src_eq, heq, e₂.src_eq]
  have hb : b₁ = b₂ := by rw [← e₁.tgt_eq, heq, e₂.tgt_eq]
  subst ha; subst hb
  have : e₁ = e₂ := by cases e₁; cases e₂; cases heq; rfl
  rwa [← this]

private lemma edgeIsEquivalence_map_local {X Y : SSet.{u}}
    [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (f : X ⟶ Y) {a b : X _⦋0⦌} (e : SSet.Edge a b) (he : EdgeIsEquivalence e) :
    EdgeIsEquivalence (e.map f) := by
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := he
  change IsIso (SSet.Truncated.HomotopyCategory.homMk (e.map f).toTruncated)
  have hmap : SSet.Truncated.HomotopyCategory.homMk (e.map f).toTruncated =
      (SSet.hoFunctor.map f).toFunctor.map
        (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := rfl
  rw [hmap]
  infer_instance

/-- **Yoneda in `SSet.QCat`**: a morphism `f : A ⟶ B` of quasicategories is a bicategorical
equivalence if precomposition `internalHomPrecomp f.hom Q.obj : Fun(B, Q) ⟶ Fun(A, Q)` is a
bicategorical equivalence for every quasicategory `Q`. -/
theorem isBicategoricalEquivalence_of_internalHomPrecomp
    {A B : SSet.QCat.{u}} (f : A ⟶ B)
    (hfPre : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp f.hom Q.obj) :
          internalHomQCat B.obj Q.obj (@quasicategory_ihom B.obj Q.obj Q.property) ⟶
            internalHomQCat A.obj Q.obj (@quasicategory_ihom A.obj Q.obj Q.property))) :
    IsBicategoricalEquivalence f := by
  have _ : (SSet.hoFunctor.map (internalHomPrecomp f.hom A.obj)).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence (hfPre A)
  let idA : SSet.hoFunctor.obj ((ihom A.obj).obj A.obj) :=
    SSet.HomotopyCategory.objEquiv.symm
      (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (𝟙 A : A ⟶ A).hom))
  let gObj := ((SSet.hoFunctor.map (internalHomPrecomp f.hom A.obj)).toFunctor).objPreimage idA
  let gIso := ((SSet.hoFunctor.map (internalHomPrecomp f.hom A.obj)).toFunctor).objObjPreimageIso idA
  let g : B ⟶ A :=
    ObjectProperty.homMk (internalHomVertexMap B.obj A.obj (SSet.HomotopyCategory.objEquiv gObj))
  let _ : Category (A ⟶ A) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory _ _
  have hfg : Nonempty (f ≫ g ≅ 𝟙 A) := by
    let _ : SSet.Quasicategory A.obj := A.property
    let _ : SSet.Quasicategory ((ihom A.obj).obj A.obj) := quasicategory_ihom
    have hEqVert :
        (SSet.hoFunctor.map (internalHomPrecomp f.hom A.obj)).toFunctor.obj gObj =
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (f ≫ g).hom)) := by
      apply SSet.HomotopyCategory.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply (SSet.unitHomEquiv _).symm.injective
      rw [Equiv.symm_apply_apply]
      apply MonoidalClosed.uncurry_injective
      have hu : MonoidalClosed.uncurry
          ((SSet.unitHomEquiv ((ihom A.obj).obj A.obj)).symm
            (SSet.HomotopyCategory.objEquiv
              ((SSet.hoFunctor.map (internalHomPrecomp f.hom A.obj)).toFunctor.obj gObj))) =
          (ρ_ A.obj).hom ≫ (f ≫ g).hom := by
        have h1 := internalHomVertexMap_precomp f.hom
          (SSet.HomotopyCategory.objEquiv gObj)
        dsimp only [internalHomVertexMap, MonoidalClosed.uncurry'] at h1
        have h2 := congrArg ((ρ_ A.obj).hom ≫ ·) h1
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
        exact h2
      rw [hu]
      simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
    have hIso' :
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (f ≫ g).hom)) ≅
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (𝟙 A : A ⟶ A).hom)) :=
      (eqToIso hEqVert.symm).trans gIso
    obtain ⟨eEdge, heEdge⟩ :=
      homotopyCategory_homMk_surjective_of_quasicategory hIso'.hom
    let eFull : SSet.Edge
        (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (f ≫ g).hom))
        (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (𝟙 A : A ⟶ A).hom)) :=
      { edge := eEdge.edge
        src_eq := by simp [eEdge.src_eq]
        tgt_eq := by simp [eEdge.tgt_eq] }
    have heEq : EdgeIsEquivalence eFull := by
      change IsIso (SSet.Truncated.HomotopyCategory.homMk eFull.toTruncated)
      have htr : eFull.toTruncated = eEdge := by
        apply SSet.Truncated.Edge.ext
        rfl
      rw [htr, heEdge]
      infer_instance
    exact ⟨twoIsoOfInternalHomEquivalenceEdge (X := A) (Y := A) eFull heEq⟩
  obtain ⟨η⟩ := hfg
  have hFF : IsWhiskerLeftFullyFaithful f := by
    intro Q h₁ h₂
    have _ : (SSet.hoFunctor.map (internalHomPrecomp f.hom Q.obj)).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence (hfPre Q)
    exact whiskerLeft_bijective_of_hoFunctor_precomp_fullyFaithful f
      inferInstance inferInstance h₁ h₂
  let θ : f ≫ (g ≫ f) ≅ f ≫ (𝟙 B) :=
    (Bicategory.associator f g f).symm ≪≫ (Bicategory.whiskerRightIso η f) ≪≫
      Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm
  obtain ⟨εHom, hεHom⟩ := (hFF B (g ≫ f) (𝟙 B)).2 θ.hom
  obtain ⟨εInv, hεInv⟩ := (hFF B (𝟙 B) (g ≫ f)).2 θ.inv
  have hεLR : εHom ≫ εInv = 𝟙 (g ≫ f) := by
    apply (hFF B (g ≫ f) (g ≫ f)).1
    dsimp only at hεHom hεInv ⊢
    rw [Bicategory.whiskerLeft_comp, hεHom, hεInv, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  have hεRL : εInv ≫ εHom = 𝟙 (𝟙 B) := by
    apply (hFF B (𝟙 B) (𝟙 B)).1
    dsimp only at hεHom hεInv ⊢
    rw [Bicategory.whiskerLeft_comp, hεInv, hεHom, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  let ε : g ≫ f ≅ 𝟙 B := { hom := εHom, inv := εInv, hom_inv_id := hεLR, inv_hom_id := hεRL }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, rfl⟩

/-- When `K` is a `KanComplex`, every functor `K ⟶ Q` inverts every edge of `K`, so the inclusion
`relativeInternalHom (allEdges K) Q.obj ↪ (ihom K).obj Q.obj` is an isomorphism in `SSet`. -/
lemma relativeInternalHom_allEdges_isIso_of_kanComplex
    (K : SSet.{u}) [K.KanComplex] (Q : SSet.QCat.{u}) :
    IsIso (relativeInternalHom (allEdges K) Q.obj).ι := by
  have : SSet.Quasicategory K := inferInstance
  have : SSet.Quasicategory Q.obj := Q.property
  have hmem : ∀ (U : SimplexCategoryᵒᵖ) (x : ((ihom K).obj Q.obj).obj U),
      x ∈ (relativeInternalHom (allEdges K) Q.obj).obj U := by
    intro U x i e _
    have heKan : EdgeIsEquivalence (SSet.Edge.mk' e) :=
      edgeIsEquivalence_of_kan K (SSet.Edge.mk' e)
    exact edgeIsEquivalence_map_local (internalHomVertexMap K Q.obj _) (SSet.Edge.mk' e) heKan
  refine ⟨⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x, hmem U x⟩, naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩⟩
  · ext U ⟨x, hx⟩; rfl
  · ext U x; rfl

/-- **Kan-complex `allEdges` recognition**: a map `u : K₁ ⟶ K₂` between Kan complexes that is an
`allEdges`-`IsWLocalizationEquivalence` is a bicategorical equivalence in `SSet.QCat`. -/
theorem isBicategoricalEquivalence_of_allEdges_isWLocalizationEquivalence_kanComplex
    {K₁ K₂ : SSet.{u}} [K₁.KanComplex] [K₂.KanComplex]
    (u : K₁ ⟶ K₂)
    (hu : IsWLocalizationEquivalence (allEdges K₁) (allEdges K₂) u (fun _ _ ↦ trivial)) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk u : (⟨K₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨K₂, inferInstance⟩) := by
  apply isBicategoricalEquivalence_of_internalHomPrecomp
  intro Q
  have hIso1 : IsIso (relativeInternalHom (allEdges K₁) Q.obj).ι :=
    relativeInternalHom_allEdges_isIso_of_kanComplex K₁ Q
  have hIso2 : IsIso (relativeInternalHom (allEdges K₂) Q.obj).ι :=
    relativeInternalHom_allEdges_isIso_of_kanComplex K₂ Q
  let ι₁Q :
      relativeInternalHomQCat (allEdges K₁) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ≅
      internalHomQCat K₁ Q.obj (@quasicategory_ihom K₁ Q.obj Q.property) :=
    ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges K₁) Q.obj).ι)
  let ι₂Q :
      relativeInternalHomQCat (allEdges K₂) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ≅
      internalHomQCat K₂ Q.obj (@quasicategory_ihom K₂ Q.obj Q.property) :=
    ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges K₂) Q.obj).ι)
  have hsq :
      ι₂Q.hom ≫
        (ObjectProperty.homMk (internalHomPrecomp u Q.obj) :
          internalHomQCat K₂ Q.obj (@quasicategory_ihom K₂ Q.obj Q.property) ⟶
            internalHomQCat K₁ Q.obj (@quasicategory_ihom K₁ Q.obj Q.property)) =
      relativeInternalHomPrecompQCatOfMarking u (fun _ _ ↦ trivial) Q ≫ ι₁Q.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (relativeInternalHomPrecompOfMarking_comp_ι
      (WX := allEdges K₁) (WY := allEdges K₂) u (fun _ _ ↦ trivial) Q).symm
  have hRight : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking u (fun _ _ ↦ trivial) Q ≫ ι₁Q.hom) :=
    IsBicategoricalEquivalence.comp (hu Q) (isBicategoricalEquivalence_of_strictIso ι₁Q)
  have hEq := IsBicategoricalEquivalence.of_comp_left
    (isBicategoricalEquivalence_of_strictIso ι₂Q) (by rw [hsq]; exact hRight)
  exact hEq

/-- Any `leftAnodyneExtensions` morphism is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem isWLocalizationEquivalence_allEdges_of_leftAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : leftAnodyneExtensions j) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) j (fun _ _ ↦ trivial) := by
  have : RightFibration (𝟙 Y) := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have hSmooth := rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    (𝟙 Y) hj (𝟙 Y)
  let eX : pullback (j ≫ 𝟙 Y) (𝟙 Y) ≅ X :=
    asIso (pullback.fst (j ≫ 𝟙 Y) (𝟙 Y))
  let eY : pullback (𝟙 Y) (𝟙 Y) ≅ Y :=
    asIso (pullback.fst (𝟙 Y) (𝟙 Y))
  have hcomm : eX.inv ≫
      pullback.lift (pullback.fst (j ≫ 𝟙 Y) (𝟙 Y) ≫ j) (pullback.snd (j ≫ 𝟙 Y) (𝟙 Y))
        (by rw [Category.assoc]; exact pullback.condition) ≫ eY.hom = j := by
    simp [eX, eY]
  rw [← hcomm]
  exact isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (isWLocalizationEquivalence_of_iso eX.symm (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
    (isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      hSmooth
      (isWLocalizationEquivalence_of_iso eY (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)))

/-- Exact dual: any `rightAnodyneExtensions` morphism is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem isWLocalizationEquivalence_allEdges_of_rightAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) j (fun _ _ ↦ trivial) := by
  have : LeftFibration (𝟙 Y) := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have hProper := leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    (𝟙 Y) hj (𝟙 Y)
  let eX : pullback (j ≫ 𝟙 Y) (𝟙 Y) ≅ X := asIso (pullback.fst (j ≫ 𝟙 Y) (𝟙 Y))
  let eY : pullback (𝟙 Y) (𝟙 Y) ≅ Y := asIso (pullback.fst (𝟙 Y) (𝟙 Y))
  have hcomm : eX.inv ≫
      pullback.lift (pullback.fst (j ≫ 𝟙 Y) (𝟙 Y) ≫ j) (pullback.snd (j ≫ 𝟙 Y) (𝟙 Y))
        (by rw [Category.assoc]; exact pullback.condition) ≫ eY.hom = j := by
    simp [eX, eY]
  rw [← hcomm]
  exact isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (isWLocalizationEquivalence_of_iso eX.symm (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
    (isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      hProper
      (isWLocalizationEquivalence_of_iso eY (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)))

/-- **Single-interval descent (`Δ[1] ↪ J`) for locally constant left fibrations**:
if `p : E ⟶ Δ[1]` is both a `LeftFibration` and a `RightFibration`, then the canonical descent
comparison `E ⟶ pullback equivalenceIntervalInclusion (leftFibrantReplacementProj (p ≫ equivalenceIntervalInclusion))`
is a bicategorical equivalence in `SSet.QCat`. -/
theorem singleInterval_locallyConstant_leftFibrantReplacement_isBicategoricalEquivalence
    {E : SSet.{u}} (p : E ⟶ (Δ[1] : SSet.{u})) [LeftFibration p] [RightFibration p] :
    have : SSet.Quasicategory (Δ[1] : SSet.{u}) := quasicategory_stdSimplex1_local
    have : LeftFibration
        (pullback.fst equivalenceIntervalInclusion.{u}
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj
            (p ≫ equivalenceIntervalInclusion.{u}))) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback equivalenceIntervalInclusion.{u}
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj
            (p ≫ equivalenceIntervalInclusion.{u})))
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : SSet.Quasicategory
        (pullback equivalenceIntervalInclusion.{u}
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj
            (p ≫ equivalenceIntervalInclusion.{u}))) :=
      quasicategory_of_leftFibration
        (pullback.fst equivalenceIntervalInclusion.{u}
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj
            (p ≫ equivalenceIntervalInclusion.{u})))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift p
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement
            (p ≫ equivalenceIntervalInclusion.{u}))
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj
            (p ≫ equivalenceIntervalInclusion.{u})).symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback equivalenceIntervalInclusion.{u}
            (UnderSliceFibrantReplacement.leftFibrantReplacementProj
              (p ≫ equivalenceIntervalInclusion.{u})),
            inferInstance⟩) := by
  dsimp only
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := quasicategory_stdSimplex1_local
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  let ι := equivalenceIntervalInclusion.{u}
  let pJ := UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ι)
  let q := UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ι)
  let pPb := pullback.fst ι pJ
  let Φ : E ⟶ pullback ι pJ :=
    pullback.lift p q (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p ≫ ι)).symm
  have hΦp : Φ ≫ pPb = p := pullback.lift_fst _ _ _
  have : RightFibration pJ := rightFibration_of_leftFibration_over_equivInterval pJ
  have : LeftFibration pPb := leftFibration_of_isPullback (IsPullback.of_hasPullback ι pJ)
  have : RightFibration pPb := rightFibration_of_isPullback (IsPullback.of_hasPullback ι pJ)
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : SSet.Quasicategory (pullback ι pJ) := quasicategory_of_leftFibration pPb
  have hFib0 :
      have : LeftFibration (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p (SSet.stdSimplex.δ (1 : Fin 2))).flip
      have : LeftFibration (pullback.snd pPb (SSet.stdSimplex.δ (1 : Fin 2))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback pPb (SSet.stdSimplex.δ (1 : Fin 2))).flip
      have : SSet.Quasicategory (pullback p (SSet.stdSimplex.δ (1 : Fin 2))) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2)))
      have : SSet.Quasicategory (pullback pPb (SSet.stdSimplex.δ (1 : Fin 2))) :=
        SSet.quasicategory_of_innerFibration (pullback.snd pPb (SSet.stdSimplex.δ (1 : Fin 2)))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ)
            (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2)))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback pPb (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩) := by
    have : LeftFibration (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p (SSet.stdSimplex.δ (1 : Fin 2))).flip
    have : LeftFibration (pullback.snd pPb (SSet.stdSimplex.δ (1 : Fin 2))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback pPb (SSet.stdSimplex.δ (1 : Fin 2))).flip
    have : (pullback p (SSet.stdSimplex.δ (1 : Fin 2))).KanComplex :=
      kanComplex_of_leftFibration (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2)))
    have : (pullback pPb (SSet.stdSimplex.δ (1 : Fin 2))).KanComplex :=
      kanComplex_of_leftFibration (pullback.snd pPb (SSet.stdSimplex.δ (1 : Fin 2)))
    apply isBicategoricalEquivalence_of_allEdges_isWLocalizationEquivalence_kanComplex
    have hE0_E : IsWLocalizationEquivalence
        (allEdges (pullback p (SSet.stdSimplex.δ (1 : Fin 2)))) (allEdges E)
        (pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2))) (fun _ _ ↦ trivial) := by
      have hSmooth := rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
        p deltaOne_mem_leftAnodyneExtensions (𝟙 (Δ[1] : SSet.{u}))
      let eSrc : pullback p (SSet.stdSimplex.δ (1 : Fin 2)) ≅
          pullback (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) p :=
        (pullbackSymmetry p (SSet.stdSimplex.δ (1 : Fin 2))) ≪≫
          pullback.congrHom (Category.comp_id _).symm rfl
      let eTgt : pullback (𝟙 (Δ[1] : SSet.{u})) p ≅ E :=
        asIso (pullback.snd (𝟙 (Δ[1] : SSet.{u})) p)
      have hcomm : eSrc.hom ≫
          pullback.lift
            (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) p ≫
              SSet.stdSimplex.δ (1 : Fin 2))
            (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) p)
            (by rw [Category.assoc]; exact pullback.condition) ≫ eTgt.hom =
          pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) := by
        dsimp [eSrc, eTgt]
        rw [Category.assoc, pullback.lift_snd]
        simp [pullbackSymmetry]
      rw [← hcomm]
      exact isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (isWLocalizationEquivalence_of_iso eSrc (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
        (isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
          hSmooth
          (isWLocalizationEquivalence_of_iso eTgt (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)))
    have hE_EJ : IsWLocalizationEquivalence (allEdges E)
        (allEdges (UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι))) q
        (fun _ _ ↦ trivial) :=
      isWLocalizationEquivalence_allEdges_of_leftAnodyne q
        (UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne (p ≫ ι))
    have hδ1ι : SSet.stdSimplex.δ (1 : Fin 2) ≫ ι = equivalenceIntervalZeroInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      apply nerveEquivInterval_ext
      intro i; fin_cases i
      rw [nerveEquivInterval_yonedaEquiv_obj, nerveEquivInterval_yonedaEquiv_obj]
      have hδ : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      change (ι.app (op ⦋0⦌) ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).obj 0 = _
      rw [hδ, ← nerveEquivInterval_yonedaEquiv_obj ι (0 : Fin 2)]
      rfl
    have hPb0_EJ : IsWLocalizationEquivalence
        (allEdges (pullback pPb (SSet.stdSimplex.δ (1 : Fin 2))))
        (allEdges (UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι)))
        (pullback.fst pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≫ pullback.snd ι pJ)
        (fun _ _ ↦ trivial) := by
      have hSmooth := rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
        pJ leftAnodyneExtensions_equivalenceIntervalZeroInclusion.{u}
        (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}))
      have hpaste : IsPullback
          (pullback.snd pPb (SSet.stdSimplex.δ (1 : Fin 2)))
          (pullback.fst pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≫ pullback.snd ι pJ)
          (equivalenceIntervalZeroInclusion.{u} ≫ 𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}))
          pJ := by
        rw [Category.comp_id, ← hδ1ι]
        exact (IsPullback.of_hasPullback pPb (SSet.stdSimplex.δ (1 : Fin 2))).flip.paste_vert
          (IsPullback.of_hasPullback ι pJ)
      let eSrc : pullback pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≅
          pullback (equivalenceIntervalZeroInclusion.{u} ≫
            𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) pJ :=
        hpaste.isoPullback
      let eTgt : pullback (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) pJ ≅
          UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι) :=
        asIso (pullback.snd (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) pJ)
      have hcomm : eSrc.hom ≫
          pullback.lift
            (pullback.fst _ pJ ≫ equivalenceIntervalZeroInclusion.{u})
            (pullback.snd _ pJ)
            (by rw [Category.assoc]; exact pullback.condition) ≫ eTgt.hom =
          pullback.fst pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≫ pullback.snd ι pJ := by
        simp [eSrc, eTgt]
      rw [← hcomm]
      exact isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (isWLocalizationEquivalence_of_iso eSrc (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
        (isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
          hSmooth
          (isWLocalizationEquivalence_of_iso eTgt (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)))
    have hcomp :
        pullback.lift (pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ)
          (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2)))
          (by rw [Category.assoc, hΦp, pullback.condition]) ≫
        (pullback.fst pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≫ pullback.snd ι pJ) =
        pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) ≫ q := by
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      congr 1
      exact pullback.lift_snd _ _ _
    intro Q
    have h1 := hPb0_EJ Q
    have h2 := (isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hE0_E hE_EJ) Q
    have hfac :
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback pPb (SSet.stdSimplex.δ (1 : Fin 2))))
          (WY := allEdges (UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι)))
          (pullback.fst pPb (SSet.stdSimplex.δ (1 : Fin 2)) ≫ pullback.snd ι pJ)
          (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback p (SSet.stdSimplex.δ (1 : Fin 2))))
          (WY := allEdges (pullback pPb (SSet.stdSimplex.δ (1 : Fin 2))))
          (pullback.lift (pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ)
            (pullback.snd p (SSet.stdSimplex.δ (1 : Fin 2)))
            (by rw [Category.assoc, hΦp, pullback.condition]))
          (fun _ _ ↦ trivial) Q =
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback p (SSet.stdSimplex.δ (1 : Fin 2))))
          (WY := allEdges (UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι)))
          (pullback.fst p (SSet.stdSimplex.δ (1 : Fin 2)) ≫ q)
          (fun _ _ ↦ trivial) Q := by
      rw [relativeInternalHomPrecompQCatOfMarking_comp]
      congr 1
    exact IsBicategoricalEquivalence.of_comp_left h1 (by rw [hfac]; exact h2)
  have hFib1 := FiberwisePStarProd.fiber1_isBicategoricalEquivalence_of_fiber0_leftRightFibration
    p pPb Φ hΦp hFib0
  apply isBicategoricalEquivalence_of_leftFibration_fiberwise_sset
    (B := ⟨(Δ[1] : SSet.{u}), inferInstance⟩) p pPb Φ hΦp
  intro b
  dsimp only
  have hb : b = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
      b = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.obj₀Equiv b) with h0 | ⟨j, hj⟩
    · left; exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact h0)
    · right; fin_cases j
      exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact hj)
  rcases hb with rfl | rfl
  · have hEq : endpointVertex (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        SSet.stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    generalize endpointVertex (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = v at hEq ⊢
    subst hEq
    exact hFib0
  · have hEq : endpointVertex (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        SSet.stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    generalize endpointVertex (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = v at hEq ⊢
    subst hEq
    exact hFib1

end YonedaAndSingleIntervalDescent

/-! ## Section 3: Dependent-Product Realignment of Trivial Kan Fibrations along Monomorphisms -/

section TrivialFibrationRealignment

/-- For a monomorphism `i : A ⟶ B`, a map `q : F ⟶ B`, and a simplex `σ : F.obj U`,
the subcomplex of `Δ[U.unop]` consisting of simplices `x : Δ[U.unop].obj V` whose image under
`σ ≫ q` factors through `i : A ⟶ B`. -/
def realignSubcomplex {A B F : SSet.{u}} (i : A ⟶ B) (q : F ⟶ B)
    {U : SimplexCategoryᵒᵖ} (σ : F.obj U) :
    (SSet.stdSimplex.{u}.obj U.unop).Subcomplex where
  obj V := { x | ∃ a : A.obj V, i.app V a = q.app V (F.map (SSet.stdSimplex.objEquiv x).op σ) }
  map {V W} α x hx := by
    rcases hx with ⟨a, ha⟩
    refine ⟨A.map α a, ?_⟩
    have hi := NatTrans.naturality_apply i α a
    have hq := NatTrans.naturality_apply q α (F.map (SSet.stdSimplex.objEquiv x).op σ)
    have hF : F.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj U.unop).map α x)).op σ =
        F.map α (F.map (SSet.stdSimplex.objEquiv x).op σ) := by
      change F.map (α.unop ≫ SSet.stdSimplex.objEquiv x).op σ = _
      rw [op_comp, Functor.map_comp]
      rfl
    rw [hF, hi, hq, ha]

/-- When `[Mono i]`, the unique lift `realignSubcomplex i q σ ⟶ A`. -/
def realignSubcomplexToA {A B F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    {U : SimplexCategoryᵒᵖ} (σ : F.obj U) :
    (realignSubcomplex i q σ).toSSet ⟶ A where
  app V := TypeCat.ofHom fun ⟨_, hx⟩ ↦ hx.choose
  naturality {V W} α := by
    ext ⟨x, hx⟩
    have hMono : Function.Injective (i.app W) :=
      (CategoryTheory.mono_iff_injective (i.app W)).1 inferInstance
    apply hMono
    have h1 := ((realignSubcomplex i q σ).map α hx).choose_spec
    have h2 : i.app W (A.map α hx.choose) =
        q.app W (F.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj U.unop).map α x)).op σ) := by
      have hi := NatTrans.naturality_apply i α hx.choose
      have hq := NatTrans.naturality_apply q α (F.map (SSet.stdSimplex.objEquiv x).op σ)
      have hF : F.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj U.unop).map α x)).op σ =
          F.map α (F.map (SSet.stdSimplex.objEquiv x).op σ) := by
        change F.map (α.unop ≫ SSet.stdSimplex.objEquiv x).op σ = _
        rw [op_comp, Functor.map_comp]; rfl
      rw [hF, hi, hq, hx.choose_spec]
    exact h1.trans h2.symm

/-- When `[Mono i]`, `realignSubcomplex i q σ` maps canonically into `pullback i q`. -/
def realignSubcomplexToPullback {A B F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    {U : SimplexCategoryᵒᵖ} (σ : F.obj U) :
    (realignSubcomplex i q σ).toSSet ⟶ pullback i q :=
  pullback.lift
    (realignSubcomplexToA i q σ)
    ((realignSubcomplex i q σ).ι ≫ SSet.yonedaEquiv.symm σ)
    (by
      ext V ⟨x, hx⟩
      change i.app V hx.choose =
        q.app V ((SSet.yonedaEquiv.symm σ).app V x)
      rw [hx.choose_spec]
      have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
        (Equiv.symm_apply_apply _ _).symm
      conv_rhs => rw [hx']
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm])

/-- Functoriality map `realignSubcomplex i q (F.map α σ) ⟶ realignSubcomplex i q σ` induced by
`α : U ⟶ V`. -/
def realignSubcomplexMap {A B F : SSet.{u}} (i : A ⟶ B) (q : F ⟶ B)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) (σ : F.obj U) :
    (realignSubcomplex i q (F.map α σ)).toSSet ⟶ (realignSubcomplex i q σ).toSSet where
  app W := TypeCat.ofHom fun ⟨x, hx⟩ ↦
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x ≫ α.unop), by
      rcases hx with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [ha]
      congr 1
      rw [Equiv.apply_symm_apply, op_comp, Functor.map_comp]
      rfl⟩
  naturality {W₁ W₂} β := by
    ext ⟨x, hx⟩
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    change (β.unop ≫ SSet.stdSimplex.objEquiv x) ≫ α.unop =
      β.unop ≫ (SSet.stdSimplex.objEquiv x ≫ α.unop)
    exact Category.assoc _ _ _

lemma realignSubcomplexMap_comp_toPullback {A B F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) (σ : F.obj U) :
    realignSubcomplexMap i q α σ ≫ realignSubcomplexToPullback i q σ =
      realignSubcomplexToPullback i q (F.map α σ) := by
  apply pullback.hom_ext
  · dsimp only [realignSubcomplexToPullback]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    ext W ⟨x, hx⟩
    have hMono : Function.Injective (i.app W) :=
      (CategoryTheory.mono_iff_injective (i.app W)).1 inferInstance
    apply hMono
    change i.app W ((realignSubcomplexMap i q α σ).app W ⟨x, hx⟩).2.choose = i.app W hx.choose
    rw [((realignSubcomplexMap i q α σ).app W ⟨x, hx⟩).2.choose_spec, hx.choose_spec]
    congr 1
    change F.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv x ≫ α.unop))).op σ = _
    rw [Equiv.apply_symm_apply, op_comp, Functor.map_comp]
    rfl
  · dsimp only [realignSubcomplexToPullback]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    ext W ⟨x, hx⟩
    change (SSet.yonedaEquiv.symm σ).app W
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x ≫ α.unop)) =
      (SSet.yonedaEquiv.symm (F.map α σ)).app W x
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_rhs => rw [hx']
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_comp, Functor.map_comp]
    rfl

/-- A `U`-simplex of the dependent-product realigned simplicial set `realignObj i q v`. -/
structure RealignSimplex {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    (v : E ⟶ pullback i q) (U : SimplexCategoryᵒᵖ) where
  σ : F.obj U
  s : (realignSubcomplex i q σ).toSSet ⟶ E
  hs : s ≫ v = realignSubcomplexToPullback i q σ

lemma RealignSimplex.ext {A B E F : SSet.{u}} {i : A ⟶ B} [Mono i] {q : F ⟶ B}
    {v : E ⟶ pullback i q} {U : SimplexCategoryᵒᵖ}
    {x y : RealignSimplex i q v U}
    (hσ : x.σ = y.σ)
    (hs : ∀ (V : SimplexCategoryᵒᵖ) (t : (SSet.stdSimplex.obj U.unop).obj V)
      (hx : t ∈ (realignSubcomplex i q x.σ).obj V)
      (hy : t ∈ (realignSubcomplex i q y.σ).obj V),
      x.s.app V ⟨t, hx⟩ = y.s.app V ⟨t, hy⟩) : x = y := by
  cases x with | mk σ₁ s₁ hs₁ =>
  cases y with | mk σ₂ s₂ hs₂ =>
  dsimp only at hσ hs
  subst hσ
  congr 1
  ext V ⟨t, ht⟩
  exact hs V t ht ht

lemma RealignSimplex.eval_congr {A B E F : SSet.{u}} {i : A ⟶ B} [Mono i] {q : F ⟶ B}
    {v : E ⟶ pullback i q} {U V : SimplexCategoryᵒᵖ}
    {x y : RealignSimplex i q v U} (h : x = y)
    (t : (SSet.stdSimplex.obj U.unop).obj V)
    (hx : t ∈ (realignSubcomplex i q x.σ).obj V)
    (hy : t ∈ (realignSubcomplex i q y.σ).obj V) :
    x.s.app V ⟨t, hx⟩ = y.s.app V ⟨t, hy⟩ := by
  subst h; rfl

/-- The dependent-product realigned simplicial set `F'` over `F`, whose `U`-simplices are pairs
`(σ : F.obj U, s : realignSubcomplex i q σ ⟶ E)` lifting `realignSubcomplexToPullback i q σ`
along `v : E ⟶ pullback i q`. -/
def realignObj {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    (v : E ⟶ pullback i q) : SSet.{u} where
  obj U := RealignSimplex i q v U
  map {U V} α := TypeCat.ofHom fun x ↦
    { σ := F.map α x.σ
      s := realignSubcomplexMap i q α x.σ ≫ x.s
      hs := by rw [Category.assoc, x.hs, realignSubcomplexMap_comp_toPullback] }
  map_id U := by
    ext x
    apply RealignSimplex.ext (by change F.map (𝟙 U) x.σ = x.σ; simp)
    intro V t hx hy
    change x.s.app V ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t ≫ 𝟙 U.unop), _⟩ =
      x.s.app V ⟨t, hy⟩
    congr 1
    apply Subtype.ext
    simp
  map_comp {U V W} α β := by
    ext x
    apply RealignSimplex.ext (by change F.map (α ≫ β) x.σ = F.map β (F.map α x.σ); simp)
    intro Z t hx hy
    change x.s.app Z ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t ≫ (α ≫ β).unop), _⟩ =
      x.s.app Z ⟨SSet.stdSimplex.objEquiv.symm
        (SSet.stdSimplex.objEquiv
          (SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv t ≫ β.unop)) ≫ α.unop), _⟩
    simp [Category.assoc]

/-- The forgetful projection `realignProj : realignObj i q v ⟶ F`. -/
def realignProj {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i] (q : F ⟶ B)
    (v : E ⟶ pullback i q) : realignObj i q v ⟶ F where
  app _ := TypeCat.ofHom fun x ↦ x.σ
  naturality _ _ _ := by ext x; rfl

/-- If `v : E ⟶ pullback i q` is a trivial Kan fibration (`monomorphisms.rlp v`), then the
realignment projection `realignProj i q v : realignObj i q v ⟶ F` is also a trivial Kan fibration
(`monomorphisms.rlp`). -/
theorem realignProj_mem_monomorphisms_rlp {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) (v : E ⟶ pullback i q) (hv : (monomorphisms SSet.{u}).rlp v) :
    (monomorphisms SSet.{u}).rlp (realignProj i q v) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro α β sq
  let PK := pullback ((j ≫ β) ≫ q) i
  let PL := pullback (β ≫ q) i
  let jP : PK ⟶ PL :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hjP_mono : Mono jP := by
    refine ⟨fun {Z} f₁ f₂ h ↦ ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono j).1
      simpa [jP] using congrArg (· ≫ pullback.fst (β ≫ q) i) h
    · simpa [jP] using congrArg (· ≫ pullback.snd (β ≫ q) i) h
  have hMemPK : ∀ (V : SimplexCategoryᵒᵖ) (p : PK.obj V),
      SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop) ∈
        (realignSubcomplex i q (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ).obj V := by
    intro V p
    refine ⟨(pullback.snd ((j ≫ β) ≫ q) i).app V p, ?_⟩
    have hcond := congrFun (congrArg (fun t ↦ t.app V)
      (pullback.condition (f := (j ≫ β) ≫ q) (g := i))) p
    have hαw := congrFun (congrArg (fun t ↦ t.app V) sq.w)
      ((pullback.fst ((j ≫ β) ≫ q) i).app V p)
    change i.app V ((pullback.snd ((j ≫ β) ≫ q) i).app V p) =
      q.app V (F.map (SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop))).op
          (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ)
    rw [Equiv.apply_symm_apply, op_id]
    simp only [CategoryTheory.Functor.map_id]
    exact hcond.symm.trans (congrArg (q.app V) hαw.symm)
  let sK : PK ⟶ E :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦
        (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).s.app V
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
      naturality := fun {V W} γ ↦ by
        ext p
        let k : K.obj V := (pullback.fst ((j ≫ β) ≫ q) i).app V p
        have hnatK := NatTrans.naturality_apply (pullback.fst ((j ≫ β) ≫ q) i) γ p
        have hnatα := NatTrans.naturality_apply α γ k
        have hEQ : (α.app W ((pullback.fst ((j ≫ β) ≫ q) i).app W (PK.map γ p))) =
            (realignObj i q v).map γ (α.app V k) := by
          dsimp only [PK, k] at hnatK ⊢
          rw [hnatK]; exact hnatα
        have hnatS := NatTrans.naturality_apply (α.app V k).s γ
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
        change (α.app W ((pullback.fst ((j ≫ β) ≫ q) i).app W (PK.map γ p))).s.app W
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 W.unop), hMemPK W (PK.map γ p)⟩ =
          E.map γ ((α.app V k).s.app V ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩)
        rw [← hnatS]
        refine (RealignSimplex.eval_congr hEQ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 W.unop))
          (hMemPK W (PK.map γ p)) (by rw [← hEQ]; exact hMemPK W (PK.map γ p))).trans ?_
        change (α.app V k).s.app W
            ⟨SSet.stdSimplex.objEquiv.symm
              (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 W.unop)) ≫ γ.unop), _⟩ =
          (α.app V k).s.app W
            ⟨(SSet.stdSimplex.obj V.unop).map γ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop)), _⟩
        congr 1 }
  let target : PL ⟶ pullback i q :=
    pullback.lift (pullback.snd (β ≫ q) i) (pullback.fst (β ≫ q) i ≫ β)
      (by rw [Category.assoc]; exact (pullback.condition (f := β ≫ q) (g := i)).symm)
  have hsqP : CommSq sK jP v target := by
    refine ⟨?_⟩
    apply pullback.hom_ext
    · ext V p
      have hMono : Function.Injective (i.app V) :=
        (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
      apply hMono
      have h1 := congrFun (congrArg (fun t ↦ t.app V)
        ((α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).hs))
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
      have h2 := congrArg (fun t ↦ (i.app V ((pullback.fst i q).app V t))) h1
      change i.app V ((pullback.fst i q).app V
          (((α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).s ≫ v).app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩)) =
        i.app V ((pullback.fst i q).app V (target.app V (jP.app V p)))
      rw [h2]
      have h3 : (pullback.fst i q).app V (target.app V (jP.app V p)) =
          (pullback.snd ((j ≫ β) ≫ q) i).app V p := by
        have := congrFun (congrArg (fun t ↦ t.app V)
          (by simp [target, jP] : jP ≫ target ≫ pullback.fst i q = pullback.snd ((j ≫ β) ≫ q) i)) p
        exact this
      rw [h3]
      have hcond := congrFun (congrArg (fun t ↦ t.app V)
        (pullback.condition (f := (j ≫ β) ≫ q) (g := i))) p
      have hαw := congrFun (congrArg (fun t ↦ t.app V) sq.w)
        ((pullback.fst ((j ≫ β) ≫ q) i).app V p)
      have hfst : (pullback.fst i q).app V
          ((realignSubcomplexToPullback i q
            (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ).app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩) =
          (hMemPK V p).choose := by
        have := congrFun (congrArg (fun t ↦ t.app V)
          (by simp [realignSubcomplexToPullback] :
            realignSubcomplexToPullback i q
              (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ ≫ pullback.fst i q =
            realignSubcomplexToA i q
              (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ))
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
        exact this
      rw [hfst, (hMemPK V p).choose_spec, Equiv.apply_symm_apply, op_id]
      simp only [CategoryTheory.Functor.map_id]
      exact (congrArg (q.app V) hαw).trans hcond
    · ext V p
      have h1 := congrFun (congrArg (fun t ↦ t.app V)
        ((α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).hs))
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
      have h2 := congrArg ((pullback.snd i q).app V) h1
      change (pullback.snd i q).app V
          (((α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).s ≫ v).app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩) =
        (pullback.snd i q).app V (target.app V (jP.app V p))
      rw [h2]
      have h3 : (pullback.snd i q).app V (target.app V (jP.app V p)) =
          (j ≫ β).app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p) := by
        have := congrFun (congrArg (fun t ↦ t.app V)
          (by simp [target, jP] : jP ≫ target ≫ pullback.snd i q =
            pullback.fst ((j ≫ β) ≫ q) i ≫ j ≫ β)) p
        exact this
      rw [h3]
      have hαw := congrFun (congrArg (fun t ↦ t.app V) sq.w)
        ((pullback.fst ((j ≫ β) ≫ q) i).app V p)
      have hsnd : (pullback.snd i q).app V
          ((realignSubcomplexToPullback i q
            (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ).app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩) =
          (SSet.yonedaEquiv.symm
            (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ).app V
            (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop)) := by
        have := congrFun (congrArg (fun t ↦ t.app V)
          (by simp [realignSubcomplexToPullback] :
            realignSubcomplexToPullback i q
              (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ ≫ pullback.snd i q =
            (realignSubcomplex i q
              (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ).ι ≫
              SSet.yonedaEquiv.symm
                (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V p)).σ))
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V p⟩
        exact this
      rw [hsnd]
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id]
      simp only [CategoryTheory.Functor.map_id]
      exact hαw
  have : HasLiftingProperty jP v := hv jP hjP_mono
  let sL : PL ⟶ E := hsqP.lift
  let toPL : ∀ {U : SimplexCategoryᵒᵖ} (x : L.obj U),
      (realignSubcomplex i q (β.app U x)).toSSet ⟶ PL := fun {U} x ↦
    pullback.lift
      ((realignSubcomplex i q (β.app U x)).ι ≫ SSet.yonedaEquiv.symm x)
      (realignSubcomplexToA i q (β.app U x))
      (by
        ext V ⟨y, hy⟩
        change q.app V (β.app V ((SSet.yonedaEquiv.symm x).app V y)) = i.app V hy.choose
        rw [hy.choose_spec]
        congr 1
        have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_lhs => rw [hy']
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
        exact NatTrans.naturality_apply β (SSet.stdSimplex.objEquiv y).op x)
  have htoPL_target : ∀ {U : SimplexCategoryᵒᵖ} (x : L.obj U),
      toPL x ≫ target = realignSubcomplexToPullback i q (β.app U x) := by
    intro U x
    apply pullback.hom_ext
    · simp [toPL, target, realignSubcomplexToPullback]
    · simp only [toPL, target, realignSubcomplexToPullback, Category.assoc,
        pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      ext V ⟨y, hy⟩
      change β.app V ((SSet.yonedaEquiv.symm x).app V y) =
        (SSet.yonedaEquiv.symm (β.app U x)).app V y
      have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
        (Equiv.symm_apply_apply _ _).symm
      rw [hy', SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm]
      exact NatTrans.naturality_apply β (SSet.stdSimplex.objEquiv y).op x
  let l : L ⟶ realignObj i q v :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        { σ := β.app U x
          s := toPL x ≫ sL
          hs := by rw [Category.assoc, hsqP.fac_right, htoPL_target] }
      naturality := fun {U V} γ ↦ by
        ext x
        apply RealignSimplex.ext (NatTrans.naturality_apply β γ x)
        intro W y hy1 hy2
        change sL.app W ((toPL (L.map γ x)).app W ⟨y, hy1⟩) =
          sL.app W ((toPL x).app W ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩))
        congr 1
        have h1 : (pullback.fst (β ≫ q) i).app W ((toPL (L.map γ x)).app W ⟨y, hy1⟩) =
            (pullback.fst (β ≫ q) i).app W
              ((toPL x).app W ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)) := by
          have hf1 := congrFun (congrArg (fun t ↦ t.app W)
            (by simp [toPL] : toPL (L.map γ x) ≫ pullback.fst (β ≫ q) i =
              (realignSubcomplex i q (β.app V (L.map γ x))).ι ≫ SSet.yonedaEquiv.symm (L.map γ x)))
            ⟨y, hy1⟩
          have hf2 := congrFun (congrArg (fun t ↦ t.app W)
            (by simp [toPL] : toPL x ≫ pullback.fst (β ≫ q) i =
              (realignSubcomplex i q (β.app U x)).ι ≫ SSet.yonedaEquiv.symm x))
            ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)
          change (toPL (L.map γ x) ≫ pullback.fst (β ≫ q) i).app W ⟨y, hy1⟩ =
            (toPL x ≫ pullback.fst (β ≫ q) i).app W
              ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)
          rw [hf1, hf2]
          change (SSet.yonedaEquiv.symm (L.map γ x)).app W y =
            (SSet.yonedaEquiv.symm x).app W
              (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y ≫ γ.unop))
          rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
          have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
            (Equiv.symm_apply_apply _ _).symm
          conv_lhs => rw [hy']
          rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_comp, Functor.map_comp]
          rfl
        have h2 : (pullback.snd (β ≫ q) i).app W ((toPL (L.map γ x)).app W ⟨y, hy1⟩) =
            (pullback.snd (β ≫ q) i).app W
              ((toPL x).app W ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)) := by
          have hs1 := congrFun (congrArg (fun t ↦ t.app W)
            (by simp [toPL] : toPL (L.map γ x) ≫ pullback.snd (β ≫ q) i =
              realignSubcomplexToA i q (β.app V (L.map γ x))))
            ⟨y, hy1⟩
          have hs2 := congrFun (congrArg (fun t ↦ t.app W)
            (by simp [toPL] : toPL x ≫ pullback.snd (β ≫ q) i =
              realignSubcomplexToA i q (β.app U x)))
            ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)
          change (toPL (L.map γ x) ≫ pullback.snd (β ≫ q) i).app W ⟨y, hy1⟩ =
            (toPL x ≫ pullback.snd (β ≫ q) i).app W
              ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)
          rw [hs1, hs2]
          have hMono : Function.Injective (i.app W) :=
            (CategoryTheory.mono_iff_injective (i.app W)).1 inferInstance
          apply hMono
          change i.app W hy1.choose =
            i.app W ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩).2.choose
          rw [hy1.choose_spec, ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩).2.choose_spec]
          congr 1
          change F.map (SSet.stdSimplex.objEquiv y).op (β.app V (L.map γ x)) =
            F.map (SSet.stdSimplex.objEquiv.{u}
              (SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv y ≫ γ.unop))).op (β.app U x)
          rw [Equiv.apply_symm_apply, op_comp, Functor.map_comp]
          exact congrArg (F.map (SSet.stdSimplex.objEquiv y).op) (NatTrans.naturality_apply β γ x)
        have hEQ : SSet.yonedaEquiv.symm ((toPL (L.map γ x)).app W ⟨y, hy1⟩) =
            SSet.yonedaEquiv.symm ((toPL x).app W
              ((realignSubcomplexMap i q γ (β.app U x)).app W ⟨y, hy2⟩)) := by
          apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact h1
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact h2
        exact SSet.yonedaEquiv.symm.injective hEQ }
  refine ⟨⟨{
    l := l
    fac_left := by
      ext U k
      have hαw := congrFun (congrArg (fun t ↦ t.app U) sq.w) k
      apply RealignSimplex.ext hαw.symm
      intro V y hy1 hy2
      let pK_map : (SSet.stdSimplex.obj V.unop) ⟶ PK :=
        pullback.lift (SSet.yonedaEquiv.symm (K.map (SSet.stdSimplex.objEquiv y).op k))
          (SSet.yonedaEquiv.symm hy1.choose)
          (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            change q.app V (β.app V (j.app V (K.map (SSet.stdSimplex.objEquiv y).op k))) =
              i.app V hy1.choose
            rw [hy1.choose_spec]
            congr 1
            rw [NatTrans.naturality_apply j (SSet.stdSimplex.objEquiv y).op k,
              NatTrans.naturality_apply β (SSet.stdSimplex.objEquiv y).op (j.app U k)]
            rfl)
      let pK : PK.obj V := SSet.yonedaEquiv pK_map
      have hjP_eq : jP.app V pK = (toPL (j.app U k)).app V ⟨y, hy1⟩ := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have h1 := congrFun (congrArg (fun t ↦ t.app V)
            (by simp [jP] : jP ≫ pullback.fst (β ≫ q) i = pullback.fst ((j ≫ β) ≫ q) i ≫ j)) pK
          have h2 := congrFun (congrArg (fun t ↦ t.app V)
            (by simp [toPL] : toPL (j.app U k) ≫ pullback.fst (β ≫ q) i =
              (realignSubcomplex i q (β.app U (j.app U k))).ι ≫
                SSet.yonedaEquiv.symm (j.app U k))) ⟨y, hy1⟩
          change (jP ≫ pullback.fst (β ≫ q) i).app V pK =
            (toPL (j.app U k) ≫ pullback.fst (β ≫ q) i).app V ⟨y, hy1⟩
          rw [h1, h2]
          have hpK1 : (pullback.fst ((j ≫ β) ≫ q) i).app V pK =
              K.map (SSet.stdSimplex.objEquiv y).op k := by
            dsimp only [pK]
            rw [← SSet.yonedaEquiv_comp]
            dsimp only [pK_map]
            rw [pullback.lift_fst, Equiv.apply_symm_apply]
          change j.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V pK) = _
          rw [hpK1, NatTrans.naturality_apply j (SSet.stdSimplex.objEquiv y).op k]
          change _ = (SSet.yonedaEquiv.symm (j.app U k)).app V y
          have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
            (Equiv.symm_apply_apply _ _).symm
          conv_rhs => rw [hy']
          rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have h1 := congrFun (congrArg (fun t ↦ t.app V)
            (by simp [jP] : jP ≫ pullback.snd (β ≫ q) i = pullback.snd ((j ≫ β) ≫ q) i)) pK
          have h2 := congrFun (congrArg (fun t ↦ t.app V)
            (by simp [toPL] : toPL (j.app U k) ≫ pullback.snd (β ≫ q) i =
              realignSubcomplexToA i q (β.app U (j.app U k)))) ⟨y, hy1⟩
          change (jP ≫ pullback.snd (β ≫ q) i).app V pK =
            (toPL (j.app U k) ≫ pullback.snd (β ≫ q) i).app V ⟨y, hy1⟩
          rw [h1, h2]
          dsimp only [pK]
          rw [← SSet.yonedaEquiv_comp]
          dsimp only [pK_map]
          rw [pullback.lift_snd, Equiv.apply_symm_apply]
          rfl
      change sL.app V ((toPL (j.app U k)).app V ⟨y, hy1⟩) = (α.app U k).s.app V ⟨y, hy2⟩
      rw [← hjP_eq]
      have hfac := congrFun (congrArg (fun t ↦ t.app V) hsqP.fac_left) pK
      change (jP ≫ sL).app V pK = _
      rw [hfac]
      have hpK1 : (pullback.fst ((j ≫ β) ≫ q) i).app V pK =
          K.map (SSet.stdSimplex.objEquiv y).op k := by
        dsimp only [pK]
        rw [← SSet.yonedaEquiv_comp]
        dsimp only [pK_map]
        rw [pullback.lift_fst, Equiv.apply_symm_apply]
      have hnatα := NatTrans.naturality_apply α (SSet.stdSimplex.objEquiv y).op k
      have hEQ : α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V pK) =
          (realignObj i q v).map (SSet.stdSimplex.objEquiv y).op (α.app U k) := by
        rw [hpK1]; exact hnatα
      change (α.app V ((pullback.fst ((j ≫ β) ≫ q) i).app V pK)).s.app V
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMemPK V pK⟩ = _
      refine (RealignSimplex.eval_congr hEQ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop))
        (hMemPK V pK) (by rw [← hEQ]; exact hMemPK V pK)).trans ?_
      change (α.app U k).s.app V
          ⟨SSet.stdSimplex.objEquiv.symm
            (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop)) ≫
              SSet.stdSimplex.objEquiv y), _⟩ =
        (α.app U k).s.app V ⟨y, hy2⟩
      congr 1
      apply Subtype.ext
      simp
    fac_right := by
      ext U x; rfl }⟩⟩

/-- **Strict pullback identification for trivial-fibration realignment**:
when `[Mono i]`, pulling back `realignProj i q v ≫ q : realignObj i q v ⟶ B` along `i : A ⟶ B`
recovers `E` up to strict isomorphism in `SSet`, compatible with `v : E ⟶ pullback i q`. -/
def realignPullbackIso {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) (v : E ⟶ pullback i q) :
    pullback i (realignProj i q v ≫ q) ≅ E := by
  have hMem : ∀ (U : SimplexCategoryᵒᵖ) (p : (pullback i (realignProj i q v ≫ q)).obj U),
      SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop) ∈
        (realignSubcomplex i q ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ).obj U := by
    intro U p
    refine ⟨(pullback.fst i (realignProj i q v ≫ q)).app U p, ?_⟩
    have hcond := congrFun (congrArg (fun t ↦ t.app U)
      (pullback.condition (f := i) (g := realignProj i q v ≫ q))) p
    change i.app U ((pullback.fst i (realignProj i q v ≫ q)).app U p) =
      q.app U (F.map (SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop))).op
          ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ)
    rw [Equiv.apply_symm_apply, op_id]
    simp only [CategoryTheory.Functor.map_id]
    exact hcond
  let hom : pullback i (realignProj i q v ≫ q) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ((pullback.snd i (realignProj i q v ≫ q)).app U p).s.app U
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
      naturality := fun {U V} γ ↦ by
        ext p
        let r := (pullback.snd i (realignProj i q v ≫ q)).app U p
        have hnat := NatTrans.naturality_apply (pullback.snd i (realignProj i q v ≫ q)) γ p
        have hnatS := NatTrans.naturality_apply r.s γ
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
        change ((pullback.snd i (realignProj i q v ≫ q)).app V
            ((pullback i (realignProj i q v ≫ q)).map γ p)).s.app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMem V _⟩ =
          E.map γ (r.s.app U ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩)
        rw [← hnatS]
        refine (RealignSimplex.eval_congr hnat (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop))
          (hMem V ((pullback i (realignProj i q v ≫ q)).map γ p))
          (by rw [← hnat]; exact hMem V ((pullback i (realignProj i q v ≫ q)).map γ p))).trans ?_
        change r.s.app V
            ⟨SSet.stdSimplex.objEquiv.symm
              (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop)) ≫ γ.unop), _⟩ =
          r.s.app V ⟨(SSet.stdSimplex.obj U.unop).map γ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop)), _⟩
        congr 1 }
  let toF' : E ⟶ realignObj i q v :=
    { app := fun U ↦ TypeCat.ofHom fun e ↦
        { σ := (v ≫ pullback.snd i q).app U e
          s := (realignSubcomplex i q ((v ≫ pullback.snd i q).app U e)).ι ≫ SSet.yonedaEquiv.symm e
          hs := by
            apply pullback.hom_ext
            · dsimp only [realignSubcomplexToPullback]
              rw [Category.assoc, Category.assoc, pullback.lift_fst]
              ext V ⟨y, hy⟩
              have hMono : Function.Injective (i.app V) :=
                (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
              apply hMono
              change i.app V ((v ≫ pullback.fst i q).app V ((SSet.yonedaEquiv.symm e).app V y)) =
                i.app V hy.choose
              rw [hy.choose_spec]
              have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
                (Equiv.symm_apply_apply _ _).symm
              conv_lhs => rw [hy']
              rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
              have hcond := congrFun (congrArg (fun t ↦ t.app V)
                (by rw [Category.assoc, pullback.condition, ← Category.assoc] :
                  (v ≫ pullback.fst i q) ≫ i = (v ≫ pullback.snd i q) ≫ q))
                (E.map (SSet.stdSimplex.objEquiv y).op e)
              change ((v ≫ pullback.fst i q) ≫ i).app V (E.map (SSet.stdSimplex.objEquiv y).op e) = _
              rw [hcond]
              exact congrArg (q.app V)
                (NatTrans.naturality_apply (v ≫ pullback.snd i q) (SSet.stdSimplex.objEquiv y).op e)
            · dsimp only [realignSubcomplexToPullback]
              rw [Category.assoc, Category.assoc, pullback.lift_snd]
              ext V ⟨y, hy⟩
              change (v ≫ pullback.snd i q).app V ((SSet.yonedaEquiv.symm e).app V y) =
                (SSet.yonedaEquiv.symm ((v ≫ pullback.snd i q).app U e)).app V y
              have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
                (Equiv.symm_apply_apply _ _).symm
              rw [hy', SSet.yonedaEquiv_symm_app_objEquiv_symm,
                SSet.yonedaEquiv_symm_app_objEquiv_symm]
              exact NatTrans.naturality_apply (v ≫ pullback.snd i q)
                (SSet.stdSimplex.objEquiv y).op e }
      naturality := fun {U V} γ ↦ by
        ext e
        apply RealignSimplex.ext (NatTrans.naturality_apply (v ≫ pullback.snd i q) γ e)
        intro W y hy1 hy2
        change (SSet.yonedaEquiv.symm (E.map γ e)).app W y =
          (SSet.yonedaEquiv.symm e).app W
            (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y ≫ γ.unop))
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
        have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_lhs => rw [hy']
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_comp, Functor.map_comp]
        rfl }
  let inv : E ⟶ pullback i (realignProj i q v ≫ q) :=
    pullback.lift (v ≫ pullback.fst i q) toF' (by
      rw [Category.assoc, pullback.condition]
      rfl)
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext U p
      have hMono : Function.Injective (i.app U) :=
        (CategoryTheory.mono_iff_injective (i.app U)).1 inferInstance
      apply hMono
      have h1 := congrFun (congrArg (fun t ↦ t.app U)
        ((pullback.snd i (realignProj i q v ≫ q)).app U p).hs)
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
      have h2 := congrArg (fun t ↦ i.app U ((pullback.fst i q).app U t)) h1
      change i.app U ((pullback.fst i q).app U
        ((((pullback.snd i (realignProj i q v ≫ q)).app U p).s ≫ v).app U
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩)) = _
      rw [h2]
      have hfst := congrFun (congrArg (fun t ↦ t.app U)
        (by simp [realignSubcomplexToPullback] :
          realignSubcomplexToPullback i q
            ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ ≫ pullback.fst i q =
          realignSubcomplexToA i q
            ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ))
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
      change i.app U ((realignSubcomplexToPullback i q _ ≫ pullback.fst i q).app U _) = _
      rw [hfst]
      change i.app U (hMem U p).choose = _
      rw [(hMem U p).choose_spec, Equiv.apply_symm_apply, op_id]
      simp only [CategoryTheory.Functor.map_id]
      exact (congrFun (congrArg (fun t ↦ t.app U)
        (pullback.condition (f := i) (g := realignProj i q v ≫ q))) p).symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      ext U p
      have h1 := congrFun (congrArg (fun t ↦ t.app U)
        ((pullback.snd i (realignProj i q v ≫ q)).app U p).hs)
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
      have hsnd_eq : (v ≫ pullback.snd i q).app U (hom.app U p) =
          ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ := by
        have h2 := congrArg ((pullback.snd i q).app U) h1
        change (pullback.snd i q).app U
          ((((pullback.snd i (realignProj i q v ≫ q)).app U p).s ≫ v).app U
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩) = _
        rw [h2]
        have hsnd := congrFun (congrArg (fun t ↦ t.app U)
          (by simp [realignSubcomplexToPullback] :
            realignSubcomplexToPullback i q
              ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ ≫ pullback.snd i q =
            (realignSubcomplex i q
              ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ).ι ≫
              SSet.yonedaEquiv.symm
                ((pullback.snd i (realignProj i q v ≫ q)).app U p).σ))
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
        change (realignSubcomplexToPullback i q _ ≫ pullback.snd i q).app U _ = _
        rw [hsnd]
        change (SSet.yonedaEquiv.symm _).app U (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop)) = _
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id]
        simp only [CategoryTheory.Functor.map_id]
        rfl
      apply RealignSimplex.ext hsnd_eq
      intro V y hy1 hy2
      change (SSet.yonedaEquiv.symm (hom.app U p)).app V y =
        ((pullback.snd i (realignProj i q v ≫ q)).app U p).s.app V ⟨y, hy2⟩
      have hy' : y = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y) :=
        (Equiv.symm_apply_apply _ _).symm
      conv_lhs => rw [hy']
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
      have hnatS := NatTrans.naturality_apply
        ((pullback.snd i (realignProj i q v ≫ q)).app U p).s
        (SSet.stdSimplex.objEquiv y).op
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩
      change E.map (SSet.stdSimplex.objEquiv y).op
        (((pullback.snd i (realignProj i q v ≫ q)).app U p).s.app U
          ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U p⟩) = _
      rw [← hnatS]
      congr 1
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      change SSet.stdSimplex.objEquiv y ≫ 𝟙 U.unop = SSet.stdSimplex.objEquiv y
      exact Category.comp_id _
  · ext U e
    have hinv_snd := congrFun (congrArg (fun t ↦ t.app U)
      ((by simp [inv] : inv ≫ pullback.snd i (realignProj i q v ≫ q) = toF'))) e
    change ((pullback.snd i (realignProj i q v ≫ q)).app U (inv.app U e)).s.app U
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop), hMem U (inv.app U e)⟩ = e
    refine (RealignSimplex.eval_congr hinv_snd (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop))
      (hMem U (inv.app U e)) (by rw [← hinv_snd]; exact hMem U (inv.app U e))).trans ?_
    change (SSet.yonedaEquiv.symm e).app U (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 U.unop)) = e
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id]
    simp only [CategoryTheory.Functor.map_id]
    rfl

/-- If `q : F ⟶ B` is a `LeftFibration` and `v : E ⟶ pullback i q` is in `monomorphisms.rlp`,
then the realigned map `realignProj i q v ≫ q : realignObj i q v ⟶ B` is also a `LeftFibration`. -/
theorem leftFibration_realignProj_comp {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) [LeftFibration q] (v : E ⟶ pullback i q) (hv : (monomorphisms SSet.{u}).rlp v) :
    LeftFibration (realignProj i q v ≫ q) := by
  have hrlp := realignProj_mem_monomorphisms_rlp i q v hv
  have hLeft : LeftFibration (realignProj i q v) :=
    ⟨fun K L j hj ↦ by rcases hj with @⟨n, k, hk⟩; exact hrlp _ inferInstance⟩
  exact leftFibration_comp (realignProj i q v) q

/-- Exact dual: if `q : F ⟶ B` is a `RightFibration` and `v : E ⟶ pullback i q` is in
`monomorphisms.rlp`, then `realignProj i q v ≫ q : realignObj i q v ⟶ B` is a `RightFibration`. -/
theorem rightFibration_realignProj_comp {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) [RightFibration q] (v : E ⟶ pullback i q) (hv : (monomorphisms SSet.{u}).rlp v) :
    RightFibration (realignProj i q v ≫ q) := by
  have hrlp := realignProj_mem_monomorphisms_rlp i q v hv
  have hRight : RightFibration (realignProj i q v) :=
    ⟨fun K L j hj ↦ by rcases hj with @⟨n, k, hk⟩; exact hrlp _ inferInstance⟩
  exact rightFibration_comp (realignProj i q v) q

end TrivialFibrationRealignment

/-! ## Section 4: Over-`L` Model Descent (`d_A`) -/

section OverLModelDescent

/-- The vertex in `(ihom X).obj Y` corresponding to a morphism `f : X ⟶ Y`. -/
private def ihomVertex {X Y : SSet.{u}} (f : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)

private lemma internalHomVertexMap_ihomVertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    internalHomVertexMap X Y (ihomVertex f) = f := by
  dsimp only [internalHomVertexMap, ihomVertex, MonoidalClosed.uncurry', MonoidalClosed.curry']
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

private lemma ihomVertex_comp_precomp {X Y Z : SSet.{u}} (g : X ⟶ Y) (f : Y ⟶ Z) :
    (internalHomPrecomp g Z).app (op ⦋0⦌) (ihomVertex f) = ihomVertex (g ≫ f) := by
  apply (SSet.unitHomEquiv _).symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 := internalHomVertexMap_precomp g (ihomVertex f)
  rw [internalHomVertexMap_ihomVertex] at h1
  dsimp only [internalHomVertexMap, MonoidalClosed.uncurry'] at h1
  have h2 := congrArg ((ρ_ X).hom ≫ ·) h1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
  rw [h2]
  dsimp only [ihomVertex, MonoidalClosed.curry']
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, Category.assoc]

private lemma ihomVertex_comp_postcomp {X Y Z : SSet.{u}} (f : X ⟶ Y) (r : Y ⟶ Z) :
    ((ihom X).map r).app (op ⦋0⦌) (ihomVertex f) = ihomVertex (f ≫ r) := by
  apply (SSet.unitHomEquiv _).symm.injective
  apply MonoidalClosed.uncurry_injective
  have hL : (SSet.unitHomEquiv _).symm (((ihom X).map r).app (op ⦋0⦌) (ihomVertex f)) =
      MonoidalClosed.curry' f ≫ (ihom X).map r := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change ((ihom X).map r).app (op ⦋0⦌) (SSet.unitHomEquiv _ (MonoidalClosed.curry' f)) = _
    simp [SSet.unitHomEquiv]
  rw [hL]
  have hR : (SSet.unitHomEquiv _).symm (ihomVertex (f ≫ r)) = MonoidalClosed.curry' (f ≫ r) :=
    Equiv.symm_apply_apply _ _
  rw [hR]
  dsimp only [MonoidalClosed.curry']
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry, Category.assoc]

private lemma uncurry_comp_internalHomPrecomp_local {A B X Q : SSet.{u}}
    (m : A ⟶ (ihom B).obj Q) (f : X ⟶ B) :
    MonoidalClosed.uncurry (m ≫ internalHomPrecomp f Q) =
      (f ▷ A) ≫ MonoidalClosed.uncurry m := by
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecomp, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq]

private lemma internalHomPrecomp_comp_ihomMap {X Y F L : SSet.{u}} (g : X ⟶ Y) (r : F ⟶ L) :
    internalHomPrecomp g F ≫ (ihom X).map r = (ihom Y).map r ≫ internalHomPrecomp g L := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, uncurry_comp_internalHomPrecomp_local,
    ← Category.id_comp (internalHomPrecomp g F), uncurry_comp_internalHomPrecomp_local,
    Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.id_comp]

/-- The simplicial mapping space `Map_L(X, F)` of morphisms `X ⟶ F` over `L` (for `pX : X ⟶ L`
and `r : F ⟶ L`), defined as the fiber of `(ihom X).map r` over `ihomVertex pX`. -/
abbrev overLMappingSpace {L X F : SSet.{u}} (pX : X ⟶ L) (r : F ⟶ L) : SSet.{u} :=
  pullback (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)

/-- Precomposition `Map_L(Y, F) ⟶ Map_L(X, F)` along `g : X ⟶ Y` over `L` (`g ≫ pY = pX`). -/
def overLMappingSpacePrecomp {L X Y F : SSet.{u}} {pX : X ⟶ L} {pY : Y ⟶ L}
    (g : X ⟶ Y) (hgp : g ≫ pY = pX) (r : F ⟶ L) :
    overLMappingSpace pY r ⟶ overLMappingSpace pX r :=
  pullback.lift
    (pullback.fst (endpointVertex ((ihom Y).obj L) (ihomVertex pY)) ((ihom Y).map r))
    (pullback.snd (endpointVertex ((ihom Y).obj L) (ihomVertex pY)) ((ihom Y).map r) ≫
      internalHomPrecomp g F)
    (by
      rw [Category.assoc]
      rw [internalHomPrecomp_comp_ihomMap, ← Category.assoc, ← pullback.condition, Category.assoc]
      congr 1
      ext U x
      change ((ihom X).obj L).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pX) =
        (internalHomPrecomp g L).app U
          (((ihom Y).obj L).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pY))
      rw [NatTrans.naturality_apply, ihomVertex_comp_precomp, hgp])

/-- Postcomposition `Map_L(X, F₁) ⟶ Map_L(X, F₂)` along `u : F₁ ⟶ F₂` over `L` (`u ≫ r₂ = r₁`). -/
def overLMappingSpacePostcomp {L X F₁ F₂ : SSet.{u}} (pX : X ⟶ L) {r₁ : F₁ ⟶ L} {r₂ : F₂ ⟶ L}
    (u : F₁ ⟶ F₂) (hu : u ≫ r₂ = r₁) :
    overLMappingSpace pX r₁ ⟶ overLMappingSpace pX r₂ :=
  pullback.lift
    (pullback.fst (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r₁))
    (pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r₁) ≫
      (ihom X).map u)
    (by
      rw [Category.assoc, ← Functor.map_comp, hu]
      exact pullback.condition)

/-- A morphism `f : X ⟶ F` over `L` (`f ≫ r = pX`) defines a `0`-simplex of `overLMappingSpace pX r`. -/
def overLMappingSpaceVertex {L X F : SSet.{u}} {pX : X ⟶ L} {r : F ⟶ L}
    (f : X ⟶ F) (hfr : f ≫ r = pX) : (overLMappingSpace pX r) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (𝟙 (Δ[0] : SSet.{u}))
      (endpointVertex ((ihom X).obj F) (ihomVertex f))
      (by
        rw [Category.id_comp]
        ext U x
        change ((ihom X).obj L).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pX) =
          ((ihom X).map r).app U
            (((ihom X).obj F).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex f))
        rw [NatTrans.naturality_apply, ihomVertex_comp_postcomp, hfr]))

private lemma overLMappingSpaceVertex_snd {L X F : SSet.{u}} {pX : X ⟶ L} {r : F ⟶ L}
    (f : X ⟶ F) (hfr : f ≫ r = pX) :
    (pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌)
      (overLMappingSpaceVertex f hfr) = ihomVertex f := by
  dsimp only [overLMappingSpaceVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  change ((ihom X).obj F).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (ihomVertex f) = ihomVertex f
  rw [SimplexCategory.const_eq_id, op_id]
  simp only [CategoryTheory.Functor.map_id]
  rfl

private lemma overLMappingSpacePrecomp_vertex {L X Y F : SSet.{u}} {pX : X ⟶ L} {pY : Y ⟶ L}
    {r : F ⟶ L} (g : X ⟶ Y) (hgp : g ≫ pY = pX) (f : Y ⟶ F) (hfr : f ≫ r = pY) :
    (overLMappingSpacePrecomp g hgp r).app (op ⦋0⦌) (overLMappingSpaceVertex f hfr) =
      overLMappingSpaceVertex (g ≫ f) (by rw [Category.assoc, hfr, hgp]) := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    exact Subsingleton.elim _ _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (by dsimp only [overLMappingSpacePrecomp]; exact pullback.lift_snd _ _ _ :
        overLMappingSpacePrecomp g hgp r ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ internalHomPrecomp g F)) (overLMappingSpaceVertex f hfr)
    change (overLMappingSpacePrecomp g hgp r ≫ pullback.snd _ _).app (op ⦋0⦌)
      (overLMappingSpaceVertex f hfr) = _
    rw [h1, overLMappingSpaceVertex_snd]
    change (internalHomPrecomp g F).app (op ⦋0⦌)
      ((pullback.snd (endpointVertex ((ihom Y).obj L) (ihomVertex pY)) ((ihom Y).map r)).app (op ⦋0⦌)
        (overLMappingSpaceVertex f hfr)) = _
    rw [overLMappingSpaceVertex_snd, ihomVertex_comp_precomp]

private lemma overLMappingSpacePostcomp_vertex {L X F₁ F₂ : SSet.{u}} {pX : X ⟶ L}
    {r₁ : F₁ ⟶ L} {r₂ : F₂ ⟶ L} (u : F₁ ⟶ F₂) (hu : u ≫ r₂ = r₁)
    (f : X ⟶ F₁) (hfr : f ≫ r₁ = pX) :
    (overLMappingSpacePostcomp pX u hu).app (op ⦋0⦌) (overLMappingSpaceVertex f hfr) =
      overLMappingSpaceVertex (f ≫ u) (by rw [Category.assoc, hu, hfr]) := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    exact Subsingleton.elim _ _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (by dsimp only [overLMappingSpacePostcomp]; exact pullback.lift_snd _ _ _ :
        overLMappingSpacePostcomp pX u hu ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ (ihom X).map u)) (overLMappingSpaceVertex f hfr)
    change (overLMappingSpacePostcomp pX u hu ≫ pullback.snd _ _).app (op ⦋0⦌)
      (overLMappingSpaceVertex f hfr) = _
    rw [h1, overLMappingSpaceVertex_snd]
    change ((ihom X).map u).app (op ⦋0⦌)
      ((pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r₁)).app (op ⦋0⦌)
        (overLMappingSpaceVertex f hfr)) = _
    rw [overLMappingSpaceVertex_snd, ihomVertex_comp_postcomp]

private lemma overLMappingSpace_vertex_eq {L X F : SSet.{u}} {pX : X ⟶ L} {r : F ⟶ L}
    (v : (overLMappingSpace pX r) _⦋0⦌) :
    let f := internalHomVertexMap X F
      ((pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v)
    have hfr : f ≫ r = pX := by
      have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
        (pullback.condition (f := endpointVertex ((ihom X).obj L) (ihomVertex pX))
          (g := (ihom X).map r))) v
      have hfst : (endpointVertex ((ihom X).obj L) (ihomVertex pX)).app (op ⦋0⦌)
          ((pullback.fst (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v) =
          ihomVertex pX := by
        have h0 : (pullback.fst (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v =
            SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1) := Subsingleton.elim _ _
        rw [h0]
        simp [endpointVertex]
      have hpost : ((ihom X).map r).app (op ⦋0⦌)
          ((pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v) =
          ihomVertex pX := hcond.symm.trans hfst
      have hfv : ihomVertex f =
    (pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v := by
        have h : MonoidalClosed.curry' f =
            (SSet.unitHomEquiv _).symm
              ((pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v) := by
          dsimp only [f, internalHomVertexMap, MonoidalClosed.uncurry', MonoidalClosed.curry']
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry]
        change SSet.unitHomEquiv _ (MonoidalClosed.curry' f) = _
        rw [h, Equiv.apply_symm_apply]
      rw [← hfv, ihomVertex_comp_postcomp] at hpost
      have hinv := congrArg (internalHomVertexMap X L) hpost
      rwa [internalHomVertexMap_ihomVertex, internalHomVertexMap_ihomVertex] at hinv
    overLMappingSpaceVertex f hfr = v := by
  intro f hfr
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    exact Subsingleton.elim _ _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, overLMappingSpaceVertex_snd]
    have h : MonoidalClosed.curry' f =
        (SSet.unitHomEquiv _).symm
          ((pullback.snd (endpointVertex ((ihom X).obj L) (ihomVertex pX)) ((ihom X).map r)).app (op ⦋0⦌) v) := by
      dsimp only [f, internalHomVertexMap, MonoidalClosed.uncurry', MonoidalClosed.curry']
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry]
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' f) = _
    rw [h, Equiv.apply_symm_apply]

private lemma hom_deltaZero_ext {Z : SSet.{u}} (f g : Z ⟶ (Δ[0] : SSet.{u})) : f = g := by
  apply SSet.hom_ext; intro U; ext x; exact Subsingleton.elim _ _

private lemma toDeltaZero_comp_endpointVertex_ihom {A X L : SSet.{u}} (pX : X ⟶ L) :
    toDeltaZero A ≫ endpointVertex ((ihom X).obj L) (ihomVertex pX) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst X A ≫ pX) := by
  have hconst : toDeltaZero A ≫ endpointVertex ((ihom X).obj L) (ihomVertex pX) =
      CartesianMonoidalCategory.toUnit A ≫ MonoidalClosed.curry' pX := by
    apply SSet.hom_ext; intro U; ext a
    have hnat := NatTrans.naturality_apply (MonoidalClosed.curry' pX)
      (SimplexCategory.const U.unop ⦋0⦌ 0).op PUnit.unit
    change ((ihom X).obj L).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pX) =
      (MonoidalClosed.curry' pX).app U PUnit.unit
    exact hnat.symm
  rw [hconst]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
  dsimp only [MonoidalClosed.curry']
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
  congr 1

/-- Pushout-product with `leftAnodyneExtensions` on the left and `Mono` on the right is
left-anodyne (symmetric to `leftAnodyneExtensions_pushoutObjObjι`). -/
private lemma leftAnodyneExtensions_pushoutObjObjι_left {X Y A B : SSet.{u}}
    {g : X ⟶ Y} {i : A ⟶ B} [Mono i] (hg : leftAnodyneExtensions g) :
    let P := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) g i
    leftAnodyneExtensions P.ι := by
  intro P
  let Q := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i g
  have hQ : leftAnodyneExtensions Q.ι := leftAnodyneExtensions_pushoutObjObjι Q hg
  let eTop : P.pt ≅ Q.pt :=
    { hom := P.isPushout.desc
        ((β_ Y A).hom ≫ Q.inr) ((β_ X B).hom ≫ Q.inl) (by
          change (g ▷ A) ≫ (β_ Y A).hom ≫ Q.inr = (X ◁ i) ≫ (β_ X B).hom ≫ Q.inl
          rw [← Category.assoc (g ▷ A), BraidedCategory.braiding_naturality_left, Category.assoc,
            ← Category.assoc (X ◁ i), BraidedCategory.braiding_naturality_right, Category.assoc]
          exact congrArg ((β_ X A).hom ≫ ·) Q.isPushout.w.symm)
      inv := Q.isPushout.desc
        ((β_ B X).hom ≫ P.inr) ((β_ A Y).hom ≫ P.inl) (by
          change (i ▷ X) ≫ (β_ B X).hom ≫ P.inr = (A ◁ g) ≫ (β_ A Y).hom ≫ P.inl
          rw [← Category.assoc (i ▷ X), BraidedCategory.braiding_naturality_left, Category.assoc,
            ← Category.assoc (A ◁ g), BraidedCategory.braiding_naturality_right, Category.assoc]
          exact congrArg ((β_ A X).hom ≫ ·) P.isPushout.w.symm)
      hom_inv_id := by
        apply P.isPushout.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc]
      inv_hom_id := by
        apply Q.isPushout.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc] }
  have hArr : Arrow.mk P.ι ≅ Arrow.mk Q.ι :=
    Arrow.isoMk eTop (β_ Y B) (by
      apply P.isPushout.hom_ext
      · change P.inl ≫ eTop.hom ≫ Q.ι = P.inl ≫ P.ι ≫ (β_ Y B).hom
        dsimp only [eTop]
        rw [P.isPushout.inl_desc_assoc, Category.assoc, Q.inr_ι, P.inl_ι_assoc]
        exact (BraidedCategory.braiding_naturality_right Y i).symm
      · change P.inr ≫ eTop.hom ≫ Q.ι = P.inr ≫ P.ι ≫ (β_ Y B).hom
        dsimp only [eTop]
        rw [P.isPushout.inr_desc_assoc, Category.assoc, Q.inl_ι, P.inr_ι_assoc]
        exact (BraidedCategory.braiding_naturality_left g B).symm)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hArr).2 hQ

/-- Precomposition along a left-anodyne map `g : X ⟶ Y` over `L` induces a trivial Kan fibration
on over-`L` mapping spaces `Map_L(Y, F) ⟶ Map_L(X, F)` for any `LeftFibration r : F ⟶ L`. -/
theorem overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne
    {L X Y F : SSet.{u}} {pX : X ⟶ L} {pY : Y ⟶ L}
    (g : X ⟶ Y) (hgp : g ≫ pY = pX) (hg : leftAnodyneExtensions g)
    (r : F ⟶ L) [LeftFibration r] :
    (monomorphisms SSet.{u}).rlp (overLMappingSpacePrecomp g hgp r) := by
  intro A B i hi
  have : Mono i := hi
  constructor
  intro α β sq
  let αF : A ⟶ (ihom Y).obj F := α ≫ pullback.snd _ _
  let βF : B ⟶ (ihom X).obj F := β ≫ pullback.snd _ _
  let α' : Y ⊗ A ⟶ F := MonoidalClosed.uncurry αF
  let β' : X ⊗ B ⟶ F := MonoidalClosed.uncurry βF
  have hcompat : (g ▷ A) ≫ α' = (X ◁ i) ≫ β' := by
    dsimp only [α', β', αF, βF]
    have h1 : (g ▷ A) ≫ MonoidalClosed.uncurry (α ≫ pullback.snd _ _) =
        MonoidalClosed.uncurry (α ≫ pullback.snd _ _ ≫ internalHomPrecomp g F) := by
      rw [← Category.assoc]
      exact (uncurry_comp_internalHomPrecomp_local _ _).symm
    have h2 : (X ◁ i) ≫ MonoidalClosed.uncurry (β ≫ pullback.snd _ _) =
        MonoidalClosed.uncurry (i ≫ β ≫ pullback.snd _ _) := by
      exact (MonoidalClosed.uncurry_natural_left i (β ≫ pullback.snd _ _)).symm
    rw [h1, h2]
    congr 1
    have hsq := congrArg (· ≫ pullback.snd _ _) sq.w
    simpa [overLMappingSpacePrecomp, Category.assoc] using hsq
  let P := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) g i
  have hP_la : leftAnodyneExtensions P.ι := leftAnodyneExtensions_pushoutObjObjι_left hg
  have : HasLiftingProperty P.ι r := leftAnodyneExtensions_hasLiftingProperty hP_la
  let top : P.pt ⟶ F := P.isPushout.desc α' β' hcompat
  let bot : Y ⊗ B ⟶ L := CartesianMonoidalCategory.fst Y B ≫ pY
  have hsqR : CommSq top P.ι r bot := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      change α' ≫ r = (Y ◁ i) ≫ CartesianMonoidalCategory.fst Y B ≫ pY
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      dsimp only [α', αF]
      rw [← MonoidalClosed.uncurry_natural_right]
      have hcond : α ≫ pullback.snd _ _ ≫ (ihom Y).map r =
          (α ≫ pullback.fst _ _) ≫ endpointVertex ((ihom Y).obj L) (ihomVertex pY) := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rw [Category.assoc, hcond, hom_deltaZero_ext (α ≫ pullback.fst _ _) (toDeltaZero A),
        toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      change β' ≫ r = (g ▷ B) ≫ CartesianMonoidalCategory.fst Y B ≫ pY
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hgp]
      dsimp only [β', βF]
      rw [← MonoidalClosed.uncurry_natural_right]
      have hcond : β ≫ pullback.snd _ _ ≫ (ihom X).map r =
          (β ≫ pullback.fst _ _) ≫ endpointVertex ((ihom X).obj L) (ihomVertex pX) := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rw [Category.assoc, hcond, hom_deltaZero_ext (β ≫ pullback.fst _ _) (toDeltaZero B),
        toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]⟩
  let liftF : B ⟶ (ihom Y).obj F := MonoidalClosed.curry hsqR.lift
  have hliftF_r : liftF ≫ (ihom Y).map r =
      toDeltaZero B ≫ endpointVertex ((ihom Y).obj L) (ihomVertex pY) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hsqR.fac_right]
    rw [toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]
  let l : B ⟶ overLMappingSpace pY r :=
    pullback.lift (toDeltaZero B) liftF hliftF_r.symm
  refine ⟨⟨{
    l := l
    fac_left := by
      apply pullback.hom_ext
      · exact hom_deltaZero_ext _ _
      · rw [Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        change ((MonoidalCategory.curriedTensor SSet.{u}).obj Y).map i ≫ hsqR.lift = α'
        rw [← P.inl_ι, Category.assoc, hsqR.fac_left, P.isPushout.inl_desc]
    fac_right := by
      apply pullback.hom_ext
      · exact hom_deltaZero_ext _ _
      · rw [Category.assoc]
        have h1 : overLMappingSpacePrecomp g hgp r ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ internalHomPrecomp g F := pullback.lift_snd _ _ _
        rw [h1, ← Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_comp_internalHomPrecomp_local, MonoidalClosed.uncurry_curry]
        change ((MonoidalCategory.curriedTensor SSet.{u}).map g).app B ≫ hsqR.lift = β'
        rw [← P.inr_ι, Category.assoc, hsqR.fac_left, P.isPushout.inr_desc] }⟩⟩

/-- Exact dual: precomposition along a right-anodyne map `g : X ⟶ Y` over `L` induces a trivial Kan
fibration on over-`L` mapping spaces `Map_L(Y, F) ⟶ Map_L(X, F)` for any `RightFibration r : F ⟶ L`. -/
theorem overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_rightAnodyne
    {L X Y F : SSet.{u}} {pX : X ⟶ L} {pY : Y ⟶ L}
    (g : X ⟶ Y) (hgp : g ≫ pY = pX) (hg : UnderSliceFibrantReplacement.rightAnodyneExtensions g)
    (r : F ⟶ L) [RightFibration r] :
    (monomorphisms SSet.{u}).rlp (overLMappingSpacePrecomp g hgp r) := by
  intro A B i hi
  have : Mono i := hi
  constructor
  intro α β sq
  let αF : A ⟶ (ihom Y).obj F := α ≫ pullback.snd _ _
  let βF : B ⟶ (ihom X).obj F := β ≫ pullback.snd _ _
  let α' : Y ⊗ A ⟶ F := MonoidalClosed.uncurry αF
  let β' : X ⊗ B ⟶ F := MonoidalClosed.uncurry βF
  have hcompat : (g ▷ A) ≫ α' = (X ◁ i) ≫ β' := by
    dsimp only [α', β', αF, βF]
    have h1 : (g ▷ A) ≫ MonoidalClosed.uncurry (α ≫ pullback.snd _ _) =
        MonoidalClosed.uncurry (α ≫ pullback.snd _ _ ≫ internalHomPrecomp g F) := by
      rw [← Category.assoc]
      exact (uncurry_comp_internalHomPrecomp_local _ _).symm
    have h2 : (X ◁ i) ≫ MonoidalClosed.uncurry (β ≫ pullback.snd _ _) =
        MonoidalClosed.uncurry (i ≫ β ≫ pullback.snd _ _) := by
      exact (MonoidalClosed.uncurry_natural_left i (β ≫ pullback.snd _ _)).symm
    rw [h1, h2]
    congr 1
    have hsq := congrArg (· ≫ pullback.snd _ _) sq.w
    simpa [overLMappingSpacePrecomp, Category.assoc] using hsq
  let P := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) g i
  have hP_ra : UnderSliceFibrantReplacement.rightAnodyneExtensions P.ι :=
    rightAnodyneExtensions_pushoutObjObjι' P hg
  have : HasLiftingProperty P.ι r :=
    UnderSliceFibrantReplacement.rightAnodyneExtensions_hasLiftingProperty hP_ra
  let top : P.pt ⟶ F := P.isPushout.desc α' β' hcompat
  let bot : Y ⊗ B ⟶ L := CartesianMonoidalCategory.fst Y B ≫ pY
  have hsqR : CommSq top P.ι r bot := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      change α' ≫ r = (Y ◁ i) ≫ CartesianMonoidalCategory.fst Y B ≫ pY
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      dsimp only [α', αF]
      rw [← MonoidalClosed.uncurry_natural_right]
      have hcond : α ≫ pullback.snd _ _ ≫ (ihom Y).map r =
          (α ≫ pullback.fst _ _) ≫ endpointVertex ((ihom Y).obj L) (ihomVertex pY) := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rw [Category.assoc, hcond, hom_deltaZero_ext (α ≫ pullback.fst _ _) (toDeltaZero A),
        toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      change β' ≫ r = (g ▷ B) ≫ CartesianMonoidalCategory.fst Y B ≫ pY
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hgp]
      dsimp only [β', βF]
      rw [← MonoidalClosed.uncurry_natural_right]
      have hcond : β ≫ pullback.snd _ _ ≫ (ihom X).map r =
          (β ≫ pullback.fst _ _) ≫ endpointVertex ((ihom X).obj L) (ihomVertex pX) := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rw [Category.assoc, hcond, hom_deltaZero_ext (β ≫ pullback.fst _ _) (toDeltaZero B),
        toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]⟩
  let liftF : B ⟶ (ihom Y).obj F := MonoidalClosed.curry hsqR.lift
  have hliftF_r : liftF ≫ (ihom Y).map r =
      toDeltaZero B ≫ endpointVertex ((ihom Y).obj L) (ihomVertex pY) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hsqR.fac_right]
    rw [toDeltaZero_comp_endpointVertex_ihom, MonoidalClosed.uncurry_curry]
  let l : B ⟶ overLMappingSpace pY r :=
    pullback.lift (toDeltaZero B) liftF hliftF_r.symm
  refine ⟨⟨{
    l := l
    fac_left := by
      apply pullback.hom_ext
      · exact hom_deltaZero_ext _ _
      · rw [Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        change ((MonoidalCategory.curriedTensor SSet.{u}).obj Y).map i ≫ hsqR.lift = α'
        rw [← P.inl_ι, Category.assoc, hsqR.fac_left, P.isPushout.inl_desc]
    fac_right := by
      apply pullback.hom_ext
      · exact hom_deltaZero_ext _ _
      · rw [Category.assoc]
        have h1 : overLMappingSpacePrecomp g hgp r ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ internalHomPrecomp g F := pullback.lift_snd _ _ _
        rw [h1, ← Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_comp_internalHomPrecomp_local, MonoidalClosed.uncurry_curry]
        change ((MonoidalCategory.curriedTensor SSet.{u}).map g).app B ≫ hsqR.lift = β'
        rw [← P.inr_ι, Category.assoc, hsqR.fac_left, P.isPushout.inr_desc] }⟩⟩

/-- Postcomposition by `r : F ⟶ L` restricts to `relativeInternalHom W F ⟶ relativeInternalHom W L`,
and forms a strict pullback square whenever `r` reflects equivalences (`EdgeIsEquivalence`). -/
private lemma relativeInternalHom_postcomp_isPullback
    {X : SSet.{u}} (W : EdgeMarking X) {F L : SSet.QCat.{u}} (r : F ⟶ L)
    (hrefl : ∀ {a b : F.obj _⦋0⦌} (e : SSet.Edge a b),
      EdgeIsEquivalence (e.map r.hom) → EdgeIsEquivalence e) :
    ∃ rRel : (relativeInternalHom W F.obj : SSet.{u}) ⟶ (relativeInternalHom W L.obj : SSet.{u}),
      IsPullback (relativeInternalHom W F.obj).ι rRel ((ihom X).map r.hom)
        (relativeInternalHom W L.obj).ι := by
  have hmem : ∀ (U : SimplexCategoryᵒᵖ) (s : (relativeInternalHom W F.obj).obj U),
      ((ihom X).map r.hom).app U s.1 ∈ (relativeInternalHom W L.obj).obj U := by
    intro U s v e he
    have hs := s.2 v e he
    have hmap : internalHomVertexMap X L.obj
        (((ihom X).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op
          (((ihom X).map r.hom).app U s.1)) =
        internalHomVertexMap X F.obj
          (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op s.1) ≫ r.hom := by
      rw [← NatTrans.naturality_apply ((ihom X).map r.hom)
        (SimplexCategory.const ⦋0⦌ U.unop v).op s.1]
      have heq : ihomVertex (internalHomVertexMap X F.obj
          (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op s.1)) =
          ((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op s.1 := by
        dsimp only [ihomVertex, internalHomVertexMap, MonoidalClosed.uncurry', MonoidalClosed.curry']
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry,
          Equiv.apply_symm_apply]
      conv_lhs => rw [← heq]
      rw [ihomVertex_comp_postcomp, internalHomVertexMap_ihomVertex]
    have hedge : ((SSet.Edge.mk' e).map (internalHomVertexMap X L.obj
        (((ihom X).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op
          (((ihom X).map r.hom).app U s.1)))).edge =
        (((SSet.Edge.mk' e).map (internalHomVertexMap X F.obj
          (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op s.1))).map r.hom).edge := by
      rw [hmap]; rfl
    have hEq := edgeIsEquivalence_map_local r.hom _ hs
    exact edgeIsEquivalence_of_edge_eq_local _ _ hedge hEq
  let rRel : (relativeInternalHom W F.obj : SSet.{u}) ⟶ (relativeInternalHom W L.obj : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨((ihom X).map r.hom).app U s.1, hmem U s⟩
      naturality := fun {U V} φ ↦ by
        ext s; apply Subtype.ext
        exact NatTrans.naturality_apply ((ihom X).map r.hom) φ s.1 }
  refine ⟨rRel, ⟨⟨by ext U s; rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨s.fst.app U x, by
        intro v e he
        have hcond := congrFun (congrArg (fun t ↦ t.app U) s.condition) x
        have hmemL : ((ihom X).map r.hom).app U (s.fst.app U x) ∈ (relativeInternalHom W L.obj).obj U := by
          change (s.fst ≫ (ihom X).map r.hom).app U x ∈ _
          rw [hcond]
          exact (s.snd.app U x).2
        have hsL := hmemL v e he
        have hmap : internalHomVertexMap X L.obj
            (((ihom X).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op
              (((ihom X).map r.hom).app U (s.fst.app U x))) =
            internalHomVertexMap X F.obj
              (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op (s.fst.app U x)) ≫ r.hom := by
          rw [← NatTrans.naturality_apply ((ihom X).map r.hom)
            (SimplexCategory.const ⦋0⦌ U.unop v).op (s.fst.app U x)]
          have heq : ihomVertex (internalHomVertexMap X F.obj
              (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op (s.fst.app U x))) =
              ((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op (s.fst.app U x) := by
            dsimp only [ihomVertex, internalHomVertexMap, MonoidalClosed.uncurry', MonoidalClosed.curry']
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry,
              Equiv.apply_symm_apply]
          conv_lhs => rw [← heq]
          rw [ihomVertex_comp_postcomp, internalHomVertexMap_ihomVertex]
        have hedge : (((SSet.Edge.mk' e).map (internalHomVertexMap X F.obj
            (((ihom X).obj F.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op (s.fst.app U x)))).map r.hom).edge =
            ((SSet.Edge.mk' e).map (internalHomVertexMap X L.obj
              (((ihom X).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop v).op
                (((ihom X).map r.hom).app U (s.fst.app U x))))).edge := by
          rw [hmap]; rfl
        exact hrefl _ (edgeIsEquivalence_of_edge_eq_local _ _ hedge hsL)⟩
      naturality := fun {U V} φ ↦ by
        ext x; apply Subtype.ext
        exact NatTrans.naturality_apply s.fst φ x })
    (fun s ↦ by ext U x; rfl)
    (fun s ↦ by
      ext U x; apply Subtype.ext
      exact congrFun (congrArg (fun t ↦ t.app U) s.condition) x)
    (fun s m hm1 _ ↦ by
      ext U x; apply Subtype.ext
      exact congrFun (congrArg (fun t ↦ t.app U) hm1) x)⟩⟩⟩

/-- If `j : E_A ⟶ E'` satisfies `MappingQuasicategoryLocalizationProperty W_A j` over `L`
(`j ≫ p' = p_A ≫ ell.hom`), and `r : F ⟶ L` is an isofibration reflecting equivalences
(in particular any `LeftFibration` or `RightFibration`), then `overLMappingSpacePrecomp j hjp r`
is a bicategorical equivalence `Map_L(E', F) ⟶ Map_L(E_A, F)`. -/
theorem overLMappingSpacePrecomp_isBicategoricalEquivalence_of_mappingLocalization
    {L : SSet.QCat.{u}} {E_A E' F : SSet.QCat.{u}}
    {pA_L : E_A.obj ⟶ L.obj} {p' : E'.obj ⟶ L.obj}
    (W_A : EdgeMarking E_A.obj) (j : E_A ⟶ E') (hjp : j.hom ≫ p' = pA_L)
    (hjLoc : MappingQuasicategoryLocalizationProperty W_A j)
    (r : F ⟶ L) (_hr_iso : QCatIsofibration r.hom)
    (hr_ihom_iso : QCatIsofibration ((ihom E'.obj).map r.hom) ∧
      QCatIsofibration ((ihom E_A.obj).map r.hom))
    (hrefl : ∀ {a b : F.obj _⦋0⦌} (e : SSet.Edge a b),
      EdgeIsEquivalence (e.map r.hom) → EdgeIsEquivalence e) :
    have : SSet.InnerFibration
        (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p'))
          ((ihom E'.obj).map r.hom)) :=
      (qcatIsofibration_pullback_fst _ _ hr_ihom_iso.1).innerFibration
    have : SSet.InnerFibration
        (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
          ((ihom E_A.obj).map r.hom)) :=
      (qcatIsofibration_pullback_fst _ _ hr_ihom_iso.2).innerFibration
    have : SSet.Quasicategory (overLMappingSpace p' r.hom) :=
      SSet.quasicategory_of_innerFibration
        (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p'))
          ((ihom E'.obj).map r.hom))
    have : SSet.Quasicategory (overLMappingSpace pA_L r.hom) :=
      SSet.quasicategory_of_innerFibration
        (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
          ((ihom E_A.obj).map r.hom))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (overLMappingSpacePrecomp j.hom hjp r.hom) :
        (⟨overLMappingSpace p' r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨overLMappingSpace pA_L r.hom, inferInstance⟩) := by
  dsimp only
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory F.obj := F.property
  have _ : SSet.Quasicategory ((ihom E'.obj).obj L.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom E'.obj).obj F.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom E_A.obj).obj L.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom E_A.obj).obj F.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory (relativeInternalHom W_A L.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_A
  have _ : SSet.Quasicategory (relativeInternalHom W_A F.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_A
  have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_local
  obtain ⟨rRel, hpbRel⟩ := relativeInternalHom_postcomp_isPullback W_A r hrefl
  have hrRel_iso : QCatIsofibration rRel :=
    qcatIsofibration_of_isPullback hpbRel.flip hr_ihom_iso.2
  obtain ⟨locL⟩ := hjLoc.universal L
  obtain ⟨locF⟩ := hjLoc.universal F
  let vL : (relativeInternalHom W_A L.obj : SSet.{u}) _⦋0⦌ :=
    locL.comparison.app (op ⦋0⦌) (ihomVertex p')
  have hvL_val : vL.1 = ihomVertex pA_L := by
    have h1 := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) locL.comparison_comp_inclusion)
      (ihomVertex p')
    exact h1.trans ((ihomVertex_comp_precomp j.hom p').trans (congrArg ihomVertex hjp))
  have hpbA_rel : IsPullback
      (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
        ((ihom E_A.obj).map r.hom))
      (hpbRel.lift
        (pullback.snd (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
          ((ihom E_A.obj).map r.hom))
        (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
          ((ihom E_A.obj).map r.hom) ≫ endpointVertex (relativeInternalHom W_A L.obj) vL)
        (by
          rw [Category.assoc]
          have hep : endpointVertex (relativeInternalHom W_A L.obj) vL ≫
              (relativeInternalHom W_A L.obj).ι =
              endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L) := by
            ext U x
            change ((ihom E_A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op vL.1 =
              ((ihom E_A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pA_L)
            rw [hvL_val]
          rw [hep]
          exact pullback.condition.symm))
      (endpointVertex (relativeInternalHom W_A L.obj) vL) rRel := by
    have hep : endpointVertex (relativeInternalHom W_A L.obj) vL ≫
        (relativeInternalHom W_A L.obj).ι =
        endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L) := by
      ext U x
      change ((ihom E_A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op vL.1 =
        ((ihom E_A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex pA_L)
      rw [hvL_val]
    refine (IsPullback.of_right ?_ (by simp) hpbRel).flip
    simpa only [hep, hpbRel.lift_fst] using
      (IsPullback.of_hasPullback (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L))
        ((ihom E_A.obj).map r.hom)).flip
  have hAg : 𝟙 (Δ[0] : SSet.{u}) ≫ endpointVertex (relativeInternalHom W_A L.obj) vL =
      endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p') ≫ locL.comparison := by
    rw [Category.id_comp]
    ext U x; apply Subtype.ext
    change ((ihom E_A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op vL.1 =
      (locL.comparison.app U (((ihom E'.obj).obj L.obj).map
        (SimplexCategory.const U.unop ⦋0⦌ 0).op (ihomVertex p'))).1
    exact (congrArg Subtype.val
      (NatTrans.naturality_apply locL.comparison (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (ihomVertex p'))).symm
  have hBq : locF.comparison ≫ rRel = ((ihom E'.obj).map r.hom) ≫ locL.comparison := by
    apply (cancel_mono (relativeInternalHom W_A L.obj).ι).1
    rw [Category.assoc, Category.assoc, ← hpbRel.w, ← Category.assoc,
      locF.comparison_comp_inclusion, locL.comparison_comp_inclusion]
    exact internalHomPrecomp_comp_ihomMap j.hom r.hom
  have hglued := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p'))
      ((ihom E'.obj).map r.hom))
    hpbA_rel hr_ihom_iso.1 hrRel_iso
    (𝟙 (Δ[0] : SSet.{u})) locF.comparison locL.comparison hAg hBq
    (isBicategoricalEquivalence_id (⟨Δ[0], inferInstance⟩ : SSet.QCat.{u}))
    locF.isEquivalence locL.isEquivalence
  have _ : SSet.InnerFibration
      (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom)) :=
    (qcatIsofibration_pullback_fst _ _ hr_ihom_iso.1).innerFibration
  have _ : SSet.InnerFibration
      (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L)) ((ihom E_A.obj).map r.hom)) :=
    (qcatIsofibration_pullback_fst _ _ hr_ihom_iso.2).innerFibration
  have _ : SSet.Quasicategory (overLMappingSpace p' r.hom) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom))
  have _ : SSet.Quasicategory (overLMappingSpace pA_L r.hom) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L)) ((ihom E_A.obj).map r.hom))
  have heq_hom :
      (ObjectProperty.homMk (overLMappingSpacePrecomp j.hom hjp r.hom) :
        (⟨overLMappingSpace p' r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨overLMappingSpace pA_L r.hom, inferInstance⟩) =
      ObjectProperty.homMk
        (hpbA_rel.lift
          (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ 𝟙 _)
          (pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ locF.comparison)
          (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, pullback.condition,
            Category.assoc])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change overLMappingSpacePrecomp j.hom hjp r.hom ≫ pullback.fst _ _ = _
      simp [overLMappingSpacePrecomp]
    · change overLMappingSpacePrecomp j.hom hjp r.hom ≫ pullback.snd _ _ = _
      rw [show overLMappingSpacePrecomp j.hom hjp r.hom ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ internalHomPrecomp j.hom F.obj from pullback.lift_snd _ _ _]
      have h1 := hpbA_rel.lift_snd
        (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ 𝟙 _)
        (pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ locF.comparison)
        (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, pullback.condition,
          Category.assoc])
      have h2 := congrArg (· ≫ (relativeInternalHom W_A F.obj).ι) h1
      have h2' :
          hpbA_rel.lift
            (pullback.fst (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ 𝟙 _)
            (pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫ locF.comparison)
            (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, pullback.condition,
              Category.assoc]) ≫
          pullback.snd (endpointVertex ((ihom E_A.obj).obj L.obj) (ihomVertex pA_L)) ((ihom E_A.obj).map r.hom) =
          pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫
            internalHomPrecomp j.hom F.obj := by
        have h3 : (pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫
            locF.comparison) ≫ (relativeInternalHom W_A F.obj).ι =
            pullback.snd (endpointVertex ((ihom E'.obj).obj L.obj) (ihomVertex p')) ((ihom E'.obj).map r.hom) ≫
              internalHomPrecomp j.hom F.obj := by
          rw [Category.assoc, locF.comparison_comp_inclusion]
        simpa only [Category.assoc, hpbRel.lift_fst] using h2.trans h3
      exact h2'.symm
  simpa only [heq_hom] using hglued

/-- **Over-`L` Yoneda recognition**: if `u : E₁ ⟶ E₂` is a morphism over `L` (`u ≫ p₂ = p₁`)
between `QCatIsofibration`s (e.g. `LeftFibration`s or `RightFibration`s) over `L` such that
`overLMappingSpacePrecomp u hu p₁` and `overLMappingSpacePrecomp u hu p₂` are bicategorical
equivalences, then `u` is a bicategorical equivalence in `SSet.QCat`. -/
theorem isBicategoricalEquivalence_of_overLMappingSpacePrecomp
    {L E₁ E₂ : SSet.QCat.{u}} (p₁ : E₁.obj ⟶ L.obj) (p₂ : E₂.obj ⟶ L.obj)
    (u : E₁ ⟶ E₂) (hu : u.hom ≫ p₂ = p₁)
    (hp₁_ihom : QCatIsofibration ((ihom E₁.obj).map p₁) ∧ QCatIsofibration ((ihom E₂.obj).map p₁))
    (hp₂_ihom : QCatIsofibration ((ihom E₁.obj).map p₂) ∧ QCatIsofibration ((ihom E₂.obj).map p₂))
    (hPre1 :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂))
            ((ihom E₂.obj).map p₁)) :=
        (qcatIsofibration_pullback_fst _ _ hp₁_ihom.2).innerFibration
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁))
            ((ihom E₁.obj).map p₁)) :=
        (qcatIsofibration_pullback_fst _ _ hp₁_ihom.1).innerFibration
      have : SSet.Quasicategory (overLMappingSpace p₂ p₁) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂))
            ((ihom E₂.obj).map p₁))
      have : SSet.Quasicategory (overLMappingSpace p₁ p₁) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁))
            ((ihom E₁.obj).map p₁))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp u.hom hu p₁) :
          (⟨overLMappingSpace p₂ p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p₁ p₁, inferInstance⟩))
    (hPre2 :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂))
            ((ihom E₂.obj).map p₂)) :=
        (qcatIsofibration_pullback_fst _ _ hp₂_ihom.2).innerFibration
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁))
            ((ihom E₁.obj).map p₂)) :=
        (qcatIsofibration_pullback_fst _ _ hp₂_ihom.1).innerFibration
      have : SSet.Quasicategory (overLMappingSpace p₂ p₂) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂))
            ((ihom E₂.obj).map p₂))
      have : SSet.Quasicategory (overLMappingSpace p₁ p₂) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁))
            ((ihom E₁.obj).map p₂))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp u.hom hu p₂) :
          (⟨overLMappingSpace p₂ p₂, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p₁ p₂, inferInstance⟩)) :
    IsBicategoricalEquivalence u := by
  have _ : SSet.Quasicategory E₁.obj := E₁.property
  have _ : SSet.Quasicategory E₂.obj := E₂.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_local
  have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)) :=
    (qcatIsofibration_pullback_fst _ _ hp₁_ihom.2).innerFibration
  have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁)) ((ihom E₁.obj).map p₁)) :=
    (qcatIsofibration_pullback_fst _ _ hp₁_ihom.1).innerFibration
  have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₂)) :=
    (qcatIsofibration_pullback_fst _ _ hp₂_ihom.2).innerFibration
  have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁)) ((ihom E₁.obj).map p₂)) :=
    (qcatIsofibration_pullback_fst _ _ hp₂_ihom.1).innerFibration
  have _ : SSet.Quasicategory (overLMappingSpace p₂ p₁) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁))
  have _ : SSet.Quasicategory (overLMappingSpace p₁ p₁) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁)) ((ihom E₁.obj).map p₁))
  have _ : SSet.Quasicategory (overLMappingSpace p₂ p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₂))
  have _ : SSet.Quasicategory (overLMappingSpace p₁ p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex p₁)) ((ihom E₁.obj).map p₂))
  have _ : (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₁)).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hPre1
  have _ : (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hPre2
  -- 1. Extract `v : E₂ ⟶ E₁` over `L` from essential surjectivity of `u^* : Map_L(E₂, E₁) ⟶ Map_L(E₁, E₁)`.
  let id1Vert : (overLMappingSpace p₁ p₁) _⦋0⦌ :=
    overLMappingSpaceVertex (𝟙 E₁.obj) (Category.id_comp p₁)
  let id1Obj : SSet.hoFunctor.obj (overLMappingSpace p₁ p₁) :=
    SSet.HomotopyCategory.objEquiv.symm id1Vert
  let vObj := ((SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₁)).toFunctor).objPreimage id1Obj
  let vIso := ((SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₁)).toFunctor).objObjPreimageIso id1Obj
  let vVert : (overLMappingSpace p₂ p₁) _⦋0⦌ := SSet.HomotopyCategory.objEquiv vObj
  let vHom : E₂.obj ⟶ E₁.obj :=
    internalHomVertexMap E₂.obj E₁.obj
      ((pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert)
  have hv_proj : vHom ≫ p₁ = p₂ := by
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂))
        (g := (ihom E₂.obj).map p₁))) vVert
    have hfst : (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)).app (op ⦋0⦌)
        ((pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert) =
        ihomVertex p₂ := by
      have h0 : (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert =
          SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1) := Subsingleton.elim _ _
      rw [h0]; simp [endpointVertex]
    have hpost := hcond.symm.trans hfst
    have hfv : ihomVertex vHom =
        (pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert := by
      have h : MonoidalClosed.curry' vHom =
          (SSet.unitHomEquiv _).symm
            ((pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert) := by
        dsimp only [vHom, internalHomVertexMap, MonoidalClosed.uncurry', MonoidalClosed.curry']
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry]
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' vHom) = _
      rw [h, Equiv.apply_symm_apply]
    change ((ihom E₂.obj).map p₁).app (op ⦋0⦌)
      ((pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex p₂)) ((ihom E₂.obj).map p₁)).app (op ⦋0⦌) vVert) =
      ihomVertex p₂ at hpost
    rw [← hfv, ihomVertex_comp_postcomp] at hpost
    have hinv := congrArg (internalHomVertexMap E₂.obj L.obj) hpost
    rwa [internalHomVertexMap_ihomVertex, internalHomVertexMap_ihomVertex] at hinv
  let v : E₂ ⟶ E₁ := ObjectProperty.homMk vHom
  have hvVert_eq : overLMappingSpaceVertex vHom hv_proj = vVert := overLMappingSpace_vertex_eq vVert
  have huv_obj :
      (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₁)).toFunctor.obj vObj =
      SSet.HomotopyCategory.objEquiv.symm
        (overLMappingSpaceVertex (u.hom ≫ vHom) (by rw [Category.assoc, hv_proj, hu])) := by
    apply SSet.HomotopyCategory.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (overLMappingSpacePrecomp u.hom hu p₁).app (op ⦋0⦌) vVert = _
    rw [← hvVert_eq]
    exact overLMappingSpacePrecomp_vertex u.hom hu vHom hv_proj
  -- Helper to push an isomorphism in `hoFunctor (overLMappingSpace pX r)` to a `TwoIso` in `QCat`.
  have pushToTwoIso : ∀ {X Y : SSet.QCat.{u}} {pX : X.obj ⟶ L.obj} {pY : Y.obj ⟶ L.obj}
      [SSet.Quasicategory (overLMappingSpace pX pY)]
      (f g : X ⟶ Y) (hf : f.hom ≫ pY = pX) (hg : g.hom ≫ pY = pX),
      (SSet.HomotopyCategory.objEquiv.symm (overLMappingSpaceVertex f.hom hf) ≅
        SSet.HomotopyCategory.objEquiv.symm (overLMappingSpaceVertex g.hom hg)) →
      Nonempty (f ≅ g) := by
    intro X Y pX pY _ f g hf hg hIso
    let _ : SSet.Quasicategory X.obj := X.property
    let _ : SSet.Quasicategory Y.obj := Y.property
    let _ : SSet.Quasicategory ((ihom X.obj).obj Y.obj) := quasicategory_ihom
    let sndMap := pullback.snd (endpointVertex ((ihom X.obj).obj L.obj) (ihomVertex pX)) ((ihom X.obj).map pY)
    let hIsoIhom := (SSet.hoFunctor.map sndMap).toFunctor.mapIso hIso
    have hsrc : (SSet.hoFunctor.map sndMap).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm (overLMappingSpaceVertex f.hom hf)) =
        SSet.HomotopyCategory.objEquiv.symm (ihomVertex f.hom) := by
      apply SSet.HomotopyCategory.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact overLMappingSpaceVertex_snd f.hom hf
    have htgt : (SSet.hoFunctor.map sndMap).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm (overLMappingSpaceVertex g.hom hg)) =
        SSet.HomotopyCategory.objEquiv.symm (ihomVertex g.hom) := by
      apply SSet.HomotopyCategory.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact overLMappingSpaceVertex_snd g.hom hg
    let hIso' : SSet.HomotopyCategory.objEquiv.symm (ihomVertex f.hom) ≅
        SSet.HomotopyCategory.objEquiv.symm (ihomVertex g.hom) :=
      (eqToIso hsrc.symm).trans (hIsoIhom.trans (eqToIso htgt))
    obtain ⟨eEdge, heEdge⟩ := homotopyCategory_homMk_surjective_of_quasicategory hIso'.hom
    let eFull : SSet.Edge (ihomVertex f.hom) (ihomVertex g.hom) :=
      { edge := eEdge.edge
        src_eq := by simp [eEdge.src_eq]
        tgt_eq := by simp [eEdge.tgt_eq] }
    have heEq : EdgeIsEquivalence eFull := by
      change IsIso (SSet.Truncated.HomotopyCategory.homMk eFull.toTruncated)
      have htr : eFull.toTruncated = eEdge := by apply SSet.Truncated.Edge.ext; rfl
      rw [htr, heEdge]; infer_instance
    exact ⟨twoIsoOfInternalHomEquivalenceEdge (X := X) (Y := Y) eFull heEq⟩
  -- 2. Obtain `η : u ≫ v ≅ 𝟙 E₁` in `SSet.QCat`.
  have huv_proj : (u ≫ v).hom ≫ p₁ = p₁ := by
    change (u.hom ≫ vHom) ≫ p₁ = p₁
    rw [Category.assoc, hv_proj, hu]
  have hvu_proj : (v ≫ u).hom ≫ p₂ = p₂ := by
    change (vHom ≫ u.hom) ≫ p₂ = p₂
    rw [Category.assoc, hu, hv_proj]
  let hIsoUV :
      SSet.HomotopyCategory.objEquiv.symm
        (overLMappingSpaceVertex (u ≫ v).hom huv_proj) ≅
      SSet.HomotopyCategory.objEquiv.symm id1Vert :=
    (eqToIso huv_obj.symm).trans vIso
  obtain ⟨η⟩ := pushToTwoIso (u ≫ v) (𝟙 E₁) huv_proj
    (Category.id_comp p₁) hIsoUV
  -- 3. Postcompose `hIsoUV` with `u` in `Map_L(E₁, E₂)` and reflect along `u^* : Map_L(E₂, E₂) ⟶ Map_L(E₁, E₂)`.
  let postU := overLMappingSpacePostcomp p₁ u.hom hu
  let hIsoUVU := (SSet.hoFunctor.map postU).toFunctor.mapIso hIsoUV
  let vuVert : (overLMappingSpace p₂ p₂) _⦋0⦌ :=
    overLMappingSpaceVertex (v ≫ u).hom hvu_proj
  let id2Vert : (overLMappingSpace p₂ p₂) _⦋0⦌ :=
    overLMappingSpaceVertex (𝟙 E₂.obj) (Category.id_comp p₂)
  have hPre_vu :
      (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm vuVert) =
      (SSet.hoFunctor.map postU).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm
          (overLMappingSpaceVertex (u ≫ v).hom huv_proj)) := by
    apply SSet.HomotopyCategory.objEquiv.injective
    change (overLMappingSpacePrecomp u.hom hu p₂).app (op ⦋0⦌) vuVert =
      postU.app (op ⦋0⦌) (overLMappingSpaceVertex (u ≫ v).hom huv_proj)
    rw [overLMappingSpacePrecomp_vertex, overLMappingSpacePostcomp_vertex]
    rfl
  have hPre_id2 :
      (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm id2Vert) =
      (SSet.hoFunctor.map postU).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm id1Vert) := by
    apply SSet.HomotopyCategory.objEquiv.injective
    change (overLMappingSpacePrecomp u.hom hu p₂).app (op ⦋0⦌) id2Vert =
      postU.app (op ⦋0⦌) id1Vert
    rw [overLMappingSpacePrecomp_vertex, overLMappingSpacePostcomp_vertex]
    simp only [Category.comp_id, Category.id_comp]
  let hIsoImage :
      (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm vuVert) ≅
      (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor.obj
        (SSet.HomotopyCategory.objEquiv.symm id2Vert) :=
    (eqToIso hPre_vu).trans (hIsoUVU.trans (eqToIso hPre_id2.symm))
  let hIsoVU :
      SSet.HomotopyCategory.objEquiv.symm vuVert ≅
      SSet.HomotopyCategory.objEquiv.symm id2Vert :=
    Functor.preimageIso (SSet.hoFunctor.map (overLMappingSpacePrecomp u.hom hu p₂)).toFunctor hIsoImage
  obtain ⟨ε⟩ := pushToTwoIso (v ≫ u) (𝟙 E₂) hvu_proj
    (Category.id_comp p₂) hIsoVU
  let _ : Category (E₁ ⟶ E₁) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (E₂ ⟶ E₂) := SSet.QCat.bicategory.homCategory _ _
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, rfl⟩

/-- **General over-`L` model descent for `LeftFibration`s**:
given `ell : A ⟶ L`, an edge marking `W : EdgeMarking A.obj`, a `LeftFibration p_A : E_A ⟶ A.obj`,
and an over-`L` model `p' : E' ⟶ L.obj` (`LeftFibration`) with `j : E_A ⟶ E'` over `ell`
(`j ≫ p' = p_A ≫ ell.hom`) such that:
1. the over-`A` comparison `E_A ⟶ pullback ell.hom p'` is a bicategorical equivalence, and
2. `pullback.snd ell.hom p' : pullback ell.hom p' ⟶ E'` is a mapping-quasicategory localization
   at `pullbackEdgeMarkingAlong (pullback.fst ell.hom p') W`,
then the canonical over-`L` lift `u : leftFibrantReplacement (p_A ≫ ell.hom) ⟶ E'` AND the
canonical over-`A` descent unit `E_A ⟶ pullback ell.hom (leftFibrantReplacementProj (p_A ≫ ell.hom))`
are both bicategorical equivalences in `SSet.QCat`. -/
theorem leftFibration_descent_of_overL_model_and_pullback_localization
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    {E_A E' : SSet.{u}} (p_A : E_A ⟶ A.obj) (p' : E' ⟶ L.obj)
    [LeftFibration p_A] [LeftFibration p']
    (j : E_A ⟶ E') (hjp : j ≫ p' = p_A ≫ ell.hom)
    (hc'_eq :
      have : SSet.Quasicategory A.obj := A.property
      have : SSet.Quasicategory E_A := quasicategory_of_leftFibration p_A
      have : LeftFibration (pullback.fst ell.hom p') :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
      have : SSet.Quasicategory (pullback ell.hom p') :=
        quasicategory_of_leftFibration (pullback.fst ell.hom p')
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (pullback.lift p_A j hjp.symm) :
          (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩))
    (hPbLoc :
      have : SSet.Quasicategory L.obj := L.property
      have : SSet.Quasicategory E' := quasicategory_of_leftFibration p'
      have : LeftFibration (pullback.fst ell.hom p') :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
      have : SSet.Quasicategory (pullback ell.hom p') :=
        quasicategory_of_leftFibration (pullback.fst ell.hom p')
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.fst ell.hom p') W)
        (ObjectProperty.homMk (pullback.snd ell.hom p') :
          (⟨pullback ell.hom p', inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory E_A := quasicategory_of_leftFibration p_A
    have : LeftFibration
        (pullback.fst ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom))) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom)))
    have : SSet.Quasicategory
        (pullback ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom))) :=
      quasicategory_of_leftFibration
        (pullback.fst ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom)))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift p_A
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement (p_A ≫ ell.hom))
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p_A ≫ ell.hom)).symm) :
        (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom
            (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom)),
            inferInstance⟩) := by
  dsimp only
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory E_A := quasicategory_of_leftFibration p_A
  have _ : SSet.Quasicategory E' := quasicategory_of_leftFibration p'
  have _ : LeftFibration (pullback.fst ell.hom p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
  have _ : SSet.Quasicategory (pullback ell.hom p') :=
    quasicategory_of_leftFibration (pullback.fst ell.hom p')
  let E_L := UnderSliceFibrantReplacement.leftFibrantReplacement (p_A ≫ ell.hom)
  let p_L : E_L ⟶ L.obj := UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom)
  let q : E_A ⟶ E_L := UnderSliceFibrantReplacement.toLeftFibrantReplacement (p_A ≫ ell.hom)
  have _ : LeftFibration p_L :=
    UnderSliceFibrantReplacement.leftFibrantReplacementProj_leftFibration (p_A ≫ ell.hom)
  have _ : SSet.Quasicategory E_L := quasicategory_of_leftFibration p_L
  let u : E_L ⟶ E' :=
    UnderSliceFibrantReplacement.leftFibrantReplacementLift (p_A ≫ ell.hom) p' j hjp
  have hu_comp : q ≫ u = j :=
    UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_lift (p_A ≫ ell.hom) p' j hjp
  have hu_proj : u ≫ p' = p_L :=
    UnderSliceFibrantReplacement.leftFibrantReplacementLift_comp_proj (p_A ≫ ell.hom) p' j hjp
  -- Step 1: `j : E_A ⟶ E'` is a `W_A`-localization (composite of fiberwise equiv `c'` and `hPbLoc`).
  let W_A := pullbackEdgeMarkingAlong p_A W
  let W_pb := pullbackEdgeMarkingAlong (pullback.fst ell.hom p') W
  let c' : E_A ⟶ pullback ell.hom p' := pullback.lift p_A j hjp.symm
  have hc'_p : c' ≫ pullback.fst ell.hom p' = p_A := pullback.lift_fst _ _ _
  have hc'_fib : ∀ b : A.obj _⦋0⦌,
      have : LeftFibration (pullback.fst (endpointVertex A.obj b) p_A) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex A.obj b) (pullback.fst ell.hom p')) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p_A) :=
        quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p_A)
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) (pullback.fst ell.hom p')) :=
        quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) (pullback.fst ell.hom p'))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A.obj b) p_A)
            (pullback.snd (endpointVertex A.obj b) p_A ≫ c')
            (by rw [Category.assoc, hc'_p, pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b) p_A, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b) (pullback.fst ell.hom p'), inferInstance⟩) :=
    isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration p_A
      (pullback.fst ell.hom p') c' hc'_p hc'_eq
  have hc'_W : IsWLocalizationEquivalence W_A W_pb c' (fun e he ↦ by
      change W.marked ((c' ≫ pullback.fst ell.hom p').app (op ⦋1⦌) e)
      rw [hc'_p]; exact he) := by
    exact isWLocalizationEquivalence_of_leftFibration_fiberwise p_A (pullback.fst ell.hom p')
      c' hc'_p W (fun e he ↦ by
        change W.marked ((c' ≫ pullback.fst ell.hom p').app (op ⦋1⦌) e)
        rw [hc'_p]; exact he) (fun b ↦ by
        have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_local
        have _ : LeftFibration (pullback.fst (endpointVertex A.obj b) p_A) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        have _ : LeftFibration (pullback.fst (endpointVertex A.obj b) (pullback.fst ell.hom p')) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        have _ : LeftFibration (pullback.snd p_A (endpointVertex A.obj b)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback p_A (endpointVertex A.obj b)).flip
        have _ : LeftFibration (pullback.snd (pullback.fst ell.hom p') (endpointVertex A.obj b)) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback (pullback.fst ell.hom p') (endpointVertex A.obj b)).flip
        have _ : SSet.Quasicategory (pullback (endpointVertex A.obj b) p_A) :=
          quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p_A)
        have _ : SSet.Quasicategory (pullback (endpointVertex A.obj b) (pullback.fst ell.hom p')) :=
          quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) (pullback.fst ell.hom p'))
        have _ : SSet.Quasicategory (pullback p_A (endpointVertex A.obj b)) :=
          quasicategory_of_leftFibration (pullback.snd p_A (endpointVertex A.obj b))
        have _ : SSet.Quasicategory (pullback (pullback.fst ell.hom p') (endpointVertex A.obj b)) :=
          quasicategory_of_leftFibration (pullback.snd (pullback.fst ell.hom p') (endpointVertex A.obj b))
        let e₁ : (⟨pullback p_A (endpointVertex A.obj b), inferInstance⟩ : SSet.QCat.{u}) ≅
            ⟨pullback (endpointVertex A.obj b) p_A, inferInstance⟩ :=
          { hom := ObjectProperty.homMk (pullbackSymmetry p_A (endpointVertex A.obj b)).hom
            inv := ObjectProperty.homMk (pullbackSymmetry p_A (endpointVertex A.obj b)).inv
            hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory (pullbackSymmetry _ _).hom_inv_id
            inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory (pullbackSymmetry _ _).inv_hom_id }
        let e₂ : (⟨pullback (endpointVertex A.obj b) (pullback.fst ell.hom p'), inferInstance⟩ : SSet.QCat.{u}) ≅
            ⟨pullback (pullback.fst ell.hom p') (endpointVertex A.obj b), inferInstance⟩ :=
          { hom := ObjectProperty.homMk (pullbackSymmetry (endpointVertex A.obj b) (pullback.fst ell.hom p')).hom
            inv := ObjectProperty.homMk (pullbackSymmetry (endpointVertex A.obj b) (pullback.fst ell.hom p')).inv
            hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory (pullbackSymmetry _ _).hom_inv_id
            inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory (pullbackSymmetry _ _).inv_hom_id }
        have hcomp :
            e₁.hom ≫
              (ObjectProperty.homMk
                (pullback.lift (pullback.fst (endpointVertex A.obj b) p_A)
                  (pullback.snd (endpointVertex A.obj b) p_A ≫ c')
                  (by rw [Category.assoc, hc'_p, pullback.condition])) :
                (⟨pullback (endpointVertex A.obj b) p_A, inferInstance⟩ : SSet.QCat.{u}) ⟶
                  ⟨pullback (endpointVertex A.obj b) (pullback.fst ell.hom p'), inferInstance⟩) ≫
              e₂.hom =
            (ObjectProperty.homMk
              (pullback.lift (pullback.fst p_A (endpointVertex A.obj b) ≫ c')
                (pullback.snd p_A (endpointVertex A.obj b))
                (by rw [Category.assoc, hc'_p, pullback.condition])) :
              (⟨pullback p_A (endpointVertex A.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
                ⟨pullback (pullback.fst ell.hom p') (endpointVertex A.obj b), inferInstance⟩) := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext <;> simp [e₁, e₂]
        dsimp only
        rw [← hcomp]
        exact (isBicategoricalEquivalence_of_iso_local e₁).comp
          ((hc'_fib b).comp (isBicategoricalEquivalence_of_iso_local e₂)))
  have hjLoc : MappingQuasicategoryLocalizationProperty W_A
      (ObjectProperty.homMk j : (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) := by
    have hj_fac :
        (ObjectProperty.homMk c' :
          (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) ≫
        (ObjectProperty.homMk (pullback.snd ell.hom p') :
          (⟨pullback ell.hom p', inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) =
        (ObjectProperty.homMk j : (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact pullback.lift_snd p_A j hjp.symm
    rw [← hj_fac]
    have hj_inverts : InvertsMarkedEdges W_A
        ((ObjectProperty.homMk c' : (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) ≫
          (ObjectProperty.homMk (pullback.snd ell.hom p') :
            (⟨pullback ell.hom p', inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩)).hom := fun e he ↦
      edgeIsEquivalence_of_edge_eq_local
        ((SSet.Edge.mk' (c'.app (op ⦋1⦌) e)).map (pullback.snd ell.hom p'))
        ((SSet.Edge.mk' e).map (c' ≫ pullback.snd ell.hom p'))
        rfl (hPbLoc.inverts (c'.app (op ⦋1⦌) e) (by
        change W.marked ((c' ≫ pullback.fst ell.hom p').app (op ⦋1⦌) e)
        rw [hc'_p]; exact he))
    refine ⟨hj_inverts, fun Q ↦ ?_⟩
    have _ : SSet.Quasicategory Q.obj := Q.property
    obtain ⟨locPb⟩ := hPbLoc.universal Q
    refine ⟨{
      sourceQuasicategory := locPb.sourceQuasicategory
      targetQuasicategory := relativeInternalHom_quasicategory_of_quasicategory W_A
      comparison := locPb.comparison ≫
        relativeInternalHomPrecompOfMarking (WX := W_A) (WY := W_pb) c' (fun e he ↦ by
          change W.marked ((c' ≫ pullback.fst ell.hom p').app (op ⦋1⦌) e)
          rw [hc'_p]; exact he) Q
      comparison_comp_inclusion := by
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
          locPb.comparison_comp_inclusion, internalHomPrecomp_comp]
        rfl
      isEquivalence := locPb.isEquivalence.comp (hc'_W Q) }⟩
  -- Step 2: Show `overLMappingSpacePrecomp u hu_proj r` is a bicategorical equivalence for `r = p_L, p'`.
  have hPre_of_left : ∀ (F : SSet.QCat.{u}) (r : F ⟶ L) [LeftFibration r.hom],
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_local
      have : LeftFibration ((ihom E').map r.hom) := DirectRoofFiberClosure.leftFibration_ihom_map E' r.hom
      have : LeftFibration ((ihom E_L).map r.hom) := DirectRoofFiberClosure.leftFibration_ihom_map E_L r.hom
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E').obj L.obj) (ihomVertex p')) ((ihom E').map r.hom)) :=
        (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration ((ihom E').map r.hom))).innerFibration
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex ((ihom E_L).obj L.obj) (ihomVertex p_L)) ((ihom E_L).map r.hom)) :=
        (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration ((ihom E_L).map r.hom))).innerFibration
      have : SSet.Quasicategory (overLMappingSpace p' r.hom) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E').obj L.obj) (ihomVertex p')) ((ihom E').map r.hom))
      have : SSet.Quasicategory (overLMappingSpace p_L r.hom) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex ((ihom E_L).obj L.obj) (ihomVertex p_L)) ((ihom E_L).map r.hom))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp u hu_proj r.hom) :
          (⟨overLMappingSpace p' r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p_L r.hom, inferInstance⟩) := by
    intro F r hr
    have hq_proj : q ≫ p_L = p_A ≫ ell.hom :=
      UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p_A ≫ ell.hom)
    have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_local
    have _ : LeftFibration ((ihom E').map r.hom) := DirectRoofFiberClosure.leftFibration_ihom_map E' r.hom
    have _ : LeftFibration ((ihom E_L).map r.hom) := DirectRoofFiberClosure.leftFibration_ihom_map E_L r.hom
    have _ : LeftFibration ((ihom E_A).map r.hom) := DirectRoofFiberClosure.leftFibration_ihom_map E_A r.hom
    have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E').obj L.obj) (ihomVertex p')) ((ihom E').map r.hom)) :=
      (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration ((ihom E').map r.hom))).innerFibration
    have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E_L).obj L.obj) (ihomVertex p_L)) ((ihom E_L).map r.hom)) :=
      (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration ((ihom E_L).map r.hom))).innerFibration
    have _ : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom E_A).obj L.obj) (ihomVertex (p_A ≫ ell.hom))) ((ihom E_A).map r.hom)) :=
      (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration ((ihom E_A).map r.hom))).innerFibration
    have _ : SSet.Quasicategory (overLMappingSpace p' r.hom) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E').obj L.obj) (ihomVertex p')) ((ihom E').map r.hom))
    have _ : SSet.Quasicategory (overLMappingSpace p_L r.hom) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E_L).obj L.obj) (ihomVertex p_L)) ((ihom E_L).map r.hom))
    have _ : SSet.Quasicategory (overLMappingSpace (p_A ≫ ell.hom) r.hom) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex ((ihom E_A).obj L.obj) (ihomVertex (p_A ≫ ell.hom))) ((ihom E_A).map r.hom))
    have hq_rlp := overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne q hq_proj
      (UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne (p_A ≫ ell.hom)) r.hom
    have hq_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp q hq_proj r.hom) :
          (⟨overLMappingSpace p_L r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (p_A ≫ ell.hom) r.hom, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _ hq_rlp
    have hj_eq := overLMappingSpacePrecomp_isBicategoricalEquivalence_of_mappingLocalization
      (L := L) (E_A := ⟨E_A, inferInstance⟩) (E' := ⟨E', inferInstance⟩) (F := F)
      (pA_L := p_A ≫ ell.hom) (p' := p') W_A (ObjectProperty.homMk j) hjp hjLoc r
      (qcatIsofibration_of_leftFibration r.hom)
      ⟨qcatIsofibration_of_leftFibration ((ihom E').map r.hom),
        qcatIsofibration_of_leftFibration ((ihom E_A).map r.hom)⟩
      (fun e he ↦ edgeIsEquivalence_of_leftFibration_map r.hom e he)
    have hcomp :
        (ObjectProperty.homMk (overLMappingSpacePrecomp u hu_proj r.hom) :
          (⟨overLMappingSpace p' r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p_L r.hom, inferInstance⟩) ≫
        (ObjectProperty.homMk (overLMappingSpacePrecomp q hq_proj r.hom) :
          (⟨overLMappingSpace p_L r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (p_A ≫ ell.hom) r.hom, inferInstance⟩) =
        (ObjectProperty.homMk (overLMappingSpacePrecomp j hjp r.hom) :
          (⟨overLMappingSpace p' r.hom, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (p_A ≫ ell.hom) r.hom, inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply pullback.hom_ext
      · simp [overLMappingSpacePrecomp]
      · change (overLMappingSpacePrecomp u hu_proj r.hom ≫ overLMappingSpacePrecomp q hq_proj r.hom) ≫
            pullback.snd _ _ =
          overLMappingSpacePrecomp j hjp r.hom ≫ pullback.snd _ _
        simp only [overLMappingSpacePrecomp, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
        rw [internalHomPrecomp_comp, hu_comp]
    exact IsBicategoricalEquivalence.of_comp_right hq_eq (by rw [hcomp]; exact hj_eq)
  -- Step 3: Conclude `IsBicategoricalEquivalence u` by over-`L` Yoneda, then apply descent bridge!
  have _ : LeftFibration ((ihom E_L).map p_L) := DirectRoofFiberClosure.leftFibration_ihom_map E_L p_L
  have _ : LeftFibration ((ihom E').map p_L) := DirectRoofFiberClosure.leftFibration_ihom_map E' p_L
  have _ : LeftFibration ((ihom E_L).map p') := DirectRoofFiberClosure.leftFibration_ihom_map E_L p'
  have _ : LeftFibration ((ihom E').map p') := DirectRoofFiberClosure.leftFibration_ihom_map E' p'
  have hu_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk u : (⟨E_L, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) :=
    isBicategoricalEquivalence_of_overLMappingSpacePrecomp (L := L)
      (E₁ := ⟨E_L, inferInstance⟩) (E₂ := ⟨E', inferInstance⟩)
      p_L p' (ObjectProperty.homMk u) hu_proj
      ⟨qcatIsofibration_of_leftFibration ((ihom E_L).map p_L),
        qcatIsofibration_of_leftFibration ((ihom E').map p_L)⟩
      ⟨qcatIsofibration_of_leftFibration ((ihom E_L).map p'),
        qcatIsofibration_of_leftFibration ((ihom E').map p')⟩
      (@hPre_of_left ⟨E_L, inferInstance⟩ (ObjectProperty.homMk p_L) ‹LeftFibration p_L›)
      (@hPre_of_left ⟨E', inferInstance⟩ (ObjectProperty.homMk p') ‹LeftFibration p'›)
  exact leftFibration_descent_comparison_isBicategoricalEquivalence_of_overL_equiv
    ell p_A p' j hjp u hu_comp hu_proj hu_eq hc'_eq

end OverLModelDescent

section MergedSec42

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial
open scoped Classical SSet.modelCategoryQuillen
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne


/-! ## Section 4.2: Full 2-Step Realignment of Left Fibrations -/

section FullLeftFibrationRealignment

private lemma isBicategoricalEquivalence_of_iso_s42 {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory _ _
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private lemma stdSimplex_quasicategory_s42 (m : ℕ) : SSet.Quasicategory (Δ[m] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve m).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve m).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma leftFibration_id_s42 (X : SSet.{u}) : LeftFibration (𝟙 X) :=
  ⟨fun _ _ _ _ ↦ inferInstance⟩

private lemma endpointVertex_comp_s42 {X Y : SSet.{u}} (g : X ⟶ Y) (v : X _⦋0⦌) :
    endpointVertex X v ≫ g = endpointVertex Y (g.app (op ⦋0⦌) v) := by
  ext U x
  change g.app U ((SSet.const v).app U x) = (SSet.const (g.app (op ⦋0⦌) v)).app U x
  exact NatTrans.naturality_apply g (SimplexCategory.const U.unop ⦋0⦌ 0).op v

private lemma edgeIsEquivalence_of_kanComplex_s42 {X : SSet.{u}} [SSet.KanComplex X]
    {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  have hLF : LeftFibration (toDeltaZero X) := by
    refine ⟨fun {K L} m hm ↦ ?_⟩
    cases hm with
    | @intro d r _ =>
    constructor
    intro u v _
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (S := X) (n := d) (i := r) u
    exact ⟨⟨{
      l := l
      fac_left := hl.symm
      fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  apply LeftFibration.edgeIsEquivalence_of_map (toDeltaZero X) e
  have hsub0 : ∀ a b : (Δ[0] : SSet.{u}) _⦋0⦌, a = b := fun a b ↦ by
    apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
  have hsub1 : ∀ a b : (Δ[0] : SSet.{u}) _⦋1⦌, a = b := fun a b ↦ by
    apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
  have heq : e.map (toDeltaZero X) =
      SSet.Edge.castEndpoints (hsub0 _ _) (hsub0 _ _)
        (SSet.Edge.id ((toDeltaZero X).app (op ⦋0⦌) x)) := by
    apply SSet.Edge.ext; exact hsub1 _ _
  rw [heq]
  exact EdgeIsEquivalence.castEndpoints (edgeIsEquivalence_id _) _ _

private lemma uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s42
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))) =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ f := by
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)
  have he : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) =
      e.hom ≫ MonoidalClosed.curry' f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv (e.hom ≫ MonoidalClosed.curry' f) =
        (MonoidalClosed.curry' f).app (op ⦋0⦌) (SSet.yonedaEquiv e.hom) :=
      SSet.yonedaEquiv_comp e.hom (MonoidalClosed.curry' f)
    rw [h1]
    rfl
  rw [he, MonoidalClosed.uncurry_natural_left]
  dsimp only [MonoidalClosed.curry']
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
  congr 1

private noncomputable def twoIsoOfKanHomotopy_s42
    {X Y : SSet.QCat.{u}} [SSet.KanComplex Y.obj] {a b : X ⟶ Y}
    (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ Y.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = a.hom)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = b.hom) :
    letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
    a ≅ b := by
  haveI : SSet.Quasicategory Y.obj := Y.property
  haveI : HomotopicalAlgebra.Fibration (Limits.terminal.from Y.obj) :=
    (HomotopicalAlgebra.isFibrant_iff Y.obj).1 inferInstance
  haveI : HomotopicalAlgebra.Fibration ((ihom X.obj).map (Limits.terminal.from Y.obj)) :=
    inferInstance
  have hKanIH : SSet.KanComplex ((ihom X.obj).obj Y.obj) := by
    refine (HomotopicalAlgebra.isFibrant_iff ((ihom X.obj).obj Y.obj)).2 ?_
    have hter : IsTerminal ((ihom X.obj).obj (⊤_ SSet.{u})) :=
      Limits.IsTerminal.ofUniqueHom
        (fun Z ↦ (Limits.isLimitOfPreserves (ihom X.obj) Limits.terminalIsTerminal).lift
          (Limits.Cone.mk Z ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩))
        (fun Z m ↦ (Limits.isLimitOfPreserves (ihom X.obj) Limits.terminalIsTerminal).uniq
          (Limits.Cone.mk Z ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩) m (fun j ↦ j.as.elim))
    have hEq : Limits.terminal.from ((ihom X.obj).obj Y.obj) =
        (ihom X.obj).map (Limits.terminal.from Y.obj) ≫
          (hter.uniqueUpToIso Limits.terminalIsTerminal).hom :=
      Limits.terminalIsTerminal.hom_ext _ _
    rw [hEq]
    exact inferInstance
  let Hswap : X.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj :=
    (β_ X.obj (Δ[1] : SSet.{u})).hom ≫ H
  let H' : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
    MonoidalClosed.curry Hswap
  let e0 :=
    (SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map H'
  have hsrc : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' a.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s42]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0U := ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    have hp2 : (SSet.stdSimplex.δ (1 : Fin 2)).app U p.2 =
        (SSet.const stdSimplex1Vertex0).app U p.1 := by
      apply SSet.stdSimplex.ext; intro t
      change Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 t) = 0
      rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 t)]; rfl
    change H.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2, p.1) = a.hom.app U p.1
    rw [hp2]; exact h0U
  have htgt : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' b.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s42]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1U := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    have hp2 : (SSet.stdSimplex.δ (0 : Fin 2)).app U p.2 =
        (SSet.const stdSimplex1Vertex1).app U p.1 := by
      apply SSet.stdSimplex.ext; intro t
      change Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 t) = 1
      rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 t)]; rfl
    change H.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p.2, p.1) = b.hom.app U p.1
    rw [hp2]; exact h1U
  let e := SSet.Edge.castEndpoints hsrc.symm htgt.symm e0
  have he : EdgeIsEquivalence e :=
    EdgeIsEquivalence.castEndpoints (edgeIsEquivalence_of_kanComplex_s42 e0) hsrc.symm htgt.symm
  exact twoIsoOfInternalHomEquivalenceEdge e he

private lemma isBicategoricalEquivalence_of_kanRetractHomotopy_s42
    {K L : SSet.QCat.{u}} [SSet.KanComplex K.obj] [SSet.KanComplex L.obj]
    (u : K ⟶ L) (r : L ⟶ K) (hur : u ≫ r = 𝟙 K)
    (H : (Δ[1] : SSet.{u}) ⊗ L.obj ⟶ L.obj)
    (hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 L.obj) ≫ H = 𝟙 L.obj)
    (hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 L.obj) ≫ H = (r ≫ u).hom) :
    IsBicategoricalEquivalence u := by
  let _ : Category (K ⟶ K) := SSet.QCat.bicategory.homCategory K K
  let _ : Category (L ⟶ L) := SSet.QCat.bicategory.homCategory L L
  let uIso : (𝟙 K : K ⟶ K) ≅ u ≫ r := eqToIso hur.symm
  let cIso : (r ≫ u : L ⟶ L) ≅ 𝟙 L := (twoIsoOfKanHomotopy_s42 (a := 𝟙 L) (b := r ≫ u) H hH0 hH1).symm
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit uIso cIso, rfl⟩

/-- Any `LeftFibration p : E ⟶ X` (over an arbitrary simplicial set `X`) whose fibers over every
vertex `x : X _⦋0⦌` are contractible (`pullback.fst (endpointVertex X x) p : E_x ⟶ Δ[0]` is a
bicategorical equivalence) has the right lifting property against all monomorphisms. -/
theorem leftFibration_mem_monomorphisms_rlp_of_fiberwise_contractible
    {E X : SSet.{u}} (p : E ⟶ X) [LeftFibration p]
    (hfib : ∀ x : X _⦋0⦌,
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
      have : LeftFibration (pullback.fst (endpointVertex X x) p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex X x) p)
      have : SSet.Quasicategory (pullback (endpointVertex X x) p) :=
        quasicategory_of_leftFibration (pullback.fst (endpointVertex X x) p)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (pullback.fst (endpointVertex X x) p) :
          (⟨pullback (endpointVertex X x) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨Δ[0], inferInstance⟩)) :
    (monomorphisms SSet.{u}).rlp p := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  refine ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩
  have _ : SSet.Quasicategory (Δ[m] : SSet.{u}) := stdSimplex_quasicategory_s42 m
  have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
  have _ : LeftFibration (pullback.fst g p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback g p)
  have _ : SSet.Quasicategory (pullback g p) :=
    quasicategory_of_leftFibration (pullback.fst g p)
  have _ : LeftFibration (𝟙 (Δ[m] : SSet.{u})) := leftFibration_id_s42 (Δ[m] : SSet.{u})
  let ΔmQ : SSet.QCat.{u} := ⟨Δ[m], inferInstance⟩
  have hpb_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (pullback.fst g p) :
        (⟨pullback g p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ΔmQ) := by
    apply isBicategoricalEquivalence_of_leftFibration_fiberwise_sset (B := ΔmQ)
      (pullback.fst g p) (𝟙 (Δ[m] : SSet.{u})) (pullback.fst g p) (Category.comp_id _)
    intro v
    have hvg : endpointVertex (Δ[m] : SSet.{u}) v ≫ g = endpointVertex X (g.app (op ⦋0⦌) v) :=
      endpointVertex_comp_s42 g v
    have _ : LeftFibration (pullback.snd (pullback.fst g p) (endpointVertex (Δ[m] : SSet.{u}) v)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have _ : LeftFibration (pullback.snd (𝟙 (Δ[m] : SSet.{u})) (endpointVertex (Δ[m] : SSet.{u}) v)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have _ : LeftFibration (pullback.fst (endpointVertex X (g.app (op ⦋0⦌) v)) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : SSet.Quasicategory (pullback (pullback.fst g p) (endpointVertex (Δ[m] : SSet.{u}) v)) :=
      quasicategory_of_leftFibration (pullback.snd _ _)
    have _ : SSet.Quasicategory (pullback (𝟙 (Δ[m] : SSet.{u})) (endpointVertex (Δ[m] : SSet.{u}) v)) :=
      quasicategory_of_leftFibration (pullback.snd _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex X (g.app (op ⦋0⦌) v)) p) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    let eL : (⟨pullback (pullback.fst g p) (endpointVertex (Δ[m] : SSet.{u}) v), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨pullback (endpointVertex X (g.app (op ⦋0⦌) v)) p, inferInstance⟩ :=
      { hom := ObjectProperty.homMk
          (pullback.lift
            (pullback.snd (pullback.fst g p) (endpointVertex (Δ[m] : SSet.{u}) v))
            (pullback.fst (pullback.fst g p) (endpointVertex (Δ[m] : SSet.{u}) v) ≫ pullback.snd g p)
            (by rw [← hvg, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
              Category.assoc]))
        inv := ObjectProperty.homMk
          (pullback.lift
            (pullback.lift
              (pullback.fst (endpointVertex X (g.app (op ⦋0⦌) v)) p ≫ endpointVertex (Δ[m] : SSet.{u}) v)
              (pullback.snd (endpointVertex X (g.app (op ⦋0⦌) v)) p)
              (by rw [Category.assoc, hvg, pullback.condition]))
            (pullback.fst (endpointVertex X (g.app (op ⦋0⦌) v)) p)
            (by rw [pullback.lift_fst]))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [pullback.condition]
          · simp
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext <;> simp }
    let eR : (⟨pullback (𝟙 (Δ[m] : SSet.{u})) (endpointVertex (Δ[m] : SSet.{u}) v), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨Δ[0], inferInstance⟩ :=
      { hom := ObjectProperty.homMk
          (pullback.snd (𝟙 (Δ[m] : SSet.{u})) (endpointVertex (Δ[m] : SSet.{u}) v))
        inv := ObjectProperty.homMk
          (pullback.lift (endpointVertex (Δ[m] : SSet.{u}) v) (𝟙 (Δ[0] : SSet.{u})) (by simp))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext
          · simp [← pullback.condition]
          · simp
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          simp }
    have hcomm :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (pullback.fst g p) (endpointVertex ΔmQ.obj v) ≫ pullback.fst g p)
            (pullback.snd (pullback.fst g p) (endpointVertex ΔmQ.obj v))
            (by rw [Category.comp_id, pullback.condition])) :
          (⟨pullback (pullback.fst g p) (endpointVertex ΔmQ.obj v), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (𝟙 (Δ[m] : SSet.{u})) (endpointVertex ΔmQ.obj v), inferInstance⟩) ≫ eR.hom =
        eL.hom ≫
          (ObjectProperty.homMk (pullback.fst (endpointVertex X (g.app (op ⦋0⦌) v)) p) :
            (⟨pullback (endpointVertex X (g.app (op ⦋0⦌) v)) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨Δ[0], inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      dsimp only [eL, eR]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
    exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_iso_s42 eR)
      (by rw [hcomm]; exact (isBicategoricalEquivalence_of_iso_s42 eL).comp (hfib (g.app (op ⦋0⦌) v)))
  let pbFstQ : (⟨pullback g p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ΔmQ :=
    ObjectProperty.homMk (pullback.fst g p)
  have _ : LeftFibration pbFstQ.hom := ‹LeftFibration (pullback.fst g p)›
  have hrlp : (monomorphisms SSet.{u}).rlp (pullback.fst g p) :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence pbFstQ hpb_eq
  have : HasLiftingProperty (SSet.boundary.{u} m).ι (pullback.fst g p) :=
    hrlp _ (monomorphisms.infer_property _)
  let topMap : (SSet.boundary.{u} m : SSet.{u}) ⟶ pullback g p :=
    pullback.lift (SSet.boundary.{u} m).ι f sq.w.symm
  have hsq : CommSq topMap (SSet.boundary.{u} m).ι (pullback.fst g p) (𝟙 (Δ[m] : SSet.{u})) :=
    ⟨by simp [topMap]⟩
  exact
    { l := hsq.lift ≫ pullback.snd g p
      fac_left := by rw [← Category.assoc, hsq.fac_left]; simp [topMap]
      fac_right := by rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsq.fac_right,
        Category.id_comp] }

/-- **Over-base fiberwise equivalence criterion for `monomorphisms.rlp`**:
if `p : E ⟶ A` and `q : F ⟶ A` are `LeftFibration`s, `v : E ⟶ F` is a `LeftFibration` with
`v ≫ q = p`, and `v` induces a bicategorical equivalence on every fiber over `a : A _⦋0⦌`,
then `(monomorphisms SSet.{u}).rlp v`. -/
theorem leftFibration_mem_monomorphisms_rlp_of_over_base_fiberwise_equiv
    {A E F : SSet.{u}} (p : E ⟶ A) (q : F ⟶ A) [LeftFibration p] [LeftFibration q]
    (v : E ⟶ F) [LeftFibration v] (hvp : v ≫ q = p)
    (hfib : ∀ a : A _⦋0⦌,
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
      have : LeftFibration (pullback.fst (endpointVertex A a) p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex A a) q) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (pullback (endpointVertex A a) p) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      have : SSet.Quasicategory (pullback (endpointVertex A a) q) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A a) p)
            (pullback.snd (endpointVertex A a) p ≫ v)
            (by rw [Category.assoc, hvp, pullback.condition])) :
          (⟨pullback (endpointVertex A a) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A a) q, inferInstance⟩)) :
    (monomorphisms SSet.{u}).rlp v := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  refine ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩
  let b : (Δ[m] : SSet.{u}) ⟶ A := g ≫ q
  have _ : SSet.Quasicategory (Δ[m] : SSet.{u}) := stdSimplex_quasicategory_s42 m
  have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
  have _ : LeftFibration (pullback.fst b p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback b p)
  have _ : LeftFibration (pullback.fst b q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback b q)
  have _ : SSet.Quasicategory (pullback b p) :=
    quasicategory_of_leftFibration (pullback.fst b p)
  have _ : SSet.Quasicategory (pullback b q) :=
    quasicategory_of_leftFibration (pullback.fst b q)
  let ΔmQ : SSet.QCat.{u} := ⟨Δ[m], inferInstance⟩
  let vb : pullback b p ⟶ pullback b q :=
    pullback.lift (pullback.fst b p) (pullback.snd b p ≫ v)
      (by rw [Category.assoc, hvp, pullback.condition])
  have hvb_pb : IsPullback vb (pullback.snd b p) (pullback.snd b q) v := by
    refine IsPullback.of_right ?_ (by simp [vb]) (IsPullback.of_hasPullback b q)
    simpa only [vb, pullback.lift_fst, hvp] using IsPullback.of_hasPullback b p
  have _ : LeftFibration vb := leftFibration_of_isPullback hvb_pb
  have hvb_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk vb :
        (⟨pullback b p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback b q, inferInstance⟩) := by
    apply isBicategoricalEquivalence_of_leftFibration_fiberwise_sset (B := ΔmQ)
      (pullback.fst b p) (pullback.fst b q) vb (by simp [vb])
    intro u
    have hub : endpointVertex (Δ[m] : SSet.{u}) u ≫ b = endpointVertex A (b.app (op ⦋0⦌) u) :=
      endpointVertex_comp_s42 b u
    have _ : LeftFibration (pullback.snd (pullback.fst b p) (endpointVertex (Δ[m] : SSet.{u}) u)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have _ : LeftFibration (pullback.snd (pullback.fst b q) (endpointVertex (Δ[m] : SSet.{u}) u)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have _ : LeftFibration (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : LeftFibration (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) q) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : SSet.Quasicategory (pullback (pullback.fst b p) (endpointVertex (Δ[m] : SSet.{u}) u)) :=
      quasicategory_of_leftFibration (pullback.snd _ _)
    have _ : SSet.Quasicategory (pullback (pullback.fst b q) (endpointVertex (Δ[m] : SSet.{u}) u)) :=
      quasicategory_of_leftFibration (pullback.snd _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex A (b.app (op ⦋0⦌) u)) p) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex A (b.app (op ⦋0⦌) u)) q) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    let eE : (⟨pullback (pullback.fst b p) (endpointVertex (Δ[m] : SSet.{u}) u), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨pullback (endpointVertex A (b.app (op ⦋0⦌) u)) p, inferInstance⟩ :=
      { hom := ObjectProperty.homMk
          (pullback.lift
            (pullback.snd (pullback.fst b p) (endpointVertex (Δ[m] : SSet.{u}) u))
            (pullback.fst (pullback.fst b p) (endpointVertex (Δ[m] : SSet.{u}) u) ≫ pullback.snd b p)
            (by rw [← hub, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
              Category.assoc]))
        inv := ObjectProperty.homMk
          (pullback.lift
            (pullback.lift
              (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) p ≫ endpointVertex (Δ[m] : SSet.{u}) u)
              (pullback.snd (endpointVertex A (b.app (op ⦋0⦌) u)) p)
              (by rw [Category.assoc, hub, pullback.condition]))
            (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) p)
            (by rw [pullback.lift_fst]))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [pullback.condition]
          · simp
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext <;> simp }
    let eF : (⟨pullback (pullback.fst b q) (endpointVertex (Δ[m] : SSet.{u}) u), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨pullback (endpointVertex A (b.app (op ⦋0⦌) u)) q, inferInstance⟩ :=
      { hom := ObjectProperty.homMk
          (pullback.lift
            (pullback.snd (pullback.fst b q) (endpointVertex (Δ[m] : SSet.{u}) u))
            (pullback.fst (pullback.fst b q) (endpointVertex (Δ[m] : SSet.{u}) u) ≫ pullback.snd b q)
            (by rw [← hub, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
              Category.assoc]))
        inv := ObjectProperty.homMk
          (pullback.lift
            (pullback.lift
              (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) q ≫ endpointVertex (Δ[m] : SSet.{u}) u)
              (pullback.snd (endpointVertex A (b.app (op ⦋0⦌) u)) q)
              (by rw [Category.assoc, hub, pullback.condition]))
            (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) q)
            (by rw [pullback.lift_fst]))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [pullback.condition]
          · simp
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply pullback.hom_ext <;> simp }
    have hcomm :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (pullback.fst b p) (endpointVertex ΔmQ.obj u) ≫ vb)
            (pullback.snd (pullback.fst b p) (endpointVertex ΔmQ.obj u))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback (pullback.fst b p) (endpointVertex ΔmQ.obj u), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (pullback.fst b q) (endpointVertex ΔmQ.obj u), inferInstance⟩) ≫ eF.hom =
        eE.hom ≫
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst (endpointVertex A (b.app (op ⦋0⦌) u)) p)
              (pullback.snd (endpointVertex A (b.app (op ⦋0⦌) u)) p ≫ v)
              (by rw [Category.assoc, hvp, pullback.condition])) :
            (⟨pullback (endpointVertex A (b.app (op ⦋0⦌) u)) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback (endpointVertex A (b.app (op ⦋0⦌) u)) q, inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply pullback.hom_ext
      · change (pullback.lift _ _ _ ≫ eF.hom.hom) ≫ pullback.fst _ _ =
          (eE.hom.hom ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
        dsimp only [eE, eF, ObjectProperty.homMk]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
        rfl
      · change (pullback.lift _ _ _ ≫ eF.hom.hom) ≫ pullback.snd _ _ =
          (eE.hom.hom ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
        dsimp only [eE, eF, vb, ObjectProperty.homMk]
        simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
        rfl
    exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_iso_s42 eF)
      (by rw [hcomm]; exact (isBicategoricalEquivalence_of_iso_s42 eE).comp (hfib (b.app (op ⦋0⦌) u)))
  let vbQ : (⟨pullback b p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback b q, inferInstance⟩ :=
    ObjectProperty.homMk vb
  have _ : LeftFibration vbQ.hom := ‹LeftFibration vb›
  have hrlp : (monomorphisms SSet.{u}).rlp vb :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence vbQ hvb_eq
  have : HasLiftingProperty (SSet.boundary.{u} m).ι vb :=
    hrlp _ (monomorphisms.infer_property _)
  let topMap : (SSet.boundary.{u} m : SSet.{u}) ⟶ pullback b p :=
    pullback.lift (SSet.boundary.{u} m).ι f (by
      dsimp only [b]
      rw [← Category.assoc, ← sq.w, Category.assoc, hvp])
  let botMap : (Δ[m] : SSet.{u}) ⟶ pullback b q :=
    pullback.lift (𝟙 (Δ[m] : SSet.{u})) g (by simp [b])
  have hsq : CommSq topMap (SSet.boundary.{u} m).ι vb botMap :=
    ⟨by apply pullback.hom_ext <;> simp [topMap, botMap, vb, sq.w]⟩
  exact
    { l := hsq.lift ≫ pullback.snd b p
      fac_left := by rw [← Category.assoc, hsq.fac_left]; simp [topMap]
      fac_right := by
        have h1 := congrArg (· ≫ pullback.snd b q) hsq.fac_right
        rw [Category.assoc] at h1
        change hsq.lift ≫ (vb ≫ pullback.snd b q) = botMap ≫ pullback.snd b q at h1
        dsimp only [vb, botMap] at h1
        rw [pullback.lift_snd, pullback.lift_snd] at h1
        simpa only [Category.assoc] using h1 }

/-- `realignPullbackIso.inv` commutes with the projections to `A`. -/
lemma realignPullbackIso_inv_comp_fst {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) (v : E ⟶ pullback i q) :
    (realignPullbackIso i q v).inv ≫ pullback.fst i (realignProj i q v ≫ q) =
      v ≫ pullback.fst i q := by
  dsimp only [realignPullbackIso]
  exact pullback.lift_fst _ _ _

/-- `realignPullbackIso.hom` commutes with the projections to `A`. -/
lemma realignPullbackIso_hom_comp_fst {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) (v : E ⟶ pullback i q) :
    (realignPullbackIso i q v).hom ≫ v ≫ pullback.fst i q =
      pullback.fst i (realignProj i q v ≫ q) := by
  rw [← realignPullbackIso_inv_comp_fst i q v, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private lemma realignSubcomplexToPullback_app_fst_spec {A B F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) {U V : SimplexCategoryᵒᵖ} (σ : F.obj U) (y : (SSet.stdSimplex.obj U.unop).obj V)
    (hy : y ∈ (realignSubcomplex i q σ).obj V) :
    i.app V ((pullback.fst i q).app V ((realignSubcomplexToPullback i q σ).app V ⟨y, hy⟩)) =
      q.app V (F.map (SSet.stdSimplex.objEquiv y).op σ) := by
  have h1_mor : realignSubcomplexToPullback i q σ ≫ pullback.fst i q = realignSubcomplexToA i q σ :=
    pullback.lift_fst _ _ _
  have h1 : (pullback.fst i q).app V ((realignSubcomplexToPullback i q σ).app V ⟨y, hy⟩) = hy.choose :=
    congrFun (congrArg (fun t ↦ t.app V) h1_mor) ⟨y, hy⟩
  rw [h1]
  exact hy.choose_spec

/-- When `u : E ⟶ pullback i q` is a monomorphism, the realignment projection
`realignProj i q u : realignObj i q u ⟶ F` is also a monomorphism. -/
instance realignProj_mono {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) (u : E ⟶ pullback i q) [Mono u] :
    Mono (realignProj i q u) := by
  have : ∀ U, Mono ((realignProj i q u).app U) := fun U ↦ (CategoryTheory.mono_iff_injective _).2 fun r₁ r₂ h ↦ by
    have hσ : r₁.σ = r₂.σ := h
    apply RealignSimplex.ext hσ
    intro V y hy₁ hy₂
    have hMono : Function.Injective (u.app V) :=
      (CategoryTheory.mono_iff_injective (u.app V)).1 inferInstance
    apply hMono
    have h1 := congrFun (congrArg (fun t ↦ t.app V) r₁.hs) ⟨y, hy₁⟩
    have h2 := congrFun (congrArg (fun t ↦ t.app V) r₂.hs) ⟨y, hy₂⟩
    change (r₁.s ≫ u).app V ⟨y, hy₁⟩ = (r₂.s ≫ u).app V ⟨y, hy₂⟩
    rw [h1, h2]
    suffices SSet.yonedaEquiv.symm ((realignSubcomplexToPullback i q r₁.σ).app V ⟨y, hy₁⟩) =
        SSet.yonedaEquiv.symm ((realignSubcomplexToPullback i q r₂.σ).app V ⟨y, hy₂⟩) by
      exact SSet.yonedaEquiv.symm.injective this
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hfst : Function.Injective (i.app V) :=
        (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
      apply hfst
      rw [realignSubcomplexToPullback_app_fst_spec, realignSubcomplexToPullback_app_fst_spec, hσ]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (realignSubcomplexToPullback i q r₁.σ ≫ pullback.snd i q).app V ⟨y, hy₁⟩ =
        (realignSubcomplexToPullback i q r₂.σ ≫ pullback.snd i q).app V ⟨y, hy₂⟩
      dsimp only [realignSubcomplexToPullback]
      rw [pullback.lift_snd, pullback.lift_snd]
      change (SSet.yonedaEquiv.symm r₁.σ).app V y = (SSet.yonedaEquiv.symm r₂.σ).app V y
      rw [hσ]
  exact NatTrans.mono_of_mono_app (realignProj i q u)

/-- **Strong deformation retract realignment for `LeftFibration`**:
given `[Mono i]` (`i : A ⟶ B`), `[LeftFibration q]` (`q : F ⟶ B`), and a rel-`E` vertical
strong deformation retract `(u, r, H)` of `pullback i q` onto `E` (`u ≫ r = 𝟙 E`, `H|_{0} = 𝟙`,
`H|_{1} = r ≫ u`, `H` constant on `E` and vertical over `A`), the realigned projection
`realignProj i q u ≫ q : realignObj i q u ⟶ B` is a `LeftFibration`. -/
theorem leftFibration_realignProj_comp_of_strongDeformationRetract
    {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (q : F ⟶ B) [LeftFibration q]
    (u : E ⟶ pullback i q) (r : pullback i q ⟶ E)
    (hur : u ≫ r = 𝟙 E)
    (hr_proj : r ≫ u ≫ pullback.fst i q = pullback.fst i q)
    (H : (Δ[1] : SSet.{u}) ⊗ pullback i q ⟶ pullback i q)
    (hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback i q)) ≫ H =
      𝟙 (pullback i q))
    (hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback i q)) ≫ H =
      r ≫ u)
    (hHrel : ((Δ[1] : SSet.{u}) ◁ u) ≫ H = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ u)
    (hHproj : H ≫ pullback.fst i q =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback i q) ≫ pullback.fst i q) :
    LeftFibration (realignProj i q u ≫ q) := by
  have _ : Mono u := mono_of_mono_fac hur
  constructor
  intro K L j hj
  rcases hj with @⟨n, k, hk⟩
  refine ⟨fun {α β} sq ↦ ⟨⟨?_⟩⟩⟩
  have : HasLiftingProperty (SSet.horn.{u} (n + 1) k).ι q :=
    LeftFibration.hasLiftingProperty q hk
  have hsq0 : CommSq (α ≫ realignProj i q u) (SSet.horn.{u} (n + 1) k).ι q β :=
    ⟨by rw [Category.assoc]; exact sq.w⟩
  let σ₀ : (Δ[n + 1] : SSet.{u}) ⟶ F := hsq0.lift
  have hσ₀_horn : (SSet.horn.{u} (n + 1) k).ι ≫ σ₀ = α ≫ realignProj i q u := hsq0.fac_left
  have hσ₀_q : σ₀ ≫ q = β := hsq0.fac_right
  let S : (Δ[n + 1] : SSet.{u}).Subcomplex := realignSubcomplex i q (SSet.yonedaEquiv σ₀)
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := SSet.horn.{u} (n + 1) k
  let U : (Δ[n + 1] : SSet.{u}).Subcomplex := S ⊔ Λ
  have hS_inter_Λ : ∀ (V : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj V)
      (x : (Δ[n + 1] : SSet.{u}).obj V) (hxS : x ∈ S.obj V) (hxΛ : x ∈ Λ.obj V),
      (H ≫ pullback.snd i q).app V (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩) =
        σ₀.app V x := by
    intro V t x hxS hxΛ
    let ax : RealignSimplex i q u V := α.app V ⟨x, hxΛ⟩
    have hax_σ : ax.σ = σ₀.app V x := by
      have := congrFun (congrArg (fun φ ↦ φ.app V) hσ₀_horn) ⟨x, hxΛ⟩
      exact this.symm
    have hMem : SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop) ∈ (realignSubcomplex i q ax.σ).obj V := by
      rcases hxS with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [ha, hax_σ]
      have h1 : F.map (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop))).op (σ₀.app V x) =
          σ₀.app V x := by
        rw [Equiv.apply_symm_apply, op_id]
        simp only [CategoryTheory.Functor.map_id]
        rfl
      have h2 : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₀) = σ₀.app V x := by
        have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_rhs => rw [hx']
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      rw [h1, h2]
    let e : E.obj V := ax.s.app V ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMem⟩
    have hue : u.app V e = (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩ := by
      have h1 := congrFun (congrArg (fun φ ↦ φ.app V) ax.hs)
        ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMem⟩
      change (ax.s ≫ u).app V ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMem⟩ = _
      rw [h1]
      suffices SSet.yonedaEquiv.symm ((realignSubcomplexToPullback i q ax.σ).app V
            ⟨SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop), hMem⟩) =
          SSet.yonedaEquiv.symm ((realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩) by
        exact SSet.yonedaEquiv.symm.injective this
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hMono : Function.Injective (i.app V) :=
          (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
        apply hMono
        rw [realignSubcomplexToPullback_app_fst_spec, realignSubcomplexToPullback_app_fst_spec, hax_σ]
        have h1' : F.map (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop))).op (σ₀.app V x) =
            σ₀.app V x := by
          rw [Equiv.apply_symm_apply, op_id]
          simp only [CategoryTheory.Functor.map_id]
          rfl
        have h2' : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₀) = σ₀.app V x := by
          have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
            (Equiv.symm_apply_apply _ _).symm
          conv_rhs => rw [hx']
          rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
        rw [h1', h2']
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change (realignSubcomplexToPullback i q ax.σ ≫ pullback.snd i q).app V _ =
          (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ pullback.snd i q).app V _
        dsimp only [realignSubcomplexToPullback]
        rw [pullback.lift_snd, pullback.lift_snd]
        change (SSet.yonedaEquiv.symm ax.σ).app V (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 V.unop)) =
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ₀)).app V x
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, Equiv.symm_apply_apply]
        simp only [CategoryTheory.Functor.map_id]
        exact hax_σ
    rw [← hue]
    have hrelV := congrFun (congrArg (fun φ ↦ φ.app V) hHrel) (t, e)
    change (pullback.snd i q).app V (H.app V (t, u.app V e)) = σ₀.app V x
    change H.app V (t, u.app V e) = u.app V e at hrelV
    rw [hrelV, hue]
    change (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ pullback.snd i q).app V ⟨x, hxS⟩ =
      σ₀.app V x
    dsimp only [realignSubcomplexToPullback]
    rw [pullback.lift_snd]
    change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ₀)).app V x = σ₀.app V x
    rw [Equiv.symm_apply_apply]
  let leftMap : (Δ[1] : SSet.{u}) ⊗ U.toSSet ⟶ F :=
    { app := fun V ↦ TypeCat.ofHom fun ⟨t, ⟨x, hx⟩⟩ ↦
        if hxS : x ∈ S.obj V then
          (H ≫ pullback.snd i q).app V (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)
        else
          σ₀.app V x
      naturality := fun {V W} γ ↦ by
        ext ⟨t, ⟨x, hx⟩⟩
        change (if hxS' : (Δ[n + 1] : SSet.{u}).map γ x ∈ S.obj W then
            (H ≫ pullback.snd i q).app W
              ((Δ[1] : SSet.{u}).map γ t,
                (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app W ⟨_, hxS'⟩)
          else σ₀.app W ((Δ[n + 1] : SSet.{u}).map γ x)) =
          F.map γ (if hxS : x ∈ S.obj V then
            (H ≫ pullback.snd i q).app V
              (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)
          else σ₀.app V x)
        by_cases hxS : x ∈ S.obj V
        · have hxS' : (Δ[n + 1] : SSet.{u}).map γ x ∈ S.obj W := S.map γ hxS
          simp only [hxS, hxS', ↓reduceDIte]
          let pV : ((Δ[1] : SSet.{u}) ⊗ pullback i q).obj V :=
            (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)
          have hnat := NatTrans.naturality_apply (H ≫ pullback.snd i q) γ pV
          have hnatPb := NatTrans.naturality_apply
            (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)) γ ⟨x, hxS⟩
          exact (congrArg (fun z ↦ (H ≫ pullback.snd i q).app W ((Δ[1] : SSet.{u}).map γ t, z)) hnatPb).trans hnat
        · have hxΛ : x ∈ Λ.obj V := hx.resolve_left hxS
          have hxΛ' : (Δ[n + 1] : SSet.{u}).map γ x ∈ Λ.obj W := Λ.map γ hxΛ
          simp only [hxS, ↓reduceDIte]
          by_cases hxS' : (Δ[n + 1] : SSet.{u}).map γ x ∈ S.obj W
          · simp only [hxS', ↓reduceDIte]
            rw [hS_inter_Λ W ((Δ[1] : SSet.{u}).map γ t) ((Δ[n + 1] : SSet.{u}).map γ x) hxS' hxΛ']
            exact NatTrans.naturality_apply σ₀ γ x
          · simp only [hxS', ↓reduceDIte]
            exact NatTrans.naturality_apply σ₀ γ x }
  let sqPP :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) U.ι
  have hsqPP : leftAnodyneExtensions sqPP.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sqPP deltaOne_mem_leftAnodyneExtensions
  have : HasLiftingProperty sqPP.ι q := leftAnodyneExtensions_hasLiftingProperty hsqPP
  let rightMap : (Δ[0] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ F :=
    CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ σ₀
  have hcompat :
      (((MonoidalCategory.curriedTensor SSet.{u}).map (SSet.stdSimplex.δ (1 : Fin 2))).app U.toSSet) ≫
          leftMap =
        (((MonoidalCategory.curriedTensor SSet.{u}).obj (Δ[0] : SSet.{u})).map U.ι) ≫ rightMap := by
    ext V ⟨t, ⟨x, hx⟩⟩
    change (if hxS : x ∈ S.obj V then
        (H ≫ pullback.snd i q).app V
          ((SSet.stdSimplex.δ (1 : Fin 2)).app V t,
            (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)
      else σ₀.app V x) = σ₀.app V x
    by_cases hxS : x ∈ S.obj V
    · simp only [hxS, ↓reduceDIte]
      have ht0 : (SSet.stdSimplex.δ (1 : Fin 2)).app V t =
          (SSet.const stdSimplex1Vertex0).app V
            ((realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩) := by
        apply SSet.stdSimplex.ext; intro a
        change Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom t a) = 0
        rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom t a)]; rfl
      rw [ht0]
      let pbV := (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩
      have hH0V := congrFun (congrArg (fun φ ↦ φ.app V) hH0) pbV
      have hH0V' : H.app V ((SSet.const stdSimplex1Vertex0).app V pbV, pbV) = pbV := hH0V
      change (pullback.snd i q).app V (H.app V ((SSet.const stdSimplex1Vertex0).app V pbV, pbV)) = σ₀.app V x
      rw [hH0V']
      change (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ pullback.snd i q).app V ⟨x, hxS⟩ =
        σ₀.app V x
      dsimp only [realignSubcomplexToPullback]
      rw [pullback.lift_snd]
      change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ₀)).app V x = σ₀.app V x
      rw [Equiv.symm_apply_apply]
    · simp only [hxS, ↓reduceDIte]
  let topMap : sqPP.pt ⟶ F := sqPP.isPushout.desc leftMap rightMap hcompat
  let botMap : (Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ B :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ β
  have hsqPP_comm : CommSq topMap sqPP.ι q botMap := ⟨by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, sqPP.inl_ι_assoc]
      ext V ⟨t, ⟨x, hx⟩⟩
      change q.app V (if hxS : x ∈ S.obj V then
          (H ≫ pullback.snd i q).app V
            (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)
        else σ₀.app V x) = β.app V x
      by_cases hxS : x ∈ S.obj V
      · simp only [hxS, ↓reduceDIte]
        change (H ≫ pullback.snd i q ≫ q).app V
          (t, (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩) = β.app V x
        rw [← pullback.condition, ← Category.assoc, hHproj, Category.assoc, pullback.condition]
        change (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ pullback.snd i q ≫ q).app V
          ⟨x, hxS⟩ = β.app V x
        dsimp only [realignSubcomplexToPullback]
        rw [pullback.lift_snd_assoc]
        change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ₀) ≫ q).app V x = β.app V x
        rw [Equiv.symm_apply_apply, hσ₀_q]
      · simp only [hxS, ↓reduceDIte]
        exact congrFun (congrArg (fun φ ↦ φ.app V) hσ₀_q) x
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, sqPP.inr_ι_assoc]
      change CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ σ₀ ≫ q =
        (SSet.stdSimplex.δ (1 : Fin 2) ▷ (Δ[n + 1] : SSet.{u})) ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ≫ β
      rw [hσ₀_q, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]⟩
  let K : (Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ F := hsqPP_comm.lift
  have hK_left : ((Δ[1] : SSet.{u}) ◁ U.ι) ≫ K = leftMap := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).obj (Δ[1] : SSet.{u})).map U.ι ≫ K = leftMap
    rw [← sqPP.inl_ι, Category.assoc, hsqPP_comm.fac_left, sqPP.isPushout.inl_desc]
  let σ₁ : (Δ[n + 1] : SSet.{u}) ⟶ F :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[n + 1] : SSet.{u})) ≫ K
  have hσ₁_q : σ₁ ≫ q = β := by
    dsimp only [σ₁]
    rw [Category.assoc, hsqPP_comm.fac_right]
    dsimp only [botMap]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  have hSubEq : realignSubcomplex i q (SSet.yonedaEquiv σ₁) = S := by
    ext V x
    change (∃ a, i.app V a = q.app V (F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₁))) ↔
      (∃ a, i.app V a = q.app V (F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₀)))
    have h1 : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₁) = σ₁.app V x := by
      have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
        (Equiv.symm_apply_apply _ _).symm
      conv_rhs => rw [hx']
      rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
    have h0 : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₀) = σ₀.app V x := by
      have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
        (Equiv.symm_apply_apply _ _).symm
      conv_rhs => rw [hx']
      rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
    rw [h1, h0]
    have hq1 := congrFun (congrArg (fun φ ↦ φ.app V) hσ₁_q) x
    have hq0 := congrFun (congrArg (fun φ ↦ φ.app V) hσ₀_q) x
    change q.app V (σ₁.app V x) = β.app V x at hq1
    change q.app V (σ₀.app V x) = β.app V x at hq0
    rw [hq1, hq0]
  have hσ₁_S : S.ι ≫ σ₁ =
      realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ r ≫ u ≫ pullback.snd i q := by
    ext V ⟨x, hxS⟩
    have hxU : x ∈ U.obj V := Or.inl hxS
    have hK_U := congrFun (congrArg (fun φ ↦ φ.app V) hK_left)
      ((SSet.const stdSimplex1Vertex1).app V x, ⟨x, hxU⟩)
    change K.app V ((SSet.const stdSimplex1Vertex1).app V x, x) =
      (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ r ≫ u ≫ pullback.snd i q).app V ⟨x, hxS⟩
    change K.app V ((SSet.const stdSimplex1Vertex1).app V x, x) =
      leftMap.app V ((SSet.const stdSimplex1Vertex1).app V x, ⟨x, hxU⟩) at hK_U
    rw [hK_U]
    change (if hxS' : x ∈ S.obj V then
        (H ≫ pullback.snd i q).app V
          ((SSet.const stdSimplex1Vertex1).app V x,
            (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS'⟩)
      else σ₀.app V x) = _
    simp only [hxS, ↓reduceDIte]
    let pbV := (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩
    have hH1V : H.app V ((SSet.const stdSimplex1Vertex1).app V pbV, pbV) = (r ≫ u).app V pbV :=
      congrFun (congrArg (fun φ ↦ φ.app V) hH1) pbV
    change (pullback.snd i q).app V (H.app V ((SSet.const stdSimplex1Vertex1).app V x, pbV)) = _
    have hcEq : (SSet.const stdSimplex1Vertex1).app V x =
        (SSet.const stdSimplex1Vertex1).app V pbV := rfl
    rw [hcEq, hH1V]
    rfl
  let s₁ : (realignSubcomplex i q (SSet.yonedaEquiv σ₁)).toSSet ⟶ E :=
    (SSet.Subcomplex.homOfLE hSubEq.le) ≫
      realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀) ≫ r
  have hs₁ : s₁ ≫ u = realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₁) := by
    apply pullback.hom_ext
    · dsimp only [s₁, realignSubcomplexToPullback]
      rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst, hr_proj]
      ext V ⟨x, hx⟩
      have hMono : Function.Injective (i.app V) :=
        (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
      apply hMono
      have hxS : x ∈ S.obj V := hSubEq.le V hx
      change i.app V ((pullback.fst i q).app V ((realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS⟩)) =
        i.app V ((realignSubcomplexToA i q (SSet.yonedaEquiv σ₁)).app V ⟨x, hx⟩)
      rw [realignSubcomplexToPullback_app_fst_spec]
      have hc2 : i.app V ((realignSubcomplexToA i q (SSet.yonedaEquiv σ₁)).app V ⟨x, hx⟩) =
          q.app V (F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₁)) := hx.choose_spec
      rw [hc2]
      have h1 : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₁) = σ₁.app V x := by
        have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_rhs => rw [hx']
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      have h0 : F.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv σ₀) = σ₀.app V x := by
        have hx' : x = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_rhs => rw [hx']
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      rw [h1, h0]
      have hq1 := congrFun (congrArg (fun φ ↦ φ.app V) hσ₁_q) x
      have hq0 := congrFun (congrArg (fun φ ↦ φ.app V) hσ₀_q) x
      change q.app V (σ₁.app V x) = β.app V x at hq1
      change q.app V (σ₀.app V x) = β.app V x at hq0
      rw [hq1, hq0]
    · dsimp only [s₁]
      rw [Category.assoc, Category.assoc, Category.assoc, ← hσ₁_S]
      change (SSet.Subcomplex.homOfLE hSubEq.le) ≫ S.ι ≫ σ₁ =
        realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₁) ≫ pullback.snd i q
      dsimp only [realignSubcomplexToPullback]
      rw [pullback.lift_snd, Equiv.symm_apply_apply, ← Category.assoc]
      rfl
  let r₁ : RealignSimplex i q u (op ⦋n + 1⦌) :=
    { σ := SSet.yonedaEquiv σ₁
      s := s₁
      hs := hs₁ }
  let σ1_lift : (Δ[n + 1] : SSet.{u}) ⟶ realignObj i q u := SSet.yonedaEquiv.symm r₁
  have hσ1_lift_proj : σ1_lift ≫ realignProj i q u = σ₁ := by
    apply SSet.yonedaEquiv.injective
    change (realignProj i q u).app (op ⦋n + 1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm r₁)) =
      SSet.yonedaEquiv σ₁
    rw [Equiv.apply_symm_apply]
    rfl
  have hσ₁_horn : Λ.ι ≫ σ₁ = α ≫ realignProj i q u := by
    rw [← hσ₀_horn]
    ext V ⟨x, hxΛ⟩
    have hxU : x ∈ U.obj V := Or.inr hxΛ
    have hK_U := congrFun (congrArg (fun φ ↦ φ.app V) hK_left)
      ((SSet.const stdSimplex1Vertex1).app V x, ⟨x, hxU⟩)
    change K.app V ((SSet.const stdSimplex1Vertex1).app V x, x) = σ₀.app V x
    change K.app V ((SSet.const stdSimplex1Vertex1).app V x, x) =
      leftMap.app V ((SSet.const stdSimplex1Vertex1).app V x, ⟨x, hxU⟩) at hK_U
    rw [hK_U]
    change (if hxS' : x ∈ S.obj V then
        (H ≫ pullback.snd i q).app V
          ((SSet.const stdSimplex1Vertex1).app V x,
            (realignSubcomplexToPullback i q (SSet.yonedaEquiv σ₀)).app V ⟨x, hxS'⟩)
      else σ₀.app V x) = σ₀.app V x
    by_cases hxS : x ∈ S.obj V
    · simp only [hxS, ↓reduceDIte]
      exact hS_inter_Λ V ((SSet.const stdSimplex1Vertex1).app V x) x hxS hxΛ
    · simp only [hxS, ↓reduceDIte]
  exact
    { l := σ1_lift
      fac_left := by
        rw [← cancel_mono (realignProj i q u), Category.assoc, hσ1_lift_proj]
        exact hσ₁_horn
      fac_right := by
        rw [← Category.assoc, hσ1_lift_proj]
        exact hσ₁_q }

/-- **Full 2-step realignment of `LeftFibration`s along any monomorphism `i : A ⟶ B`**:
given `[Mono i]`, `LeftFibration p : E ⟶ A`, `LeftFibration q : F ⟶ B`, and a map
`c : E ⟶ pullback i q` over `A` that induces a bicategorical equivalence on every fiber over
`a : A _⦋0⦌`, there exists a `LeftFibration q' : F' ⟶ B` together with a strict isomorphism
`pullback i q' ≅ E` over `A`. -/
theorem leftFibration_realign_of_fiberwise_equiv
    {A B E F : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : E ⟶ A) [LeftFibration p]
    (q : F ⟶ B) [LeftFibration q]
    (c : E ⟶ pullback i q) (hcp : c ≫ pullback.fst i q = p)
    (hfib : ∀ a : A _⦋0⦌,
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
      have : LeftFibration (pullback.fst i q) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback i q)
      have : LeftFibration (pullback.fst (endpointVertex A a) p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex A a) (pullback.fst i q)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (pullback (endpointVertex A a) p) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      have : SSet.Quasicategory (pullback (endpointVertex A a) (pullback.fst i q)) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A a) p)
            (pullback.snd (endpointVertex A a) p ≫ c)
            (by rw [Category.assoc, hcp, pullback.condition])) :
          (⟨pullback (endpointVertex A a) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A a) (pullback.fst i q), inferInstance⟩)) :
    ∃ (F' : SSet.{u}) (q' : F' ⟶ B) (_ : LeftFibration q')
      (e : pullback i q' ≅ E),
      e.hom ≫ p = pullback.fst i q' := by
  let M := UnderSliceFibrantReplacement.leftFibrantReplacement c
  let u : E ⟶ M := UnderSliceFibrantReplacement.toLeftFibrantReplacement c
  let v : M ⟶ pullback i q := UnderSliceFibrantReplacement.leftFibrantReplacementProj c
  have hu_la : leftAnodyneExtensions u :=
    UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne c
  have _ : LeftFibration v :=
    UnderSliceFibrantReplacement.leftFibrantReplacementProj_leftFibration c
  have huv : u ≫ v = c := UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj c
  have _ : LeftFibration (pullback.fst i q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback i q)
  have _ : LeftFibration (v ≫ pullback.fst i q) := leftFibration_comp v (pullback.fst i q)
  have : HasLiftingProperty u p := leftAnodyneExtensions_hasLiftingProperty hu_la
  have hsqR : CommSq (𝟙 E) u p (v ≫ pullback.fst i q) := ⟨by
    rw [Category.id_comp, ← Category.assoc, huv, hcp]⟩
  let r : M ⟶ E := hsqR.lift
  have hur : u ≫ r = 𝟙 E := hsqR.fac_left
  have hrp : r ≫ p = v ≫ pullback.fst i q := hsqR.fac_right
  have hru_proj : (r ≫ u) ≫ (v ≫ pullback.fst i q) = 𝟙 M ≫ (v ≫ pullback.fst i q) := by
    rw [Category.assoc, ← Category.assoc u v, huv, hcp, hrp, Category.id_comp]
  obtain ⟨H, hHrel, hH0, hH1, hHproj⟩ :=
    DirectRoofFiberClosure.leftFibration_verticalHomotopy_extend_of_leftAnodyne
      (p := v ≫ pullback.fst i q) hu_la hru_proj.symm
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ u)
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.comp_id])
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
        ← Category.assoc, hur, Category.id_comp])
      (by rw [Category.id_comp, Category.assoc])
  have hv_rlp : (monomorphisms SSet.{u}).rlp v := by
    apply leftFibration_mem_monomorphisms_rlp_of_over_base_fiberwise_equiv
      (v ≫ pullback.fst i q) (pullback.fst i q) v rfl
    intro a
    have _ : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory_s42 0
    have _ : LeftFibration (pullback.fst (endpointVertex A a) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : LeftFibration (pullback.fst (endpointVertex A a) (v ≫ pullback.fst i q)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : LeftFibration (pullback.fst (endpointVertex A a) (pullback.fst i q)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex A a) p) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex A a) (v ≫ pullback.fst i q)) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    have _ : SSet.Quasicategory (pullback (endpointVertex A a) (pullback.fst i q)) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    let u_a : (⟨pullback (endpointVertex A a) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A a) (v ≫ pullback.fst i q), inferInstance⟩ :=
      ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A a) p)
          (pullback.snd (endpointVertex A a) p ≫ u)
          (by rw [Category.assoc, ← Category.assoc u v, huv, hcp, pullback.condition]))
    let r_a : (⟨pullback (endpointVertex A a) (v ≫ pullback.fst i q), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A a) p, inferInstance⟩ :=
      ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A a) (v ≫ pullback.fst i q))
          (pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q) ≫ r)
          (by rw [Category.assoc, hrp, pullback.condition]))
    let v_a : (⟨pullback (endpointVertex A a) (v ≫ pullback.fst i q), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A a) (pullback.fst i q), inferInstance⟩ :=
      ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A a) (v ≫ pullback.fst i q))
          (pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q) ≫ v)
          (by rw [Category.assoc, pullback.condition]))
    have hcomp : u_a ≫ v_a =
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A a) p)
            (pullback.snd (endpointVertex A a) p ≫ c)
            (by rw [Category.assoc, hcp, pullback.condition])) :
          (⟨pullback (endpointVertex A a) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A a) (pullback.fst i q), inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply pullback.hom_ext <;> simp [u_a, v_a, huv]
    have hu_a_eq : IsBicategoricalEquivalence u_a := by
      have hur_a : u_a ≫ r_a = 𝟙 _ := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply pullback.hom_ext <;> simp [u_a, r_a, hur]
      let H_a : (Δ[1] : SSet.{u}) ⊗ pullback (endpointVertex A a) (v ≫ pullback.fst i q) ⟶
          pullback (endpointVertex A a) (v ≫ pullback.fst i q) :=
        pullback.lift
          (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
            pullback.fst (endpointVertex A a) (v ≫ pullback.fst i q))
          (((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q)) ≫ H)
          (by
            rw [Category.assoc, Category.assoc, hHproj, Category.id_comp,
              CartesianMonoidalCategory.whiskerLeft_snd_assoc, pullback.condition])
      have hH_a0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 _) ≫ H_a = 𝟙 _ := by
        apply pullback.hom_ext
        · simp [H_a]
        · dsimp only [H_a]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
          have hnat :
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
                (𝟙 (pullback (endpointVertex A a) (v ≫ pullback.fst i q))) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q)) =
              pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q) ≫
                CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 M) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [hnat, Category.assoc, hH0, Category.comp_id, Category.id_comp]
      have hH_a1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 _) ≫ H_a =
          (r_a ≫ u_a).hom := by
        apply pullback.hom_ext
        · simp [H_a, r_a, u_a]
        · dsimp only [H_a, r_a, u_a]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
          have hnat :
              CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
                (𝟙 (pullback (endpointVertex A a) (v ≫ pullback.fst i q))) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q)) =
              pullback.snd (endpointVertex A a) (v ≫ pullback.fst i q) ≫
                CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 M) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [hnat, Category.assoc, hH1]
          simp
      have _ : SSet.KanComplex (Δ[0] : SSet.{u}) := by
        apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
        change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
        rw [HomotopicalAlgebra.fibration_iff]
        intro K L j _
        exact ⟨fun {f g} _ ↦ ⟨⟨{
          l := SSet.stdSimplex.isTerminalObj₀.from L
          fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩
      have _ : SSet.KanComplex (pullback (endpointVertex A a) (v ≫ pullback.fst i q)) :=
        kanComplex_of_leftFibration (pullback.fst (endpointVertex A a) (v ≫ pullback.fst i q))
      have _ : SSet.KanComplex (pullback (endpointVertex A a) p) :=
        kanComplex_of_leftFibration (pullback.fst (endpointVertex A a) p)
      exact isBicategoricalEquivalence_of_kanRetractHomotopy_s42 u_a r_a hur_a H_a hH_a0 hH_a1
    exact IsBicategoricalEquivalence.of_comp_left hu_a_eq (by rw [hcomp]; exact hfib a)
  let F₁ := realignObj i q v
  let q₁ : F₁ ⟶ B := realignProj i q v ≫ q
  have _ : LeftFibration q₁ := leftFibration_realignProj_comp i q v hv_rlp
  let e₁ : pullback i q₁ ≅ M := realignPullbackIso i q v
  have he₁_fst : e₁.hom ≫ v ≫ pullback.fst i q = pullback.fst i q₁ :=
    realignPullbackIso_hom_comp_fst i q v
  have he₁_inv_fst : e₁.inv ≫ pullback.fst i q₁ = v ≫ pullback.fst i q :=
    realignPullbackIso_inv_comp_fst i q v
  let u₁ : E ⟶ pullback i q₁ := u ≫ e₁.inv
  let r₁ : pullback i q₁ ⟶ E := e₁.hom ≫ r
  let H₁ : (Δ[1] : SSet.{u}) ⊗ pullback i q₁ ⟶ pullback i q₁ :=
    ((Δ[1] : SSet.{u}) ◁ e₁.hom) ≫ H ≫ e₁.inv
  have hu₁r₁ : u₁ ≫ r₁ = 𝟙 E := by
    dsimp only [u₁, r₁]
    rw [Category.assoc, ← Category.assoc e₁.inv, Iso.inv_hom_id, Category.id_comp, hur]
  have hr₁_proj : r₁ ≫ u₁ ≫ pullback.fst i q₁ = pullback.fst i q₁ := by
    dsimp only [u₁, r₁]
    rw [Category.assoc, Category.assoc, he₁_inv_fst, ← Category.assoc u v, huv, hcp,
      hrp, he₁_fst]
  have hH₁0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback i q₁)) ≫ H₁ =
      𝟙 (pullback i q₁) := by
    dsimp only [H₁]
    have hnat :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback i q₁)) ≫
          ((Δ[1] : SSet.{u}) ◁ e₁.hom) =
        e₁.hom ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 M) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc _ H, hH0, Category.id_comp,
      Iso.hom_inv_id]
  have hH₁1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback i q₁)) ≫ H₁ =
      r₁ ≫ u₁ := by
    dsimp only [H₁, r₁, u₁]
    have hnat :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback i q₁)) ≫
          ((Δ[1] : SSet.{u}) ◁ e₁.hom) =
        e₁.hom ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 M) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc _ H, hH1]
    simp [Category.assoc]
  have hH₁rel : ((Δ[1] : SSet.{u}) ◁ u₁) ≫ H₁ = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ u₁ := by
    dsimp only [H₁, u₁]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, hHrel, Category.assoc]
  have hH₁proj : H₁ ≫ pullback.fst i q₁ =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback i q₁) ≫ pullback.fst i q₁ := by
    dsimp only [H₁]
    rw [Category.assoc, Category.assoc, he₁_inv_fst, hHproj, Category.id_comp, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, he₁_fst]
  refine ⟨realignObj i q₁ u₁, realignProj i q₁ u₁ ≫ q₁,
    leftFibration_realignProj_comp_of_strongDeformationRetract i q₁ u₁ r₁ hu₁r₁ hr₁_proj
      H₁ hH₁0 hH₁1 hH₁rel hH₁proj,
    realignPullbackIso i q₁ u₁, ?_⟩
  have h1 := realignPullbackIso_hom_comp_fst i q₁ u₁
  have hu₁_fst : u₁ ≫ pullback.fst i q₁ = p := by
    dsimp only [u₁]
    rw [Category.assoc, he₁_inv_fst, ← Category.assoc, huv, hcp]
  rw [← hu₁_fst]
  exact h1

end FullLeftFibrationRealignment

end MergedSec42

section MergedSec43a

set_option backward.isDefEq.respectTransparency true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped MonoidalCategory SSet.modelCategoryQuillen

/-! ## Section 4.3a: Left Sieves, Inner-Horn Last Vertex Right-Anodyneness, and Inner-Horn Strict Extension -/

/-- A monomorphism `i : A ⟶ B` is a *left sieve* (downward-closed subcomplex) if every
`m`-simplex `σ` of `B` either lies in the image of `i` or has `realignSubcomplex i (𝟙 B) σ`
contained in every left horn `Λ[m, k]` (`k < Fin.last m`). -/
def IsLeftSieve {A B : SSet.{u}} (i : A ⟶ B) [Mono i] : Prop :=
  ∀ {m : ℕ} (σ : B _⦋m⦌),
    (∃ a : A _⦋m⦌, i.app (op ⦋m⦌) a = σ) ∨
      ∀ (k : Fin (m + 1)), k < Fin.last m → realignSubcomplex i (𝟙 B) σ ≤ SSet.horn m k

/-- Pushforward of a left fibration `p : E ⟶ A` along a left sieve `i : A ⟶ B` via `realignObj`
is again a left fibration `realignProj i (𝟙 B) u : realignObj i (𝟙 B) u ⟶ B`. -/
theorem leftFibration_realignProj_of_isLeftSieve {A B E : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsLeftSieve i) (p : E ⟶ A) [LeftFibration p] :
    LeftFibration (realignProj i (𝟙 B) (pullback.lift p (p ≫ i) (by simp))) := by
  let u : E ⟶ pullback i (𝟙 B) := pullback.lift p (p ≫ i) (by simp)
  have hu_fst : u ≫ pullback.fst i (𝟙 B) = p := pullback.lift_fst _ _ _
  have hu_snd : u ≫ pullback.snd i (𝟙 B) = p ≫ i := pullback.lift_snd _ _ _
  refine LeftFibration.mk fun _ _ _ h ↦ ?_
  cases h with
  | @intro m' k hk =>
    let m := m' + 1
    refine ⟨fun {f g} sq ↦ ⟨?_⟩⟩
    let σ : B _⦋m⦌ := SSet.yonedaEquiv g
    have hσ_eq : SSet.yonedaEquiv.symm σ = g := SSet.yonedaEquiv.symm_apply_apply g
    have hsq_app : ∀ (V : SimplexCategoryᵒᵖ) (y : (Λ[m, k].toSSet : SSet.{u}).obj V),
        (f.app V y).σ = g.app V y.1 := fun V y ↦ by
      dsimp only [m] at y
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w V) y
    rcases hi σ with ⟨a, ha⟩ | hle
    · -- Case 1: σ = i a, so realignSubcomplex i (𝟙 B) σ = ⊤
      refine ⟨?_⟩
      let fE : (Λ[m, k].toSSet : SSet.{u}) ⟶ E :=
        { app := fun V ↦ TypeCat.ofHom fun y ↦
            let r := f.app V y
            have htop_r : (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) ∈
                (realignSubcomplex i (𝟙 B) r.σ).obj V := by
              refine ⟨A.map (SSet.stdSimplex.objEquiv y.1).op a, ?_⟩
              have hbase : r.σ = g.app V y.1 := hsq_app V y
              rw [hbase]
              have hg_eq : g.app V y.1 = B.map (SSet.stdSimplex.objEquiv y.1).op σ := by
                rw [← hσ_eq]; rfl
              rw [hg_eq, ← ha]
              have hnat := NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y.1).op a
              simp [hnat]
            r.s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), htop_r⟩
          naturality := fun V W φ ↦ by
            ext y
            dsimp only [types_comp_apply]
            have hf_nat := NatTrans.naturality_apply f φ y
            let r := f.app V y
            have hmemV : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
                (realignSubcomplex i (𝟙 B) r.σ).obj V := by
              refine ⟨A.map (SSet.stdSimplex.objEquiv y.1).op a, ?_⟩
              have hbase : r.σ = g.app V y.1 := hsq_app V y
              rw [hbase]
              have hg_eq : g.app V y.1 = B.map (SSet.stdSimplex.objEquiv y.1).op σ := by
                rw [← hσ_eq]; rfl
              rw [hg_eq, ← ha]
              simp only [NatTrans.id_app, types_id_apply, Equiv.apply_symm_apply, op_id, B.map_id]
              exact NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y.1).op a
            have hnat_lift := NatTrans.naturality_apply r.s φ ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
            have hmemW : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                (realignSubcomplex i (𝟙 B) ((f.app W ((Λ[m, k].toSSet : SSet.{u}).map φ y)).σ)).obj W := by
              refine ⟨A.map (SSet.stdSimplex.objEquiv ((Λ[m, k].toSSet : SSet.{u}).map φ y).1).op a, ?_⟩
              have hbase : (f.app W ((Λ[m, k].toSSet : SSet.{u}).map φ y)).σ =
                  g.app W ((Λ[m, k].toSSet : SSet.{u}).map φ y).1 := hsq_app W _
              rw [hbase]
              have hg_eq : g.app W ((Λ[m, k].toSSet : SSet.{u}).map φ y).1 =
                  B.map (SSet.stdSimplex.objEquiv ((Λ[m, k].toSSet : SSet.{u}).map φ y).1).op σ := by
                rw [← hσ_eq]; rfl
              rw [hg_eq, ← ha]
              simp only [NatTrans.id_app, types_id_apply, Equiv.apply_symm_apply, op_id, B.map_id, types_id_apply]
              exact NatTrans.naturality_apply i _ a
            have hmemW' : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                (realignSubcomplex i (𝟙 B) (((realignObj i (𝟙 B) u).map φ (f.app V y)).σ)).obj W := by
              rw [← hf_nat]; exact hmemW
            have heval := RealignSimplex.eval_congr hf_nat.symm
              (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)) hmemW' hmemW
            change (f.app W ((Λ[m, k].toSSet : SSet.{u}).map φ y)).s.app W
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 W.unop), hmemW⟩ =
              E.map φ (r.s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩)
            rw [← heval]
            change r.s.app W ⟨(SSet.stdSimplex.map φ.unop).app W (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)), _⟩ =
              E.map φ (r.s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩)
            rw [← hnat_lift]
            congr 1 }
      have hfE_comm : CommSq fE (SSet.horn.{u} m k).ι p (SSet.yonedaEquiv.symm a) := by
        refine ⟨?_⟩
        ext V y
        dsimp only [fE, NatTrans.comp_app, types_comp_apply]
        have hMono : Function.Injective (i.app V) :=
          (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
        apply hMono
        change (p ≫ i).app V (fE.app V y) = i.app V ((SSet.yonedaEquiv.symm a).app V y.1)
        have hpi_eq : (p ≫ i).app V (fE.app V y) = (pullback.snd i (𝟙 B)).app V (u.app V (fE.app V y)) := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hu_snd V) (fE.app V y)
          exact h.symm
        rw [hpi_eq]
        have hmemV : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
            (realignSubcomplex i (𝟙 B) (f.app V y).σ).obj V := by
          refine ⟨A.map (SSet.stdSimplex.objEquiv y.1).op a, ?_⟩
          have hbase : (f.app V y).σ = g.app V y.1 := hsq_app V y
          rw [hbase]
          have hg_eq : g.app V y.1 = B.map (SSet.stdSimplex.objEquiv y.1).op σ := by
            rw [← hσ_eq]; rfl
          rw [hg_eq, ← ha]
          simp only [NatTrans.id_app, types_id_apply, Equiv.apply_symm_apply, op_id, B.map_id]
          exact NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y.1).op a
        have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (f.app V y).hs V)
          ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
        have hsnd_mor : realignSubcomplexToPullback i (𝟙 B) (f.app V y).σ ≫ pullback.snd i (𝟙 B) =
            (realignSubcomplex i (𝟙 B) (f.app V y).σ).ι ≫ SSet.yonedaEquiv.symm (f.app V y).σ :=
          pullback.lift_snd _ _ _
        have h2 : (pullback.snd i (𝟙 B)).app V
            ((realignSubcomplexToPullback i (𝟙 B) (f.app V y).σ).app V
              ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩) =
            (f.app V y).σ := by
          have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_mor V)
            ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
          change (pullback.snd i (𝟙 B)).app V
              ((realignSubcomplexToPullback i (𝟙 B) (f.app V y).σ).app V
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩) =
            (SSet.yonedaEquiv.symm (f.app V y).σ).app V
              (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) at hm
          rw [hm]
          change B.map (𝟙 V) (f.app V y).σ = (f.app V y).σ
          simp
        have hu_fE : u.app V (fE.app V y) =
            (realignSubcomplexToPullback i (𝟙 B) (f.app V y).σ).app V
              ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩ := hcomp
        rw [hu_fE, h2]
        rw [hsq_app V y]
        have hg_eq : g.app V y.1 = B.map (SSet.stdSimplex.objEquiv y.1).op σ := by rw [← hσ_eq]; rfl
        rw [hg_eq, ← ha]
        have hnat := NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y.1).op a
        change B.map (SSet.stdSimplex.objEquiv y.1).op (i.app (op ⦋m⦌) a) =
          i.app V (A.map (SSet.stdSimplex.objEquiv y.1).op a)
        exact hnat.symm
      have : HasLiftingProperty (SSet.horn.{u} m k).ι p := LeftFibration.hasLiftingProperty p hk
      let liftE : (Δ[m] : SSet.{u}) ⟶ E := hfE_comm.lift
      have hliftE_left : (SSet.horn.{u} m k).ι ≫ liftE = fE := hfE_comm.fac_left
      have hliftE_right : liftE ≫ p = SSet.yonedaEquiv.symm a := hfE_comm.fac_right
      let rLift : (realignObj i (𝟙 B) u) _⦋m' + 1⦌ :=
        { σ := σ
          s := (realignSubcomplex i (𝟙 B) σ).ι ≫ liftE
          hs := by
            apply pullback.hom_ext
            · rw [Category.assoc, hu_fst]
              dsimp only [realignSubcomplexToPullback]
              rw [pullback.lift_fst]
              ext V ⟨y, hy⟩
              have hMono : Function.Injective (i.app V) :=
                (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
              apply hMono
              change i.app V ((liftE ≫ p).app V y) = i.app V hy.choose
              rw [hliftE_right, hy.choose_spec]
              have hnat := NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y).op a
              change i.app V (A.map (SSet.stdSimplex.objEquiv y).op a) = B.map (SSet.stdSimplex.objEquiv y).op σ
              rw [← ha]; exact hnat
            · rw [Category.assoc, hu_snd]
              dsimp only [realignSubcomplexToPullback]
              rw [pullback.lift_snd]
              apply NatTrans.ext; funext V; ext z; rcases z with ⟨y, hy⟩
              change i.app V ((liftE ≫ p).app V y) = B.map (SSet.stdSimplex.objEquiv y).op σ
              rw [hliftE_right]
              have hnat := NatTrans.naturality_apply i (SSet.stdSimplex.objEquiv y).op a
              change i.app V (A.map (SSet.stdSimplex.objEquiv y).op a) = B.map (SSet.stdSimplex.objEquiv y).op σ
              rw [← ha]; exact hnat }
      refine
        { l := SSet.yonedaEquiv.symm rLift
          fac_left := by
            ext V y
            apply RealignSimplex.ext
            · change B.map (SSet.stdSimplex.objEquiv y.1).op σ = (f.app V y).σ
              rw [hsq_app V y, ← hσ_eq]; rfl
            · intro W z hz1 hz2
              change liftE.app W ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z) =
                (f.app V y).s.app W ⟨z, hz2⟩
              have hzy : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z =
                  ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y).1 := rfl
              rw [hzy]
              have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hliftE_left W)
                ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y)
              change liftE.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y).1 = fE.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y) at hl
              rw [hl]
              dsimp only [fE]
              have hf_nat := NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv z).op y
              have hmemW' : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                  (realignSubcomplex i (𝟙 B)
                    (((realignObj i (𝟙 B) u).map (SSet.stdSimplex.objEquiv z).op (f.app V y)).σ)).obj W := by
                rcases hz2 with ⟨a0, ha0⟩
                refine ⟨a0, ?_⟩
                change i.app W a0 = B.map (𝟙 W) (B.map (SSet.stdSimplex.objEquiv z).op (f.app V y).σ)
                rw [B.map_id]; exact ha0
              have hmemW : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                  (realignSubcomplex i (𝟙 B)
                    ((f.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y)).σ)).obj W := by
                rw [hf_nat]; exact hmemW'
              have heval := RealignSimplex.eval_congr hf_nat.symm
                (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)) hmemW' hmemW
              change (f.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y)).s.app W
                  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 W.unop), hmemW⟩ =
                (f.app V y).s.app W ⟨z, hz2⟩
              rw [← heval]
              change (f.app V y).s.app W
                  ⟨(SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z)).app W
                    (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)), _⟩ =
                (f.app V y).s.app W ⟨z, hz2⟩
              congr 1
              apply Subtype.ext
              apply SSet.stdSimplex.objEquiv.injective
              exact Category.id_comp (SSet.stdSimplex.objEquiv z)
          fac_right := by
            rw [← hσ_eq]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl }
    · -- Case 2: realignSubcomplex i (𝟙 B) σ ≤ Λ[m, k], so f already defines the lift!
      refine ⟨?_⟩
      have hsub : realignSubcomplex i (𝟙 B) σ ≤ SSet.horn m k := hle k hk
      let rLift : (realignObj i (𝟙 B) u) _⦋m' + 1⦌ :=
        { σ := σ
          s :=
            { app := fun V ↦ TypeCat.ofHom fun ⟨y, hy⟩ ↦
                let yH : (Λ[m, k].toSSet : SSet.{u}).obj V := ⟨y, hsub V hy⟩
                let r := f.app V yH
                have hmem : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
                    (realignSubcomplex i (𝟙 B) r.σ).obj V := by
                  rw [hsq_app V yH]
                  have hg_eq : g.app V y = B.map (SSet.stdSimplex.objEquiv y).op σ := by
                    rw [← hσ_eq]; rfl
                  rw [hg_eq]
                  refine ⟨hy.choose, ?_⟩
                  change i.app V hy.choose = B.map (𝟙 V) (B.map (SSet.stdSimplex.objEquiv y).op σ)
                  rw [B.map_id]
                  exact hy.choose_spec
                r.s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmem⟩
              naturality := fun V W φ ↦ by
                ext x; rcases x with ⟨y, hy⟩
                dsimp only [types_comp_apply]
                let yH : (Λ[m, k].toSSet : SSet.{u}).obj V := ⟨y, hsub V hy⟩
                let r := f.app V yH
                have hmemV : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
                    (realignSubcomplex i (𝟙 B) r.σ).obj V := by
                  rw [hsq_app V yH]
                  have hg_eq : g.app V y = B.map (SSet.stdSimplex.objEquiv y).op σ := by
                    rw [← hσ_eq]; rfl
                  rw [hg_eq]
                  refine ⟨hy.choose, ?_⟩
                  change i.app V hy.choose = B.map (𝟙 V) (B.map (SSet.stdSimplex.objEquiv y).op σ)
                  rw [B.map_id]; exact hy.choose_spec
                have hnat_lift := NatTrans.naturality_apply r.s φ
                  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
                have hf_nat := NatTrans.naturality_apply f φ yH
                have hyW : (Δ[m] : SSet.{u}).map φ y ∈ (realignSubcomplex i (𝟙 B) σ).obj W :=
                  (realignSubcomplex i (𝟙 B) σ).map φ hy
                have hmemW : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                    (realignSubcomplex i (𝟙 B) ((f.app W ((Λ[m, k].toSSet : SSet.{u}).map φ yH)).σ)).obj W := by
                  rw [hsq_app W _]
                  have hg_eq : g.app W ((Λ[m, k].toSSet : SSet.{u}).map φ yH).1 =
                      B.map (SSet.stdSimplex.objEquiv ((Λ[m, k].toSSet : SSet.{u}).map φ yH).1).op σ := by
                    rw [← hσ_eq]; rfl
                  rw [hg_eq]
                  refine ⟨hyW.choose, ?_⟩
                  change i.app W hyW.choose = B.map (𝟙 W) (B.map (SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map φ y)).op σ)
                  rw [B.map_id]; exact hyW.choose_spec
                have hmemW' : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                    (realignSubcomplex i (𝟙 B) (((realignObj i (𝟙 B) u).map φ (f.app V yH)).σ)).obj W := by
                  rw [← hf_nat]; exact hmemW
                have heval := RealignSimplex.eval_congr hf_nat.symm
                  (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)) hmemW' hmemW
                change (f.app W ((Λ[m, k].toSSet : SSet.{u}).map φ yH)).s.app W
                    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 W.unop), hmemW⟩ =
                  E.map φ (r.s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩)
                rw [← heval]
                change r.s.app W ⟨(SSet.stdSimplex.map φ.unop).app W (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)), _⟩ = _
                rw [← hnat_lift]
                congr 1 }
          hs := by
            apply pullback.hom_ext
            · ext V ⟨y, hy⟩
              have hMono : Function.Injective (i.app V) :=
                (CategoryTheory.mono_iff_injective (i.app V)).1 inferInstance
              apply hMono
              let yH : (Λ[m, k].toSSet : SSet.{u}).obj V := ⟨y, hsub V hy⟩
              have hmemV : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
                  (realignSubcomplex i (𝟙 B) (f.app V yH).σ).obj V := by
                rw [hsq_app V yH]
                have hg_eq : g.app V y = B.map (SSet.stdSimplex.objEquiv y).op σ := by
                  rw [← hσ_eq]; rfl
                rw [hg_eq]
                refine ⟨hy.choose, ?_⟩
                change i.app V hy.choose = B.map (𝟙 V) (B.map (SSet.stdSimplex.objEquiv y).op σ)
                rw [B.map_id]; exact hy.choose_spec
              have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (f.app V yH).hs V)
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
              have hfst_r_mor : realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ ≫ pullback.fst i (𝟙 B) =
                  realignSubcomplexToA i (𝟙 B) (f.app V yH).σ := pullback.lift_fst _ _ _
              have hfst_σ_mor : realignSubcomplexToPullback i (𝟙 B) σ ≫ pullback.fst i (𝟙 B) =
                  realignSubcomplexToA i (𝟙 B) σ := pullback.lift_fst _ _ _
              have hfst_r := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_r_mor V)
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
              have hfst_σ := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_σ_mor V)
                ⟨y, hy⟩
              change i.app V ((pullback.fst i (𝟙 B)).app V
                  (u.app V ((f.app V yH).s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩))) =
                i.app V ((pullback.fst i (𝟙 B)).app V ((realignSubcomplexToPullback i (𝟙 B) σ).app V ⟨y, hy⟩))
              rw [show u.app V ((f.app V yH).s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩) =
                (realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ).app V
                  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩ from hcomp]
              change i.app V ((realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ ≫ pullback.fst i (𝟙 B)).app V _) =
                i.app V ((realignSubcomplexToPullback i (𝟙 B) σ ≫ pullback.fst i (𝟙 B)).app V ⟨y, hy⟩)
              rw [hfst_r, hfst_σ]
              change i.app V hmemV.choose = i.app V hy.choose
              rw [hmemV.choose_spec, hy.choose_spec, hsq_app V yH, ← hσ_eq]
              change B.map (𝟙 V) (B.map (SSet.stdSimplex.objEquiv y).op σ) = _
              rw [B.map_id]; rfl
            · ext V ⟨y, hy⟩
              let yH : (Λ[m, k].toSSet : SSet.{u}).obj V := ⟨y, hsub V hy⟩
              have hmemV : SSet.stdSimplex.objEquiv.symm (𝟙 V.unop) ∈
                  (realignSubcomplex i (𝟙 B) (f.app V yH).σ).obj V := by
                rw [hsq_app V yH]
                have hg_eq : g.app V y = B.map (SSet.stdSimplex.objEquiv y).op σ := by
                  rw [← hσ_eq]; rfl
                rw [hg_eq]
                refine ⟨hy.choose, ?_⟩
                change i.app V hy.choose = B.map (𝟙 V) (B.map (SSet.stdSimplex.objEquiv y).op σ)
                rw [B.map_id]; exact hy.choose_spec
              have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (f.app V yH).hs V)
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
              have hsnd_r_mor : realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ ≫ pullback.snd i (𝟙 B) =
                  (realignSubcomplex i (𝟙 B) (f.app V yH).σ).ι ≫ SSet.yonedaEquiv.symm (f.app V yH).σ :=
                pullback.lift_snd _ _ _
              have hsnd_σ_mor : realignSubcomplexToPullback i (𝟙 B) σ ≫ pullback.snd i (𝟙 B) =
                  (realignSubcomplex i (𝟙 B) σ).ι ≫ SSet.yonedaEquiv.symm σ := pullback.lift_snd _ _ _
              have hsnd_r := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_r_mor V)
                ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩
              have hsnd_σ := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_σ_mor V)
                ⟨y, hy⟩
              change (pullback.snd i (𝟙 B)).app V
                  (u.app V ((f.app V yH).s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩)) =
                (pullback.snd i (𝟙 B)).app V ((realignSubcomplexToPullback i (𝟙 B) σ).app V ⟨y, hy⟩)
              rw [show u.app V ((f.app V yH).s.app V ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩) =
                (realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ).app V
                  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 V.unop), hmemV⟩ from hcomp]
              change (realignSubcomplexToPullback i (𝟙 B) (f.app V yH).σ ≫ pullback.snd i (𝟙 B)).app V _ =
                (realignSubcomplexToPullback i (𝟙 B) σ ≫ pullback.snd i (𝟙 B)).app V ⟨y, hy⟩
              rw [hsnd_r, hsnd_σ]
              change B.map (𝟙 V) (f.app V yH).σ = B.map (SSet.stdSimplex.objEquiv y).op σ
              rw [B.map_id, hsq_app V yH, ← hσ_eq]; rfl }
      refine
        { l := SSet.yonedaEquiv.symm rLift
          fac_left := by
            ext V y
            apply RealignSimplex.ext
            · change B.map (SSet.stdSimplex.objEquiv y.1).op σ = (f.app V y).σ
              rw [hsq_app V y, ← hσ_eq]; rfl
            · intro W z hz1 hz2
              have hz1' : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z ∈
                  (realignSubcomplex i (𝟙 B) rLift.σ).obj W := by
                rcases hz1 with ⟨aW, haW⟩
                refine ⟨aW, ?_⟩
                change i.app W aW = B.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z)).op σ
                have hcomp : B.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z)).op σ =
                    B.map (SSet.stdSimplex.objEquiv z).op (B.map (SSet.stdSimplex.objEquiv y.1).op σ) := by
                  rw [← types_comp_apply, ← B.map_comp]; rfl
                rw [hcomp]
                exact haW
              change (rLift.s.app W ⟨(SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y.1)).app W z, hz1'⟩) =
                (f.app V y).s.app W ⟨z, hz2⟩
              dsimp only [rLift]
              have hf_nat := NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv z).op y
              have hmemW' : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                  (realignSubcomplex i (𝟙 B)
                    (((realignObj i (𝟙 B) u).map (SSet.stdSimplex.objEquiv z).op (f.app V y)).σ)).obj W := by
                rcases hz2 with ⟨a0, ha0⟩
                refine ⟨a0, ?_⟩
                change i.app W a0 = B.map (𝟙 W) (B.map (SSet.stdSimplex.objEquiv z).op (f.app V y).σ)
                rw [B.map_id]; exact ha0
              have hmemW : SSet.stdSimplex.objEquiv.symm (𝟙 W.unop) ∈
                  (realignSubcomplex i (𝟙 B)
                    ((f.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y)).σ)).obj W := by
                rw [hf_nat]; exact hmemW'
              have heval := RealignSimplex.eval_congr hf_nat.symm
                (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)) hmemW' hmemW
              change (f.app W ((Λ[m, k].toSSet : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op y)).s.app W
                  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 W.unop), hmemW⟩ =
                (f.app V y).s.app W ⟨z, hz2⟩
              rw [← heval]
              change (f.app V y).s.app W ⟨(SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z)).app W
                  (SSet.stdSimplex.objEquiv.symm (𝟙 W.unop)), _⟩ = _
              congr 1
              apply Subtype.ext
              apply SSet.stdSimplex.objEquiv.injective
              exact Category.id_comp (SSet.stdSimplex.objEquiv z)
          fac_right := by
            rw [← hσ_eq]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl }

/-- Pullback of a left sieve along any morphism is again a left sieve. -/
lemma isLeftSieve_pullback_snd {A B L : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsLeftSieve i) (g : L ⟶ B) :
    IsLeftSieve (pullback.snd i g) := by
  intro m τ
  rcases hi (g.app (op ⦋m⦌) τ) with ⟨a, ha⟩ | hle
  · left
    let pt : (Δ[m] : SSet.{u}) ⟶ pullback i g :=
      pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm τ) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ha)
    refine ⟨SSet.yonedaEquiv pt, ?_⟩
    have hsnd : pt ≫ pullback.snd i g = SSet.yonedaEquiv.symm τ := pullback.lift_snd _ _ _
    have h := congrArg SSet.yonedaEquiv hsnd
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  · right
    intro k hk V y hy
    refine hle k hk V ?_
    rcases hy with ⟨z, hz⟩
    refine ⟨(pullback.fst i g).app V z, ?_⟩
    have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := i) (g := g)) V) z
    dsimp only [NatTrans.comp_app, types_comp_apply] at hcond
    have hnat := NatTrans.naturality_apply g (SSet.stdSimplex.objEquiv y).op τ
    change i.app V ((pullback.fst i g).app V z) = B.map (SSet.stdSimplex.objEquiv y).op (g.app (op ⦋m⦌) τ)
    rw [hcond]
    change g.app V ((pullback.snd i g).app V z) = _
    rw [hz]
    dsimp only [NatTrans.id_app, types_id_apply]
    exact hnat

/-- Pulling back any left-anodyne morphism along a left sieve yields a left-anodyne morphism. -/
theorem leftAnodyneExtensions_pullback_of_isLeftSieve {A B K L : SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : IsLeftSieve i)
    {j : K ⟶ L} (hj : leftAnodyneExtensions j) (g : L ⟶ B) :
    leftAnodyneExtensions
      (pullback.lift (pullback.fst i (j ≫ g)) (pullback.snd i (j ≫ g) ≫ j)
        (by rw [Category.assoc, pullback.condition]) :
        pullback i (j ≫ g) ⟶ pullback i g) := by
  let jA : pullback i (j ≫ g) ⟶ pullback i g :=
    pullback.lift (pullback.fst i (j ≫ g)) (pullback.snd i (j ≫ g) ≫ j)
      (by rw [Category.assoc, pullback.condition])
  have hjA_snd : jA ≫ pullback.snd i g = pullback.snd i (j ≫ g) ≫ j := pullback.lift_snd _ _ _
  intro Z W r hr
  have : LeftFibration r := ⟨hr⟩
  refine ⟨fun {f b} sq ↦ ⟨⟨?_⟩⟩⟩
  let E := pullback b r
  let p : E ⟶ pullback i g := pullback.fst b r
  have : LeftFibration p := leftFibration_of_isPullback (IsPullback.of_hasPullback b r)
  let sL : pullback i g ⟶ L := pullback.snd i g
  have : Mono sL := inferInstance
  have hsL : IsLeftSieve sL := isLeftSieve_pullback_snd i hi g
  let u : E ⟶ pullback sL (𝟙 L) := pullback.lift p (p ≫ sL) (by simp)
  have hu_fst : u ≫ pullback.fst sL (𝟙 L) = p := pullback.lift_fst _ _ _
  have hu_snd : u ≫ pullback.snd sL (𝟙 L) = p ≫ sL := pullback.lift_snd _ _ _
  have : LeftFibration (realignProj sL (𝟙 L) u) := leftFibration_realignProj_of_isLeftSieve sL hsL p
  let f' : pullback i (j ≫ g) ⟶ E := pullback.lift jA f sq.w.symm
  have hf'_fst : f' ≫ p = jA := pullback.lift_fst _ _ _
  have hf'_snd : f' ≫ pullback.snd b r = f := pullback.lift_snd _ _ _
  let ptK {U V : SimplexCategoryᵒᵖ} (x : K.obj U) (y : (SSet.stdSimplex.obj U.unop).obj V)
      (hy : y ∈ (realignSubcomplex sL (𝟙 L) (j.app U x)).obj V) : (pullback i (j ≫ g)).obj V :=
    SSet.yonedaEquiv
      (pullback.lift
        (SSet.yonedaEquiv.symm ((pullback.fst i g).app V hy.choose))
        (SSet.yonedaEquiv.symm (K.map (SSet.stdSimplex.objEquiv y).op x))
        (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := i) (g := g)) V) hy.choose
          dsimp only [NatTrans.comp_app, types_comp_apply] at hcond
          have hnat := NatTrans.naturality_apply j (SSet.stdSimplex.objEquiv y).op x
          change i.app V ((pullback.fst i g).app V hy.choose) =
            g.app V (j.app V (K.map (SSet.stdSimplex.objEquiv y).op x))
          rw [hcond]
          change g.app V (sL.app V hy.choose) = _
          rw [hy.choose_spec]
          exact congrArg (g.app V) hnat.symm))
  have hptK_snd : ∀ {U V : SimplexCategoryᵒᵖ} (x : K.obj U) (y : (SSet.stdSimplex.obj U.unop).obj V)
      (hy : y ∈ (realignSubcomplex sL (𝟙 L) (j.app U x)).obj V),
      (pullback.snd i (j ≫ g)).app V (ptK x y hy) = K.map (SSet.stdSimplex.objEquiv y).op x := by
    intro U V x y hy
    dsimp only [ptK]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let toRealign : K ⟶ realignObj sL (𝟙 L) u :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        { σ := j.app U x
          s :=
            { app := fun V ↦ TypeCat.ofHom fun ⟨y, hy⟩ ↦ f'.app V (ptK x y hy)
              naturality := fun V W φ ↦ by
                apply ConcreteCategory.hom_ext
                rintro ⟨y, hy⟩
                dsimp only [types_comp_apply]
                change f'.app W (ptK x _ _) = E.map φ (f'.app V (ptK x y hy))
                rw [← NatTrans.naturality_apply f' φ (ptK x y hy)]
                apply congrArg (f'.app W)
                have hMono : Function.Injective ((pullback.snd i (j ≫ g)).app W) :=
                  (CategoryTheory.mono_iff_injective ((pullback.snd i (j ≫ g)).app W)).1 inferInstance
                apply hMono
                rw [NatTrans.naturality_apply (pullback.snd i (j ≫ g)) φ, hptK_snd, hptK_snd,
                  ← types_comp_apply, ← K.map_comp]
                rfl }
          hs := by
            have h_eq : ∀ {f₁ f₂ : (realignSubcomplex sL (𝟙 L) (j.app U x)).toSSet ⟶ pullback sL (𝟙 L)},
                f₁ ≫ pullback.fst sL (𝟙 L) = f₂ ≫ pullback.fst sL (𝟙 L) → f₁ = f₂ := fun h ↦
              pullback.hom_ext h (by
                rw [← Category.comp_id (pullback.snd sL (𝟙 L)), ← pullback.condition,
                  ← Category.assoc, ← Category.assoc, h])
            apply h_eq
            rw [Category.assoc, hu_fst]
            dsimp only [realignSubcomplexToPullback]
            rw [pullback.lift_fst]
            apply (cancel_mono sL).1
            apply NatTrans.ext; funext V; ext z; rcases z with ⟨y, hy⟩
            change sL.app V ((f' ≫ p).app V (ptK x y hy)) = sL.app V hy.choose
            trans (L.map (SSet.stdSimplex.objEquiv y).op (j.app U x))
            · rw [hf'_fst]
              change (jA ≫ sL).app V (ptK x y hy) = _
              rw [hjA_snd]
              change j.app V ((pullback.snd i (j ≫ g)).app V (ptK x y hy)) = _
              rw [hptK_snd]
              exact NatTrans.naturality_apply j (SSet.stdSimplex.objEquiv y).op x
            · exact hy.choose_spec.symm }
      naturality := fun U V φ ↦ by
        ext x
        apply RealignSimplex.ext
        · exact NatTrans.naturality_apply j φ x
        · intro W z hz1 hz2
          dsimp only [types_comp_apply]
          have hz1' : z ∈ (realignSubcomplex sL (𝟙 L) (j.app V (K.map φ x))).obj W := hz1
          have hz2' : (SSet.stdSimplex.map φ.unop).app W z ∈
              (realignSubcomplex sL (𝟙 L) (j.app U x)).obj W := by
            rcases hz1' with ⟨a0, ha0⟩
            refine ⟨a0, ?_⟩
            change sL.app W a0 = L.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map φ.unop).app W z)).op (j.app U x)
            have hnat := NatTrans.naturality_apply j φ x
            rw [hnat, NatTrans.id_app, types_id_apply, ← types_comp_apply, ← L.map_comp] at ha0
            exact ha0
          change f'.app W (ptK (K.map φ x) z hz1') = f'.app W (ptK x ((SSet.stdSimplex.map φ.unop).app W z) hz2')
          apply congrArg (f'.app W)
          have hMono : Function.Injective ((pullback.snd i (j ≫ g)).app W) :=
            (CategoryTheory.mono_iff_injective ((pullback.snd i (j ≫ g)).app W)).1 inferInstance
          apply hMono
          rw [hptK_snd, hptK_snd, ← types_comp_apply, ← K.map_comp]
          rfl }
  have hsqR : CommSq toRealign j (realignProj sL (𝟙 L) u) (𝟙 L) := ⟨by ext U x; rfl⟩
  have : HasLiftingProperty j (realignProj sL (𝟙 L) u) :=
    leftAnodyneExtensions_hasLiftingProperty hj
  let secL : L ⟶ realignObj sL (𝟙 L) u := hsqR.lift
  have hsecL_left : j ≫ secL = toRealign := hsqR.fac_left
  have hsecL_right : secL ≫ realignProj sL (𝟙 L) u = 𝟙 L := hsqR.fac_right
  let secA : pullback i g ⟶ E :=
    pullback.lift (𝟙 (pullback i g)) (sL ≫ secL)
      (by rw [Category.id_comp, Category.assoc, Category.comp_id, hsecL_right, Category.comp_id]) ≫
      (realignPullbackIso sL (𝟙 L) u).hom
  have hsecA_p : secA ≫ p = 𝟙 (pullback i g) := by
    have h1 := realignPullbackIso_hom_comp_fst sL (𝟙 L) u
    have h2 : (realignPullbackIso sL (𝟙 L) u).hom ≫ p = pullback.fst sL (realignProj sL (𝟙 L) u ≫ 𝟙 L) := by
      rw [← hu_fst, ← Category.assoc]
      exact h1
    dsimp only [secA]
    rw [Category.assoc, h2, pullback.lift_fst]
  have hsecA_jA : jA ≫ secA = f' := by
    apply (cancel_mono (realignPullbackIso sL (𝟙 L) u).inv).1
    dsimp only [secA]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      have hinv := realignPullbackIso_inv_comp_fst sL (𝟙 L) u
      rw [Category.assoc, hinv, hu_fst, hf'_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hjA_snd, Category.assoc, hsecL_left]
      rw [Category.assoc]
      dsimp only [realignPullbackIso]
      rw [pullback.lift_snd]
      ext U z
      apply RealignSimplex.ext
      · change (pullback.snd i (j ≫ g) ≫ j).app U z =
          (u ≫ pullback.snd sL (𝟙 L)).app U (f'.app U z)
        rw [hu_snd]
        change _ = sL.app U ((f' ≫ p).app U z)
        rw [hf'_fst]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hjA_snd U) z).symm
      · intro V y hy1 hy2
        have hy1' : y ∈ (realignSubcomplex sL (𝟙 L) (j.app U ((pullback.snd i (j ≫ g)).app U z))).obj V := hy1
        change f'.app V (ptK ((pullback.snd i (j ≫ g)).app U z) y hy1') =
          E.map (SSet.stdSimplex.objEquiv y).op (f'.app U z)
        rw [← NatTrans.naturality_apply f' (SSet.stdSimplex.objEquiv y).op z]
        apply congrArg (f'.app V)
        have hMono : Function.Injective ((pullback.snd i (j ≫ g)).app V) :=
          (CategoryTheory.mono_iff_injective ((pullback.snd i (j ≫ g)).app V)).1 inferInstance
        apply hMono
        rw [hptK_snd]
        exact (NatTrans.naturality_apply (pullback.snd i (j ≫ g)) (SSet.stdSimplex.objEquiv y).op z).symm
  refine
    { l := secA ≫ pullback.snd b r
      fac_left := by rw [← Category.assoc, hsecA_jA, hf'_snd]
      fac_right := by rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsecA_p, Category.id_comp] }

/-- The downward-closed sieve inclusion `Δ[v.1] ↪ Δ[n + 1]` for `v : Fin (n + 2)`. -/
def sieveIncl (n : ℕ) (v : Fin (n + 2)) : (Δ[v.1] : SSet.{u}) ⟶ Δ[n + 1] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨Fin.castLE (by show v.1 + 1 ≤ n + 2; exact v.isLt), fun _ _ h ↦ h⟩)

instance sieveIncl_mono (n : ℕ) (v : Fin (n + 2)) : Mono (sieveIncl.{u} n v) := by
  have : ∀ U, Mono ((sieveIncl.{u} n v).app U) := fun U ↦ (CategoryTheory.mono_iff_injective _).2 fun x y h ↦ by
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    have ht := congrArg (fun f : (Δ[n + 1] : SSet.{u}).obj U ↦ ((SSet.stdSimplex.objEquiv f).toOrderHom t).1) h
    exact ht
  exact NatTrans.mono_of_mono_app _

lemma sieveIncl_isLeftSieve (n : ℕ) (v : Fin (n + 2)) :
    IsLeftSieve (sieveIncl.{u} n v) := by
  intro m σ
  let f : Fin (m + 1) →o Fin (n + 2) := (SSet.stdSimplex.objEquiv σ).toOrderHom
  by_cases hlast : f (Fin.last m) ≤ v
  · left
    let g : Fin (m + 1) →o Fin (v.1 + 1) :=
      ⟨fun t ↦ ⟨(f t).1, Nat.lt_succ_of_le (le_trans (f.monotone (Fin.le_last t)) hlast)⟩,
        fun _ _ h ↦ f.monotone h⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk g), ?_⟩
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    rfl
  · right
    intro k hk V y hy
    rcases hy with ⟨a, ha⟩
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨⟨Fin.last m, ne_of_gt hk⟩, ?_⟩
    rw [SSet.stdSimplex.mem_face_iff]
    intro t
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro ht
    have hlt : v < f (Fin.last m) := not_le.mp hlast
    have hmem : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj ⦋n + 1⦌).map
        (SSet.stdSimplex.objEquiv y).op σ)).toOrderHom t =
        f ((SSet.stdSimplex.objEquiv y).toOrderHom t) := rfl
    have ha_t := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom t) ha
    dsimp only [NatTrans.id_app, types_id_apply] at ha_t
    have hle_v : (f ((SSet.stdSimplex.objEquiv y).toOrderHom t)).1 ≤ v.1 := by
      rw [← hmem, ← ha_t]
      exact Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv a).toOrderHom t).isLt
    have hfin : (SSet.stdSimplex.objEquiv y).toOrderHom t = Fin.last m := ht
    rw [hfin] at hle_v
    exact not_lt.mpr hle_v hlt

/-- Any subcomplex `U ⊆ Δ[m]` containing the last vertex `Fin.last m` and closed under the
last-vertex contraction `H(0, i) = i, H(1, i) = Fin.last m` has `lastVertex : Δ[0] ↪ U` in
`rightAnodyneExtensions`. -/
lemma rightAnodyne_lastVertex_of_contractible_subcomplex {m : ℕ}
    (U : (Δ[m] : SSet.{u}).Subcomplex)
    (hlast : SSet.stdSimplex.obj₀Equiv.symm (Fin.last m) ∈ U.obj (op ⦋0⦌))
    (hH : ∀ (V : SimplexCategoryᵒᵖ) (α : (Δ[1] : SSet.{u}).obj V) (β : (Δ[m] : SSet.{u}).obj V),
      β ∈ U.obj V →
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun t ↦ if (SSet.stdSimplex.objEquiv α).toOrderHom t = 0
            then (SSet.stdSimplex.objEquiv β).toOrderHom t else Fin.last m,
          fun t₁ t₂ ht ↦ by
            have hα := (SSet.stdSimplex.objEquiv α).toOrderHom.monotone ht
            have hβ := (SSet.stdSimplex.objEquiv β).toOrderHom.monotone ht
            by_cases h1 : (SSet.stdSimplex.objEquiv α).toOrderHom t₁ = 0 <;>
              by_cases h2 : (SSet.stdSimplex.objEquiv α).toOrderHom t₂ = 0
            · simp [h1, h2, hβ]
            · simp [h1, h2, Fin.le_last]
            · exfalso; rw [h2] at hα; exact h1 (le_antisymm hα (Fin.zero_le _))
            · simp [h1, h2]⟩) ∈ U.obj V) :
    UnderSliceBasepointAnodyne.rightAnodyneExtensions
      (endpointVertex (U.toSSet : SSet.{u}) ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last m), hlast⟩) := by
  let v₀ : (U.toSSet : SSet.{u}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last m), hlast⟩
  let i : (Δ[0] : SSet.{u}) ⟶ U.toSSet := endpointVertex U.toSSet v₀
  have : Mono i := by
    have : ∀ V, Mono (i.app V) := fun V ↦ (CategoryTheory.mono_iff_injective _).2 fun x y _ ↦
      Subsingleton.elim x y
    exact NatTrans.mono_of_mono_app _
  let H : (Δ[1] : SSet.{u}) ⊗ U.toSSet ⟶ U.toSSet :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun t ↦ if (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0
              then (SSet.stdSimplex.objEquiv p.2.1).toOrderHom t else Fin.last m,
            fun t₁ t₂ ht ↦ by
              have hα := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone ht
              have hβ := (SSet.stdSimplex.objEquiv p.2.1).toOrderHom.monotone ht
              by_cases h1 : (SSet.stdSimplex.objEquiv p.1).toOrderHom t₁ = 0 <;>
                by_cases h2 : (SSet.stdSimplex.objEquiv p.1).toOrderHom t₂ = 0
              · simp [h1, h2, hβ]
              · simp [h1, h2, Fin.le_last]
              · exfalso; rw [h2] at hα; exact h1 (le_antisymm hα (Fin.zero_le _))
              · simp [h1, h2]⟩),
          hH V p.1 p.2.1 p.2.2⟩
      naturality := fun V W φ ↦ by
        ext p
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext t
        rfl }
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) i
  have hsqR : UnderSliceBasepointAnodyne.rightAnodyneExtensions sq.ι :=
    DirectRoofDescent.rightAnodyneExtensions_pushoutObjObjι' sq
      DirectRoofDescent.deltaZero_mem_rightAnodyneExtensions
  let sTop : (Δ[0] : SSet.{u}) ⟶ sq.pt :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) ≫ sq.inl
  let rTop : sq.pt ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from sq.pt
  let sBot : (U.toSSet : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ U.toSSet :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 U.toSSet)
  have hδ0 : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const stdSimplex1Vertex1 := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext t; fin_cases t; rfl
  have hδ1 : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const stdSimplex1Vertex0 := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext t; fin_cases t; rfl
  have hH_const_left : ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ U.toSSet) ≫ H =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ i := by
    ext V p
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    have h1 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app V p.1)).toOrderHom t = 1 := by
      rw [hδ0]; rfl
    change ((if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app V p.1)).toOrderHom t = 0
        then (SSet.stdSimplex.objEquiv p.2.1).toOrderHom t else Fin.last m) : Fin (m + 1)).1 = (Fin.last m).1
    rw [h1]; simp
  have hH_const_right : ((Δ[1] : SSet.{u}) ◁ i) ≫ H =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ i := by
    ext V p
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    have h2 : (SSet.stdSimplex.objEquiv (i.app V p.2).1).toOrderHom t = Fin.last m := rfl
    change ((if (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0
        then (SSet.stdSimplex.objEquiv (i.app V p.2).1).toOrderHom t else Fin.last m) : Fin (m + 1)).1 =
      (Fin.last m).1
    rw [h2]; simp
  have hret : RetractArrow i sq.ι :=
    { i := Arrow.homMk sTop sBot (by
        change sTop ≫ sq.ι = i ≫ sBot
        dsimp only [sTop, sBot]
        rw [Category.assoc, sq.inl_ι]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          ext V x
          rw [hδ1]; rfl
        · change CartesianMonoidalCategory.lift (SSet.stdSimplex.δ 1) (𝟙 Δ[0]) ≫
            ((Δ[1] : SSet.{u}) ◁ i) ≫ CartesianMonoidalCategory.snd Δ[1] U.toSSet = i ≫ 𝟙 U.toSSet
          simp only [CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
            Category.id_comp, Category.comp_id])
      r := Arrow.homMk rTop H (by
        change rTop ≫ i = sq.ι ≫ H
        apply sq.isPushout.hom_ext
        · rw [← Category.assoc, ← Category.assoc, sq.inl_ι]
          change (sq.inl ≫ rTop) ≫ i = ((Δ[1] : SSet.{u}) ◁ i) ≫ H
          rw [hH_const_right]
          exact congrArg (· ≫ i) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [← Category.assoc, ← Category.assoc, sq.inr_ι]
          change (sq.inr ≫ rTop) ≫ i = ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ U.toSSet) ≫ H
          rw [hH_const_left]
          exact congrArg (· ≫ i) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      retract := by
        apply Arrow.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · change sBot ≫ H = 𝟙 U.toSSet
          ext V x
          apply Subtype.ext
          apply SSet.stdSimplex.objEquiv.injective
          ext t
          change ((if (0 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv x.1).toOrderHom t else Fin.last m) : Fin (m + 1)).1 =
            ((SSet.stdSimplex.objEquiv x.1).toOrderHom t).1
          simp }
  exact (UnderSliceBasepointAnodyne.rightAnodyneExtensions).of_retract hret hsqR

/-- The last vertex `Fin.last m : Δ[0] ⟶ Δ[m]` is in `rightAnodyneExtensions`. -/
lemma lastVertex_mem_rightAnodyneExtensions (m : ℕ) :
    UnderSliceBasepointAnodyne.rightAnodyneExtensions
      (endpointVertex (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last m))) := by
  have h := rightAnodyne_lastVertex_of_contractible_subcomplex (m := m) (⊤ : (Δ[m] : SSet.{u}).Subcomplex)
    trivial (fun _ _ _ _ ↦ trivial)
  let e : ((⊤ : (Δ[m] : SSet.{u}).Subcomplex).toSSet : SSet.{u}) ≅ Δ[m] :=
    { hom := (⊤ : (Δ[m] : SSet.{u}).Subcomplex).ι
      inv := { app := fun _ ↦ TypeCat.ofHom fun x ↦ ⟨x, trivial⟩, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := by ext V ⟨x, _⟩; rfl
      inv_hom_id := by ext V x; rfl }
  have hcomp : endpointVertex (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last m)) =
      endpointVertex ((⊤ : (Δ[m] : SSet.{u}).Subcomplex).toSSet : SSet.{u})
        ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last m), trivial⟩ ≫ e.hom := by
    ext V x; rfl
  rw [hcomp]
  exact (UnderSliceBasepointAnodyne.rightAnodyneExtensions).comp_mem _ _ h
    (fun _ _ _ _ ↦ ⟨fun {f g} sq ↦ ⟨⟨{
      l := e.inv ≫ f
      fac_left := by simp
      fac_right := by rw [Category.assoc, sq.w, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }⟩⟩⟩)

/-- The last vertex `Fin.last (n + 1)` included into an inner horn `Λ[n + 1, k]` (`0 < k < n + 1`)
belongs to `rightAnodyneExtensions`. -/
theorem innerHorn_lastVertex_mem_rightAnodyneExtensions {n : ℕ} {k : Fin (n + 2)}
    (hk0 : 0 < k) (hkn : k < Fin.last (n + 1)) :
    UnderSliceBasepointAnodyne.rightAnodyneExtensions
      (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u})
        ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨⟨0, ne_of_lt hk0⟩, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff]
          intro t
          simp only [Finset.mem_compl, Finset.mem_singleton]
          intro ht
          have hval : n + 1 = 0 := congrArg Fin.val ht
          omega⟩) := by
  classical
  let U : (Δ[n + 1] : SSet.{u}).Subcomplex :=
    ⨆ (j : {j : Fin (n + 2) // j ≠ k ∧ j ≠ Fin.last (n + 1)}), SSet.stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 2)))
  have hU_le : U ≤ SSet.horn (n + 1) k := by
    refine iSup_le fun j ↦ ?_
    rw [SSet.horn_eq_iSup]
    exact le_iSup (fun j' : {j' : Fin (n + 2) // j' ≠ k} ↦ SSet.stdSimplex.face ({j'.1}ᶜ : Finset _)) ⟨j.1, j.2.1⟩
  have h0neLast : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hlastU : SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) ∈ U.obj (op ⦋0⦌) := by
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨⟨0, ne_of_lt hk0, h0neLast⟩, ?_⟩
    rw [SSet.stdSimplex.mem_face_iff]
    intro t
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro ht
    have hval : n + 1 = 0 := congrArg Fin.val ht
    omega
  have hU_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions
      (endpointVertex (U.toSSet : SSet.{u}) ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hlastU⟩) := by
    refine rightAnodyne_lastVertex_of_contractible_subcomplex U hlastU fun V α β hβ ↦ ?_
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hβ ⊢
    rcases hβ with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [SSet.stdSimplex.mem_face_iff] at hj ⊢
    intro t
    simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
    intro ht
    change (if (SSet.stdSimplex.objEquiv α).toOrderHom t = 0
        then (SSet.stdSimplex.objEquiv β).toOrderHom t else Fin.last (n + 1)) = j.1 at ht
    by_cases hα : (SSet.stdSimplex.objEquiv α).toOrderHom t = 0
    · simp only [hα, ↓reduceIte] at ht
      exact hj t ht
    · simp only [hα, ↓reduceIte] at ht
      exact j.2.2 ht.symm
  let k' : Fin (n + 1) := k.castPred (ne_of_lt hkn)
  have hk'0 : 0 < k' := by
    change (0 : ℕ) < k.1
    exact hk0
  have hhorn_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions (SSet.horn.{u} n k').ι :=
    le_llp_rlp rightHornInclusions.{u} _ (horn_ι_mem_rightHornInclusions hk'0)
  have hδLast_val : ∀ (V : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj V) (t : Fin (V.unop.len + 1)),
      ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (Fin.last (n + 1))).app V x)).toOrderHom t).1 =
        ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 := fun V x t ↦ by
    change (Fin.succAbove (Fin.last (n + 1)) ((SSet.stdSimplex.objEquiv x).toOrderHom t)).1 = _
    rw [Fin.succAbove_last]; rfl
  let δLast : (Δ[n] : SSet.{u}) ⟶ Λ[n + 1, k].toSSet :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        ⟨(SSet.stdSimplex.δ (Fin.last (n + 1))).app V x, by
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨⟨Fin.last (n + 1), ne_of_gt hkn⟩, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff]
          intro t
          simp only [Finset.mem_compl, Finset.mem_singleton]
          intro ht
          have hval : ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (Fin.last (n + 1))).app V x)).toOrderHom t).1 = n + 1 :=
            congrArg Fin.val ht
          rw [hδLast_val] at hval
          have hlt : ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 < n + 1 :=
            ((SSet.stdSimplex.objEquiv x).toOrderHom t).isLt
          omega⟩
      naturality := fun V W φ ↦ by
        ext x; apply Subtype.ext
        exact NatTrans.naturality_apply (SSet.stdSimplex.δ (Fin.last (n + 1))) φ x }
  let δLastH : (Λ[n, k'].toSSet : SSet.{u}) ⟶ U.toSSet :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        ⟨(SSet.stdSimplex.δ (Fin.last (n + 1))).app V x.1, by
          have hx : x.1 ∈ (⨆ j : {j : Fin (n + 1) // j ≠ k'}, SSet.stdSimplex.face ({j.1}ᶜ : Finset _)).obj V :=
            (SSet.horn_eq_iSup n k').le V x.2
          rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
          rcases hx with ⟨j, hj⟩
          rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨⟨j.1.castSucc, fun h ↦ j.2 (Fin.ext (by simpa [k'] using congrArg Fin.val h)), Fin.castSucc_ne_last j.1⟩, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff] at hj ⊢
          intro t
          simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
          intro ht
          apply hj t
          apply Fin.ext
          have hval : ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (Fin.last (n + 1))).app V x.1)).toOrderHom t).1 =
              j.1.1 := congrArg Fin.val ht
          rw [hδLast_val] at hval
          exact hval⟩
      naturality := fun V W φ ↦ by
        ext x; apply Subtype.ext
        exact NatTrans.naturality_apply (SSet.stdSimplex.δ (Fin.last (n + 1))) φ x.1 }
  have hcommSq : (SSet.horn.{u} n k').ι ≫ δLast = δLastH ≫ SSet.Subcomplex.homOfLE hU_le := by
    ext V x; rfl
  let cocone : PushoutCocone (SSet.horn.{u} n k').ι δLastH :=
    PushoutCocone.mk δLast (SSet.Subcomplex.homOfLE hU_le) hcommSq
  have hPush : IsPushout (SSet.horn.{u} n k').ι δLastH δLast (SSet.Subcomplex.homOfLE hU_le) := by
    refine IsPushout.of_isColimit (PushoutCocone.isColimitAux' cocone fun s ↦ ?_)
    have hcomm : (SSet.horn.{u} n k').ι ≫ s.inl = δLastH ≫ s.inr := s.condition
    have hmem_or : ∀ (V : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k].toSSet : SSet.{u}).obj V),
        y.1 ∈ U.obj V ∨ ∃ x : (Δ[n] : SSet.{u}).obj V, δLast.app V x = y := by
      intro V y
      have hy : y.1 ∈ (⨆ j : {j : Fin (n + 2) // j ≠ k}, SSet.stdSimplex.face ({j.1}ᶜ : Finset _)).obj V :=
        (SSet.horn_eq_iSup (n + 1) k).le V y.2
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      rcases hy with ⟨j, hj⟩
      by_cases hjl : j.1 = Fin.last (n + 1)
      · right
        rw [hjl, SSet.stdSimplex.mem_face_iff] at hj
        let g : Fin (V.unop.len + 1) →o Fin (n + 1) :=
          ⟨fun t ↦ ⟨((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1, by
              have hne : (SSet.stdSimplex.objEquiv y.1).toOrderHom t ≠ Fin.last (n + 1) := by
                have := hj t
                simp only [Finset.mem_compl, Finset.mem_singleton] at this
                exact this
              have hlt : ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1 < n + 2 :=
                ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).isLt
              have hvalne : ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1 ≠ n + 1 := fun h ↦ hne (Fin.ext h)
              omega⟩,
            fun _ _ h ↦ (SSet.stdSimplex.objEquiv y.1).toOrderHom.monotone h⟩
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk g), ?_⟩
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext t
        exact hδLast_val V _ t
      · left
        rw [Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨⟨j.1, j.2, hjl⟩, hj⟩
    have hδLast_inj : ∀ V, Function.Injective (δLast.app V) := fun V x₁ x₂ h ↦ by
      apply SSet.stdSimplex.objEquiv.injective
      ext t
      have ht := congrArg (fun z ↦ ((SSet.stdSimplex.objEquiv z.1).toOrderHom t).1) h
      simpa [δLast, hδLast_val] using ht
    have hboth : ∀ (V : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k].toSSet : SSet.{u}).obj V)
        (hyU : y.1 ∈ U.obj V) (x : (Δ[n] : SSet.{u}).obj V) (hx : δLast.app V x = y),
        s.inr.app V ⟨y.1, hyU⟩ = s.inl.app V x := by
      intro V y hyU x hx
      have hxH : x ∈ (SSet.horn n k').obj V := by
        rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hyU
        rcases hyU with ⟨j, hj⟩
        rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
        let j' : Fin (n + 1) := j.1.castPred j.2.2
        have hj'ne : j' ≠ k' := fun h ↦ j.2.1 (Fin.ext (by simpa [j', k'] using congrArg Fin.val h))
        refine ⟨⟨j', hj'ne⟩, ?_⟩
        rw [SSet.stdSimplex.mem_face_iff] at hj ⊢
        intro t
        simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
        intro ht
        apply hj t
        apply Fin.ext
        have hval : ((SSet.stdSimplex.objEquiv (δLast.app V x).1).toOrderHom t).1 =
            ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1 :=
          congrArg (fun z ↦ ((SSet.stdSimplex.objEquiv z.1).toOrderHom t).1) hx
        change ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1 = j.1.1
        rw [← hval]
        change ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (Fin.last (n + 1))).app V x)).toOrderHom t).1 = j.1.1
        rw [hδLast_val]
        exact congrArg Fin.val ht
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm V) ⟨x, hxH⟩
      have hδeq : δLastH.app V ⟨x, hxH⟩ = ⟨y.1, hyU⟩ := by
        apply Subtype.ext
        change (δLast.app V x).1 = y.1
        exact congrArg Subtype.val hx
      rw [← hδeq]
      exact hc.symm
    refine ⟨{
      app := fun V ↦ TypeCat.ofHom fun y ↦
        if hyU : y.1 ∈ U.obj V then s.inr.app V ⟨y.1, hyU⟩
        else s.inl.app V ((hmem_or V y).resolve_left hyU).choose
      naturality := fun V W φ ↦ by
        ext y
        dsimp only [types_comp_apply]
        by_cases hyU : y.1 ∈ U.obj V
        · have hyW : ((cocone.pt.map φ) y).1 ∈ U.obj W := U.map φ hyU
          change (if h : ((cocone.pt.map φ) y).1 ∈ U.obj W then s.inr.app W ⟨((cocone.pt.map φ) y).1, h⟩ else _) =
            s.pt.map φ (if h : y.1 ∈ U.obj V then s.inr.app V ⟨y.1, h⟩ else _)
          simp only [hyU, hyW, ↓reduceDIte]
          exact NatTrans.naturality_apply s.inr φ ⟨y.1, hyU⟩
        · change (if h : ((cocone.pt.map φ) y).1 ∈ U.obj W then s.inr.app W ⟨((cocone.pt.map φ) y).1, h⟩
              else s.inl.app W ((hmem_or W ((cocone.pt.map φ) y)).resolve_left h).choose) =
            s.pt.map φ (if h : y.1 ∈ U.obj V then s.inr.app V ⟨y.1, h⟩
              else s.inl.app V ((hmem_or V y).resolve_left h).choose)
          simp only [hyU, ↓reduceDIte]
          let x := ((hmem_or V y).resolve_left hyU).choose
          have hx : δLast.app V x = y := ((hmem_or V y).resolve_left hyU).choose_spec
          have hφx : δLast.app W ((Δ[n] : SSet.{u}).map φ x) = (cocone.pt.map φ) y := by
            rw [← hx]; exact (NatTrans.naturality_apply δLast φ x).symm
          by_cases hyW : ((cocone.pt.map φ) y).1 ∈ U.obj W
          · simp only [hyW, ↓reduceDIte]
            rw [hboth W _ hyW _ hφx]
            exact NatTrans.naturality_apply s.inl φ x
          · simp only [hyW, ↓reduceDIte]
            have heq : ((hmem_or W ((cocone.pt.map φ) y)).resolve_left hyW).choose = (Δ[n] : SSet.{u}).map φ x :=
              hδLast_inj W (((hmem_or W ((cocone.pt.map φ) y)).resolve_left hyW).choose_spec.trans hφx.symm)
            rw [heq]
            exact NatTrans.naturality_apply s.inl φ x }, ?_, ?_, ?_⟩
    · ext V x
      change (if h : (δLast.app V x).1 ∈ U.obj V then _ else _) = s.inl.app V x
      by_cases hyU : (δLast.app V x).1 ∈ U.obj V
      · simp only [hyU, ↓reduceDIte]
        exact hboth V (δLast.app V x) hyU x rfl
      · simp only [hyU, ↓reduceDIte]
        congr 1
        exact hδLast_inj V ((hmem_or V (δLast.app V x)).resolve_left hyU).choose_spec
    · ext V ⟨y, hy⟩
      change (if hyU : y ∈ U.obj V then s.inr.app V ⟨y, hyU⟩ else _) = s.inr.app V ⟨y, hy⟩
      simp only [hy, ↓reduceDIte]
    · intro m hm1 hm2
      ext V y
      change m.app V y = (if hyU : y.1 ∈ U.obj V then s.inr.app V ⟨y.1, hyU⟩
        else s.inl.app V ((hmem_or V y).resolve_left hyU).choose)
      by_cases hyU : y.1 ∈ U.obj V
      · simp only [hyU, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hm2 V) ⟨y.1, hyU⟩
      · simp only [hyU, ↓reduceDIte]
        let x := ((hmem_or V y).resolve_left hyU).choose
        have hx : δLast.app V x = y := ((hmem_or V y).resolve_left hyU).choose_spec
        change m.app V y = s.inl.app V x
        rw [← hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 V) x
  have hU_to_H : UnderSliceBasepointAnodyne.rightAnodyneExtensions (SSet.Subcomplex.homOfLE hU_le) :=
    UnderSliceBasepointAnodyne.rightAnodyneExtensions.of_isPushout hPush.flip hhorn_RA
  have hcomp : endpointVertex (Λ[n + 1, k].toSSet : SSet.{u})
        ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hU_le _ hlastU⟩ =
      endpointVertex (U.toSSet : SSet.{u}) ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), hlastU⟩ ≫
        SSet.Subcomplex.homOfLE hU_le := by
    ext V x; rfl
  rw [hcomp]
  exact UnderSliceBasepointAnodyne.rightAnodyneExtensions.comp_mem _ _ hU_RA hU_to_H

private lemma isWLocalizationEquivalence_allEdges_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) e.hom (fun _ _ ↦ trivial) :=
  isWLocalizationEquivalence_of_iso e (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

private lemma isWLocalizationEquivalence_allEdges_comp {X Y Z : SSet.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial))
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial) :=
  isWLocalizationEquivalence_comp (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hf hg

private lemma isWLocalizationEquivalence_allEdges_of_comp_right {X Y Z : SSet.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial))
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial) := by
  intro Q
  have h1 := hg Q
  have h2 := hfg Q
  have hfac :
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges Y) (WY := allEdges Z) g (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Y) f (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Z) (f ≫ g) (fun _ _ ↦ trivial) Q :=
    (relativeInternalHomPrecompQCatOfMarking_comp (WX := allEdges X) (WY := allEdges Y) (WZ := allEdges Z)
      f (fun _ _ ↦ trivial) g (fun _ _ ↦ trivial) Q).symm
  exact IsBicategoricalEquivalence.of_comp_left h1 (by rw [hfac]; exact h2)

/-- Strict extension of any left fibration along an inner horn inclusion `Λ[n + 1, k] ↪ Δ[n + 1]`
(`0 < k < n + 1`). -/
theorem innerHorn_leftFibration_strict_extension {n : ℕ} {k : Fin (n + 2)}
    (hk0 : 0 < k) (hkn : k < Fin.last (n + 1))
    {E : SSet.{u}} (p : E ⟶ (Λ[n + 1, k].toSSet : SSet.{u})) [LeftFibration p] :
    ∃ (F : SSet.{u}) (q : F ⟶ Δ[n + 1]), LeftFibration q ∧
      ∃ e : pullback (SSet.horn.{u} (n + 1) k).ι q ≅ E,
        e.hom ≫ p = pullback.fst (SSet.horn.{u} (n + 1) k).ι q := by
  let ι := (SSet.horn.{u} (n + 1) k).ι
  let M := UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ι)
  let j : E ⟶ M := UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ι)
  let q₀ : M ⟶ Δ[n + 1] := UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ι)
  have hj_LA : leftAnodyneExtensions j := UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne (p ≫ ι)
  have hjq₀ : j ≫ q₀ = p ≫ ι := UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p ≫ ι)
  have : LeftFibration q₀ := inferInstance
  let c : E ⟶ pullback ι q₀ := pullback.lift p j hjq₀.symm
  have hc_fst : c ≫ pullback.fst ι q₀ = p := pullback.lift_fst _ _ _
  have hc_snd : c ≫ pullback.snd ι q₀ = j := pullback.lift_snd _ _ _
  obtain ⟨F, q, hq, e, he⟩ := leftFibration_realign_of_fiberwise_equiv ι p q₀ c hc_fst (by
    intro a
    let v : Fin (n + 2) := SSet.stdSimplex.obj₀Equiv a.1
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := by
      apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
      change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
      rw [HomotopicalAlgebra.fibration_iff]
      intro K L f _
      exact ⟨fun {g h} _ ↦ ⟨⟨{
        l := SSet.stdSimplex.isTerminalObj₀.from L
        fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩
    have : LeftFibration (pullback.fst ι q₀) := leftFibration_of_isPullback (IsPullback.of_hasPullback ι q₀)
    have : LeftFibration (pullback.fst (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ p)
    have : LeftFibration (pullback.fst (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) (pullback.fst ι q₀)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ (pullback.fst ι q₀))
    have : SSet.KanComplex (pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p) :=
      kanComplex_of_leftFibration (pullback.fst _ p)
    have : SSet.KanComplex (pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) (pullback.fst ι q₀)) :=
      kanComplex_of_leftFibration (pullback.fst _ (pullback.fst ι q₀))
    let fibMap : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p ⟶
        pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) (pullback.fst ι q₀) :=
      pullback.lift (pullback.fst _ p) (pullback.snd _ p ≫ c) (by rw [Category.assoc, hc_fst, pullback.condition])
    refine isBicategoricalEquivalence_of_allEdges_isWLocalizationEquivalence_kanComplex fibMap ?_
    by_cases hv : v < Fin.last (n + 1)
    · let s : (Δ[v.1] : SSet.{u}) ⟶ Δ[n + 1] := sieveIncl n v
      let sH : (Δ[v.1] : SSet.{u}) ⟶ Λ[n + 1, k].toSSet :=
        { app := fun V ↦ TypeCat.ofHom fun x ↦
            ⟨s.app V x, by
              rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
              refine ⟨⟨Fin.last (n + 1), ne_of_gt hkn⟩, ?_⟩
              rw [SSet.stdSimplex.mem_face_iff]
              intro t
              simp only [Finset.mem_compl, Finset.mem_singleton]
              intro ht
              have hle : ((SSet.stdSimplex.objEquiv (s.app V x)).toOrderHom t).1 ≤ v.1 :=
                Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv x).toOrderHom t).isLt
              have heq : ((SSet.stdSimplex.objEquiv (s.app V x)).toOrderHom t).1 = n + 1 :=
                congrArg Fin.val ht
              have hvlt : v.1 < n + 1 := hv
              omega⟩
          naturality := fun V W φ ↦ by ext x; apply Subtype.ext; exact NatTrans.naturality_apply s φ x }
      have hsH_ι : sH ≫ ι = s := by ext V x; rfl
      let lastV : (Δ[0] : SSet.{u}) ⟶ Δ[v.1] :=
        endpointVertex (Δ[v.1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last v.1))
      have hlastV_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions lastV :=
        lastVertex_mem_rightAnodyneExtensions v.1
      have hlastV_sH : lastV ≫ sH = endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a := by
        ext V x
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext t
        have h1 : (SSet.stdSimplex.objEquiv (sH.app V (lastV.app V x)).1).toOrderHom t = v := by
          apply Fin.ext; rfl
        have h2 : (SSet.stdSimplex.objEquiv ((endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a).app V x).1).toOrderHom t = v := by
          change (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj ⦋n + 1⦌).map _ a.1)).toOrderHom t =
            SSet.stdSimplex.obj₀Equiv a.1
          rfl
        exact congrArg Fin.val (h1.trans h2.symm)
      have hjv_LA : leftAnodyneExtensions
          (pullback.lift (pullback.fst s (j ≫ q₀)) (pullback.snd s (j ≫ q₀) ≫ j)
            (by rw [Category.assoc, pullback.condition]) :
            pullback s (j ≫ q₀) ⟶ pullback s q₀) :=
        leftAnodyneExtensions_pullback_of_isLeftSieve s (sieveIncl_isLeftSieve n v) hj_LA q₀
      have hjv_loc := isWLocalizationEquivalence_allEdges_of_leftAnodyne _ hjv_LA
      let eE : pullback sH p ≅ pullback s (j ≫ q₀) :=
        { hom := pullback.lift (pullback.fst sH p) (pullback.snd sH p)
            (by rw [hjq₀, ← Category.assoc, ← hsH_ι, ← Category.assoc, pullback.condition])
          inv := pullback.lift (pullback.fst s (j ≫ q₀)) (pullback.snd s (j ≫ q₀))
            (by
              apply (cancel_mono ι).1
              rw [Category.assoc, hsH_ι, Category.assoc, ← hjq₀, pullback.condition])
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let eM : pullback sH (pullback.fst ι q₀) ≅ pullback s q₀ :=
        { hom := pullback.lift (pullback.fst sH (pullback.fst ι q₀))
            (pullback.snd sH (pullback.fst ι q₀) ≫ pullback.snd ι q₀)
            (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hsH_ι,
              ← Category.assoc, pullback.condition])
          inv := pullback.lift (pullback.fst s q₀)
            (pullback.lift (pullback.fst s q₀ ≫ sH) (pullback.snd s q₀)
              (by rw [Category.assoc, hsH_ι, pullback.condition]))
            (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext <;> simp [pullback.condition]
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let cS : pullback sH p ⟶ pullback sH (pullback.fst ι q₀) :=
        pullback.lift (pullback.fst sH p) (pullback.snd sH p ≫ c)
          (by rw [Category.assoc, hc_fst, pullback.condition])
      have hcS_eq : cS ≫ eM.hom = eE.hom ≫
          pullback.lift (pullback.fst s (j ≫ q₀)) (pullback.snd s (j ≫ q₀) ≫ j)
            (by rw [Category.assoc, pullback.condition]) := by
        apply pullback.hom_ext <;> simp [cS, eM, eE, hc_snd]
      have hcS_loc : IsWLocalizationEquivalence (allEdges (pullback sH p))
          (allEdges (pullback sH (pullback.fst ι q₀))) cS (fun _ _ ↦ trivial) := by
        have h1 := isWLocalizationEquivalence_allEdges_of_iso eE
        have h2 := isWLocalizationEquivalence_allEdges_of_iso eM
        have hcomp := isWLocalizationEquivalence_allEdges_comp h1 hjv_loc
        rw [← hcS_eq] at hcomp
        exact isWLocalizationEquivalence_allEdges_of_comp_right hcomp h2
      have hpropE := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
        p hlastV_RA sH
      have hpropM := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
        (pullback.fst ι q₀) hlastV_RA sH
      let eEa : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p ≅ pullback (lastV ≫ sH) p :=
        { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by rw [hlastV_sH, pullback.condition])
          inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by rw [← hlastV_sH, pullback.condition])
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let eMa : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) (pullback.fst ι q₀) ≅
          pullback (lastV ≫ sH) (pullback.fst ι q₀) :=
        { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by rw [hlastV_sH, pullback.condition])
          inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by rw [← hlastV_sH, pullback.condition])
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let inE : pullback (lastV ≫ sH) p ⟶ pullback sH p :=
        pullback.lift (pullback.fst (lastV ≫ sH) p ≫ lastV) (pullback.snd (lastV ≫ sH) p)
          (by rw [Category.assoc, pullback.condition])
      let inM : pullback (lastV ≫ sH) (pullback.fst ι q₀) ⟶ pullback sH (pullback.fst ι q₀) :=
        pullback.lift (pullback.fst (lastV ≫ sH) (pullback.fst ι q₀) ≫ lastV)
          (pullback.snd (lastV ≫ sH) (pullback.fst ι q₀))
          (by rw [Category.assoc, pullback.condition])
      have hsq : eEa.hom ≫ inE ≫ cS = fibMap ≫ eMa.hom ≫ inM := by
        apply pullback.hom_ext <;> simp [eEa, eMa, inE, inM, cS, fibMap]
      have hLHS := isWLocalizationEquivalence_allEdges_comp (isWLocalizationEquivalence_allEdges_of_iso eEa)
        (isWLocalizationEquivalence_allEdges_comp hpropE hcS_loc)
      rw [hsq] at hLHS
      have hRHS_right := isWLocalizationEquivalence_allEdges_comp (isWLocalizationEquivalence_allEdges_of_iso eMa) hpropM
      exact isWLocalizationEquivalence_allEdges_of_comp_right hLHS hRHS_right
    · have hv_eq : v = Fin.last (n + 1) := le_antisymm (Fin.le_last v) (not_lt.mp hv)
      have ha_last : a = ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨⟨0, ne_of_lt hk0⟩, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff]
          intro t
          simp only [Finset.mem_compl, Finset.mem_singleton]
          intro ht
          have hval : n + 1 = 0 := congrArg Fin.val ht
          omega⟩ := by
        apply Subtype.ext
        apply SSet.stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact hv_eq
      have ha_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions
          (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) := by
        rw [ha_last]
        exact innerHorn_lastVertex_mem_rightAnodyneExtensions hk0 hkn
      have hι_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions ι :=
        le_llp_rlp rightHornInclusions.{u} _ (horn_ι_mem_rightHornInclusions hk0)
      have hlast_RA : UnderSliceBasepointAnodyne.rightAnodyneExtensions
          (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) :=
        UnderSliceBasepointAnodyne.rightAnodyneExtensions.comp_mem _ _ ha_RA hι_RA
      have hpropE := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
        p ha_RA (𝟙 (Λ[n + 1, k].toSSet : SSet.{u}))
      have hpropM := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
        q₀ hlast_RA (𝟙 (Δ[n + 1] : SSet.{u}))
      have hj_loc := isWLocalizationEquivalence_allEdges_of_leftAnodyne j hj_LA
      let eE1 : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p ≅
          pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ 𝟙 _) p :=
        { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by rw [Category.comp_id, pullback.condition])
          inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _)
            (by simpa only [Category.comp_id] using
              (pullback.condition (f := endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ 𝟙 _) (g := p)))
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let eE2 : pullback (𝟙 (Λ[n + 1, k].toSSet : SSet.{u})) p ≅ E :=
        { hom := pullback.snd _ p
          inv := pullback.lift p (𝟙 E) (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp [← pullback.condition]
            · simp
          inv_hom_id := by simp }
      let eM1 : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) (pullback.fst ι q₀) ≅
          pullback ((endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) q₀ :=
        { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd ι q₀)
            (by rw [Category.comp_id, Category.assoc, ← pullback.condition, ← Category.assoc,
              pullback.condition, Category.assoc])
          inv := pullback.lift (pullback.fst _ _)
            (pullback.lift (pullback.fst _ _ ≫ endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a)
              (pullback.snd _ _)
              (by
                have hc := pullback.condition (f := (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) (g := q₀)
                simpa only [Category.comp_id, Category.assoc] using hc))
            (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext <;> simp [pullback.condition]
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let eM2 : pullback (𝟙 (Δ[n + 1] : SSet.{u})) q₀ ≅ M :=
        { hom := pullback.snd _ q₀
          inv := pullback.lift q₀ (𝟙 M) (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp [← pullback.condition]
            · simp
          inv_hom_id := by simp }
      let inE : pullback (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ 𝟙 _) p ⟶
          pullback (𝟙 (Λ[n + 1, k].toSSet : SSet.{u})) p :=
        pullback.lift (pullback.fst (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ 𝟙 _) p ≫
          endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a)
        (pullback.snd (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ 𝟙 _) p)
        (by rw [Category.assoc, pullback.condition])
      let inM : pullback ((endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) q₀ ⟶
          pullback (𝟙 (Δ[n + 1] : SSet.{u})) q₀ :=
        pullback.lift (pullback.fst ((endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) q₀ ≫
          (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι))
        (pullback.snd ((endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) q₀)
        (by
          have hc := pullback.condition (f := (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a ≫ ι) ≫ 𝟙 _) (g := q₀)
          simpa only [Category.assoc, Category.comp_id] using hc)
      have hsq : eE1.hom ≫ inE ≫ eE2.hom ≫ j = fibMap ≫ eM1.hom ≫ inM ≫ eM2.hom := by
        have hL : (eE1.hom ≫ inE) ≫ eE2.hom = pullback.snd (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p := by
          dsimp only [eE1, inE, eE2]
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        have hR : (fibMap ≫ eM1.hom) ≫ (inM ≫ eM2.hom) =
            pullback.snd (endpointVertex (Λ[n + 1, k].toSSet : SSet.{u}) a) p ≫ j := by
          dsimp only [fibMap, eM1, inM, eM2]
          rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, Category.assoc, hc_snd]
        rw [← Category.assoc, ← Category.assoc, hL]
        simpa [Category.assoc] using hR.symm
      have hLHS := isWLocalizationEquivalence_allEdges_comp (isWLocalizationEquivalence_allEdges_of_iso eE1)
        (isWLocalizationEquivalence_allEdges_comp hpropE
          (isWLocalizationEquivalence_allEdges_comp (isWLocalizationEquivalence_allEdges_of_iso eE2) hj_loc))
      rw [hsq] at hLHS
      have hRHS_right := isWLocalizationEquivalence_allEdges_comp (isWLocalizationEquivalence_allEdges_of_iso eM1)
        (isWLocalizationEquivalence_allEdges_comp hpropM (isWLocalizationEquivalence_allEdges_of_iso eM2))
      exact isWLocalizationEquivalence_allEdges_of_comp_right hLHS hRHS_right)
  exact ⟨F, q, hq, e, he⟩

end MergedSec43a

section MergedSec43b

set_option backward.isDefEq.respectTransparency true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped MonoidalCategory SSet.modelCategoryQuillen

/-! ## Section 4.3b: Closure of Left-Fibration Strict Extension and Inner-Anodyne Strict Extension -/

/-- Every isomorphism of simplicial sets is a left fibration. -/
lemma leftFibration_of_isIso {A B : SSet.{u}} (e : A ⟶ B) [IsIso e] : LeftFibration e :=
  ⟨fun _ _ _ _ ↦ inferInstance⟩

/-- A morphism `i : X ⟶ Y` has the *strict left-fibration extension property* if it is a
monomorphism and every left fibration `p : E ⟶ X` extends strictly along `i` to a left fibration
`q : F ⟶ Y` whose pullback along `i` is isomorphic to `E` over `X`. -/
def leftFibrationStrictExtension : MorphismProperty SSet.{u} :=
  fun {X Y} i ↦ Mono i ∧
    ∀ (E : SSet.{u}) (p : E ⟶ X) [LeftFibration p],
      ∃ (F : SSet.{u}) (q : F ⟶ Y), LeftFibration q ∧
        ∃ e : pullback i q ≅ E, e.hom ≫ p = pullback.fst i q

/-- Helper: a morphism `q : F ⟶ Y` is a left fibration if every simplex `g : Δ[m] ⟶ Y` factors
through some `f : X ⟶ Y` along which `q` pulls back to a left fibration `p : E ⟶ X`. -/
lemma leftFibration_of_pullback_cover {F Y : SSet.{u}} (q : F ⟶ Y)
    (hcover : ∀ {m : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Y),
      ∃ (X E : SSet.{u}) (f : X ⟶ Y) (p : E ⟶ X) (_ : LeftFibration p)
        (h : E ⟶ F) (_ : IsPullback h p q f) (g' : (Δ[m] : SSet.{u}) ⟶ X),
        g' ≫ f = g) :
    LeftFibration q := by
  refine ⟨fun A B ι hι ↦ ?_⟩
  have hι_orig := hι
  obtain @⟨n, k, hk⟩ := hι
  refine ⟨fun {u g} sq ↦ ?_⟩
  obtain ⟨X, E, f, p, hp, h, hpb, g', hg'⟩ := hcover g
  have hcomm : u ≫ q = (Λ[n + 1, k].ι ≫ g') ≫ f := by
    rw [Category.assoc, hg', sq.w]
  let u' : Λ[n + 1, k].toSSet ⟶ E := hpb.lift u (Λ[n + 1, k].ι ≫ g') hcomm
  have hu'_h : u' ≫ h = u := hpb.lift_fst u (Λ[n + 1, k].ι ≫ g') hcomm
  have hu'_p : u' ≫ p = Λ[n + 1, k].ι ≫ g' := hpb.lift_snd u (Λ[n + 1, k].ι ≫ g') hcomm
  have hsq' : CommSq u' Λ[n + 1, k].ι p g' := ⟨hu'_p⟩
  have : HasLiftingProperty Λ[n + 1, k].ι p := hp.mem Λ[n + 1, k].ι hι_orig
  let l' : (Δ[n + 1] : SSet.{u}) ⟶ E := hsq'.lift
  refine ⟨⟨{
    l := l' ≫ h
    fac_left := by rw [← Category.assoc, hsq'.fac_left, hu'_h]
    fac_right := by rw [Category.assoc, hpb.w, ← Category.assoc, hsq'.fac_right, hg'] }⟩⟩

/-- Helper: verify `IsPullback h p q f` in `SSet` levelwise via existence and uniqueness of
compatible simplices. -/
lemma isPullback_of_app_existsUnique {E F X Y : SSet.{u}}
    {h : E ⟶ F} {p : E ⟶ X} {q : F ⟶ Y} {f : X ⟶ Y}
    (w : h ≫ q = p ≫ f)
    (huniq : ∀ (U : SimplexCategoryᵒᵖ) (y : F.obj U) (x : X.obj U),
      q.app U y = f.app U x → ∃! e : E.obj U, h.app U e = y ∧ p.app U e = x) :
    IsPullback h p q f := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk h p w) ?_
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  have hs_app : ∀ (U : SimplexCategoryᵒᵖ) (z : s.pt.obj U),
      q.app U (s.fst.app U z) = f.app U (s.snd.app U z) := by
    intro U z
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) z
    simpa only [NatTrans.comp_app, types_comp_apply] using hc
  let l : s.pt ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun z ↦ (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose
      naturality := fun U V φ ↦ by
        ext z
        dsimp only [types_comp_apply]
        let eU := (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose
        have hV := (huniq V (s.fst.app V (s.pt.map φ z)) (s.snd.app V (s.pt.map φ z)) (hs_app V _)).choose_spec
        have hU := (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose_spec.1
        change (huniq V (s.fst.app V (s.pt.map φ z)) (s.snd.app V (s.pt.map φ z)) (hs_app V _)).choose =
          E.map φ eU
        refine (hV.2 (E.map φ eU) ⟨?_, ?_⟩).symm
        · rw [NatTrans.naturality_apply h φ eU, hU.1, ← NatTrans.naturality_apply s.fst φ]
        · rw [NatTrans.naturality_apply p φ eU, hU.2, ← NatTrans.naturality_apply s.snd φ] }
  refine ⟨l, ?_, ?_, ?_⟩
  · ext U z
    exact (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose_spec.1.1
  · ext U z
    exact (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose_spec.1.2
  · intro m hm1 hm2
    simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    ext U z
    refine (huniq U (s.fst.app U z) (s.snd.app U z) (hs_app U z)).choose_spec.2 (m.app U z) ⟨?_, ?_⟩
    · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) z
      simpa only [NatTrans.comp_app, types_comp_apply] using hc
    · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U) z
      simpa only [NatTrans.comp_app, types_comp_apply] using hc

/-- Helper: `IsPullback h p q f` yields `pullback f q ≅ E` over `X`. -/
def isoPullbackOfIsPullback {E F X Y : SSet.{u}}
    {h : E ⟶ F} {p : E ⟶ X} {q : F ⟶ Y} {f : X ⟶ Y}
    (hpb : IsPullback h p q f) :
    pullback f q ≅ E :=
  { hom := hpb.lift (pullback.snd f q) (pullback.fst f q) pullback.condition.symm
    inv := pullback.lift p h hpb.w.symm
    hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hpb.lift_snd, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, hpb.lift_fst, Category.id_comp]
    inv_hom_id := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, pullback.lift_snd, Category.id_comp]
      · rw [Category.assoc, hpb.lift_snd, pullback.lift_fst, Category.id_comp] }

lemma isoPullbackOfIsPullback_hom_comp {E F X Y : SSet.{u}}
    {h : E ⟶ F} {p : E ⟶ X} {q : F ⟶ Y} {f : X ⟶ Y}
    (hpb : IsPullback h p q f) :
    (isoPullbackOfIsPullback hpb).hom ≫ p = pullback.fst f q :=
  hpb.lift_snd _ _ _

/-- Helper: `e : pullback f q ≅ E` with `e.hom ≫ p = pullback.fst f q` gives `IsPullback`. -/
lemma isPullback_of_isoPullback {E F X Y : SSet.{u}}
    {f : X ⟶ Y} {q : F ⟶ Y} {p : E ⟶ X}
    (e : pullback f q ≅ E) (he : e.hom ≫ p = pullback.fst f q) :
    IsPullback (e.inv ≫ pullback.snd f q) p q f := by
  have he_inv : p = e.inv ≫ pullback.fst f q := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hw : (e.inv ≫ pullback.snd f q) ≫ q = p ≫ f := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← he_inv]
  refine IsPullback.of_isLimit (c := PullbackCone.mk (e.inv ≫ pullback.snd f q) p hw) ?_
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  refine ⟨pullback.lift s.snd s.fst s.condition.symm ≫ e.hom, ?_, ?_, ?_⟩
  · simp only [PullbackCone.mk_fst]
    rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp, pullback.lift_snd]
  · simp only [PullbackCone.mk_snd]
    rw [Category.assoc, he, pullback.lift_fst]
  · intro m hm1 hm2
    simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    rw [← Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, ← he_inv, hm2]
    · rw [pullback.lift_snd, Category.assoc, hm1]

/-! ### 1. RespectsIso -/

instance leftFibrationStrictExtension_respectsIso :
    leftFibrationStrictExtension.{u}.RespectsIso := by
  refine RespectsIso.of_respects_arrow_iso _ fun {f g} e hf ↦ ?_
  rcases hf with ⟨hmono, hext⟩
  let eL : g.left ≅ f.left := Arrow.leftFunc.mapIso e.symm
  let eR : f.right ≅ g.right := Arrow.rightFunc.mapIso e
  have hg_eq : g.hom = eL.hom ≫ f.hom ≫ eR.hom := by
    have h1 : e.inv.left ≫ f.hom = g.hom ≫ e.inv.right := e.inv.w
    have h2 : e.inv.right ≫ e.hom.right = 𝟙 g.right := congrArg CommaMorphism.right e.inv_hom_id
    change g.hom = e.inv.left ≫ f.hom ≫ e.hom.right
    rw [← Category.assoc, h1, Category.assoc, h2, Category.comp_id]
  have : Mono g.hom := by rw [hg_eq]; infer_instance
  refine ⟨inferInstance, fun E p hp ↦ ?_⟩
  have : LeftFibration eL.hom := leftFibration_of_isIso eL.hom
  have : LeftFibration (p ≫ eL.hom) := leftFibration_comp p eL.hom
  obtain ⟨F, q, hq, eP, heP⟩ := hext E (p ≫ eL.hom)
  have : LeftFibration eR.hom := leftFibration_of_isIso eR.hom
  have : LeftFibration (q ≫ eR.hom) := leftFibration_comp q eR.hom
  refine ⟨F, q ≫ eR.hom, inferInstance, ?_⟩
  have hpb1 : IsPullback (eP.inv ≫ pullback.snd f.hom q) (p ≫ eL.hom) q f.hom :=
    isPullback_of_isoPullback eP heP
  have hpb2 : IsPullback (eP.inv ≫ pullback.snd f.hom q) p (q ≫ eR.hom) g.hom := by
    have hw2 : (eP.inv ≫ pullback.snd f.hom q) ≫ (q ≫ eR.hom) = p ≫ g.hom := by
      rw [← Category.assoc, hpb1.w, Category.assoc, hg_eq, Category.assoc]
    refine IsPullback.of_isLimit (c := PullbackCone.mk (eP.inv ≫ pullback.snd f.hom q) p hw2) ?_
    refine PullbackCone.isLimitAux' _ fun s ↦ ?_
    have hs' : s.fst ≫ q = (s.snd ≫ eL.hom) ≫ f.hom := by
      apply (cancel_mono eR.hom).1
      rw [Category.assoc, s.condition, Category.assoc, Category.assoc, ← hg_eq]
    refine ⟨hpb1.lift s.fst (s.snd ≫ eL.hom) hs', ?_, ?_, ?_⟩
    · simp only [PullbackCone.mk_fst]; exact hpb1.lift_fst _ _ _
    · simp only [PullbackCone.mk_snd]
      apply (cancel_mono eL.hom).1
      rw [Category.assoc]; exact hpb1.lift_snd _ _ _
    · intro m hm1 hm2
      simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
      exact hpb1.hom_ext (by rw [hm1, hpb1.lift_fst]) (by rw [← Category.assoc, hm2, hpb1.lift_snd])
  exact ⟨isoPullbackOfIsPullback hpb2, isoPullbackOfIsPullback_hom_comp hpb2⟩

/-! ### 2. IsStableUnderRetracts -/

instance leftFibrationStrictExtension_isStableUnderRetracts :
    leftFibrationStrictExtension.{u}.IsStableUnderRetracts where
  of_retract {X Y Z W} {f g} h hg := by
    rcases hg with ⟨hmonoG, hextG⟩
    have hretL : h.i.left ≫ h.r.left = 𝟙 X := congrArg CommaMorphism.left h.retract
    have : IsSplitMono h.i.left := ⟨⟨⟨h.r.left, hretL⟩⟩⟩
    have : Mono h.i.left := inferInstance
    have : Mono f := by
      have hw : f ≫ h.i.right = h.i.left ≫ g := h.i.w.symm
      exact mono_of_mono_fac hw
    refine ⟨inferInstance, fun E p hp ↦ ?_⟩
    let E' := pullback h.r.left p
    let p' : E' ⟶ Z := pullback.fst h.r.left p
    have : LeftFibration p' := leftFibration_of_isPullback (IsPullback.of_hasPullback h.r.left p)
    obtain ⟨F', q', hq', e', he'⟩ := hextG E' p'
    let F := pullback h.i.right q'
    let q : F ⟶ Y := pullback.fst h.i.right q'
    have : LeftFibration q := leftFibration_of_isPullback (IsPullback.of_hasPullback h.i.right q')
    refine ⟨F, q, inferInstance, ?_⟩
    have hpb_g : IsPullback (e'.inv ≫ pullback.snd g q') p' q' g := isPullback_of_isoPullback e' he'
    have hw_i : h.i.left ≫ g = f ≫ h.i.right := h.i.w
    have hcond_toE : (pullback.snd f q ≫ pullback.snd h.i.right q') ≫ q' =
        (pullback.fst f q ≫ h.i.left) ≫ g := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← pullback.condition,
        Category.assoc, ← hw_i, Category.assoc]
    let toE' : pullback f q ⟶ E' :=
      hpb_g.lift (pullback.snd f q ≫ pullback.snd h.i.right q') (pullback.fst f q ≫ h.i.left) hcond_toE
    let toE : pullback f q ⟶ E := toE' ≫ pullback.snd h.r.left p
    let liftE : E ⟶ E' := pullback.lift (p ≫ h.i.left) (𝟙 E) (by rw [Category.assoc, hretL, Category.comp_id, Category.id_comp])
    let fromE : E ⟶ pullback f q :=
      pullback.lift p
        (pullback.lift (p ≫ f) (liftE ≫ e'.inv ≫ pullback.snd g q') (by
          have h1 : liftE ≫ (e'.inv ≫ pullback.snd g q') ≫ q' = p ≫ h.i.left ≫ g := by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc e'.inv, ← he',
              ← Category.assoc e'.inv, e'.inv_hom_id, Category.id_comp, ← Category.assoc,
              pullback.lift_fst, Category.assoc]
          rw [Category.assoc, ← hw_i, ← h1]; simp only [Category.assoc]))
        (by rw [pullback.lift_fst])
    refine ⟨{
      hom := toE
      inv := fromE
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.id_comp]
          dsimp only [toE, fromE]
          rw [pullback.lift_fst, Category.assoc, ← pullback.condition, ← Category.assoc,
            hpb_g.lift_snd, Category.assoc, hretL, Category.comp_id]
        · rw [Category.assoc, Category.id_comp]
          apply pullback.hom_ext
          · dsimp only [toE, fromE]
            rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, ← Category.assoc]
            have hp_toE : toE ≫ p = pullback.fst f q := by
              dsimp only [toE]
              rw [Category.assoc, ← pullback.condition, ← Category.assoc, hpb_g.lift_snd,
                Category.assoc, hretL, Category.comp_id]
            rw [hp_toE, pullback.condition]
          · dsimp only [toE, fromE]
            rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
            have hp_toE : toE ≫ p = pullback.fst f q := by
              dsimp only [toE]
              rw [Category.assoc, ← pullback.condition, ← Category.assoc, hpb_g.lift_snd,
                Category.assoc, hretL, Category.comp_id]
            have h_eq : toE ≫ liftE = toE' := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp_toE, hpb_g.lift_snd]
              · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
            rw [← Category.assoc toE, h_eq, hpb_g.lift_fst]
      inv_hom_id := by
        dsimp only [toE, fromE]
        have h_eq : fromE ≫ toE' = liftE := by
          apply hpb_g.hom_ext
          · rw [Category.assoc, hpb_g.lift_fst, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]
          · rw [Category.assoc, hpb_g.lift_snd, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
        rw [← Category.assoc, h_eq, pullback.lift_snd] }, ?_⟩
    dsimp only [toE]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hpb_g.lift_snd,
      Category.assoc, hretL, Category.comp_id]

/-! ### 3. IsStableUnderCoproducts -/

/-- Surjectivity of a coproduct cocone in `SSet`. -/
lemma sset_coproduct_app_jointly_surjective {J : Type u} (X : Discrete J ⥤ SSet.{u})
    (c : Cocone X) (hc : IsColimit c) (U : SimplexCategoryᵒᵖ) (x : c.pt.obj U) :
    ∃ (j : J) (y : (X.obj ⟨j⟩).obj U), (c.ι.app ⟨j⟩).app U y = x := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
  have hcU : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
  obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit hcU x
  exact ⟨j, y, hy⟩

/-- Disjointness and injectivity of a coproduct cocone in `SSet`. -/
lemma sset_coproduct_app_injective_and_disjoint {J : Type u} (X : Discrete J ⥤ SSet.{u})
    (c : Cocone X) (hc : IsColimit c) (U : SimplexCategoryᵒᵖ)
    {j₁ j₂ : J} {y₁ : (X.obj ⟨j₁⟩).obj U} {y₂ : (X.obj ⟨j₂⟩).obj U}
    (h : (c.ι.app ⟨j₁⟩).app U y₁ = (c.ι.app ⟨j₂⟩).app U y₂) :
    ∃ hj : j₁ = j₂, hj ▸ y₁ = y₂ := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
  have hcU : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
  let s : Cocone (X ⋙ ev) :=
    { pt := Σ j : J, (X.obj ⟨j⟩).obj U
      ι := Discrete.natTrans fun ⟨j⟩ ↦ TypeCat.ofHom fun y ↦ ⟨j, y⟩ }
  have hdesc := hcU.fac s
  have h1 : (hcU.desc s) ((c.ι.app ⟨j₁⟩).app U y₁) = (⟨j₁, y₁⟩ : Σ j : J, (X.obj ⟨j⟩).obj U) := by
    have := ConcreteCategory.congr_hom (hdesc ⟨j₁⟩) y₁
    exact this
  have h2 : (hcU.desc s) ((c.ι.app ⟨j₂⟩).app U y₂) = (⟨j₂, y₂⟩ : Σ j : J, (X.obj ⟨j⟩).obj U) := by
    have := ConcreteCategory.congr_hom (hdesc ⟨j₂⟩) y₂
    exact this
  rw [h] at h1
  have hpair : (⟨j₁, y₁⟩ : Σ j : J, (X.obj ⟨j⟩).obj U) = ⟨j₂, y₂⟩ := h1.symm.trans h2
  cases hpair
  exact ⟨rfl, rfl⟩

instance leftFibrationStrictExtension_isStableUnderCoproducts :
    leftFibrationStrictExtension.{u}.IsStableUnderCoproducts.{u} where
  isStableUnderCoproductsOfShape J :=
    { condition := fun X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ ↦ by
        have hmono : Mono φ := by
          have : ∀ U, Mono (φ.app U) := fun U ↦ (CategoryTheory.mono_iff_injective _).2 fun x₁ x₂ h ↦ by
            obtain ⟨j₁, y₁, rfl⟩ := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U x₁
            obtain ⟨j₂, y₂, rfl⟩ := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U x₂
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ ⟨j₁⟩) U) y₁
            have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ ⟨j₂⟩) U) y₂
            simp only [NatTrans.comp_app, types_comp_apply] at h1 h2
            rw [h1, h2] at h
            obtain ⟨rfl, hy⟩ := sset_coproduct_app_injective_and_disjoint X₂ c₂ h₂ U h
            have : Mono (f.app ⟨j₁⟩) := (hf ⟨j₁⟩).1
            have hinj := (CategoryTheory.mono_iff_injective ((f.app ⟨j₁⟩).app U)).1 inferInstance
            exact congrArg ((c₁.ι.app ⟨j₁⟩).app U) (hinj hy)
          exact NatTrans.mono_of_mono_app φ
        refine ⟨hmono, fun E p hp ↦ ?_⟩
        let Ej (j : J) : SSet.{u} := pullback (c₁.ι.app ⟨j⟩) p
        let pj (j : J) : Ej j ⟶ X₁.obj ⟨j⟩ := pullback.fst (c₁.ι.app ⟨j⟩) p
        have hpj (j : J) : LeftFibration (pj j) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback (c₁.ι.app ⟨j⟩) p)
        have hex (j : J) := (hf ⟨j⟩).2 (Ej j) (pj j)
        let Fj (j : J) : SSet.{u} := (hex j).choose
        let qj (j : J) : Fj j ⟶ X₂.obj ⟨j⟩ := (hex j).choose_spec.choose
        have hqj (j : J) : LeftFibration (qj j) := (hex j).choose_spec.choose_spec.1
        let ej (j : J) : pullback (f.app ⟨j⟩) (qj j) ≅ Ej j := (hex j).choose_spec.choose_spec.2.choose
        have hej (j : J) : (ej j).hom ≫ pj j = pullback.fst (f.app ⟨j⟩) (qj j) :=
          (hex j).choose_spec.choose_spec.2.choose_spec
        let F := ∐ Fj
        let q : F ⟶ c₂.pt := Sigma.desc fun j ↦ qj j ≫ c₂.ι.app ⟨j⟩
        have hpb_j : ∀ j : J, IsPullback (Sigma.ι Fj j) (qj j) q (c₂.ι.app ⟨j⟩) := by
          intro j
          refine isPullback_of_app_existsUnique (by simp [q]) fun U y x hyx ↦ ?_
          obtain ⟨j', y', rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Fj)
            (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U y
          change q.app U ((Sigma.ι Fj j').app U y') = _ at hyx
          have hq_app : q.app U ((Sigma.ι Fj j').app U y') = (c₂.ι.app ⟨j'⟩).app U ((qj j').app U y') := by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_comp_desc (fun j ↦ qj j ≫ c₂.ι.app ⟨j⟩) j') U) y'
            simpa only [NatTrans.comp_app, types_comp_apply] using this
          rw [hq_app] at hyx
          obtain ⟨rfl, hqx⟩ := sset_coproduct_app_injective_and_disjoint X₂ c₂ h₂ U hyx
          refine ⟨y', ⟨rfl, hqx⟩, fun z ⟨hz1, _⟩ ↦ ?_⟩
          obtain ⟨_, hz⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor Fj)
            (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U hz1
          exact hz
        have hq_lf : LeftFibration q := by
          refine leftFibration_of_pullback_cover q fun {m} g ↦ ?_
          obtain ⟨j, x, hx⟩ := sset_coproduct_app_jointly_surjective X₂ c₂ h₂ (op ⦋m⦌) (SSet.yonedaEquiv g)
          refine ⟨X₂.obj ⟨j⟩, Fj j, c₂.ι.app ⟨j⟩, qj j, hqj j, Sigma.ι Fj j, hpb_j j, SSet.yonedaEquiv.symm x, ?_⟩
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
        let hEj (j : J) : Ej j ⟶ F := (ej j).inv ≫ pullback.snd (f.app ⟨j⟩) (qj j) ≫ Sigma.ι Fj j
        have hEj_q (j : J) : hEj j ≫ q = pj j ≫ c₁.ι.app ⟨j⟩ ≫ φ := by
          dsimp only [hEj, q]
          rw [Category.assoc, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc (pullback.snd _ _),
            ← pullback.condition, Category.assoc, ← hφ ⟨j⟩, ← Category.assoc (pullback.fst _ _),
            ← hej j]
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        let cE : Cocone (Discrete.functor Ej) :=
          { pt := E
            ι := Discrete.natTrans fun ⟨j⟩ ↦ pullback.snd (c₁.ι.app ⟨j⟩) p }
        have hcE : IsColimit cE := by
          refine IsColimit.mk (fun s ↦
            { app := fun U ↦ TypeCat.ofHom fun e ↦
                let hex := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U (p.app U e)
                let j := hex.choose
                let x := hex.choose_spec.choose
                have hx : (c₁.ι.app ⟨j⟩).app U x = p.app U e := hex.choose_spec.choose_spec
                let z : (Ej j).obj U := SSet.yonedaEquiv
                  (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (by
                    apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]))
                (s.ι.app ⟨j⟩).app U z
              naturality := fun U V ψ ↦ by
                ext e
                dsimp only [types_comp_apply]
                let hexU := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U (p.app U e)
                let hexV := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ V (p.app V (E.map ψ e))
                have hnat_p := NatTrans.naturality_apply p ψ e
                have hnat_c := NatTrans.naturality_apply (c₁.ι.app ⟨hexU.choose⟩) ψ hexU.choose_spec.choose
                have heq_c : (c₁.ι.app ⟨hexV.choose⟩).app V hexV.choose_spec.choose =
                    (c₁.ι.app ⟨hexU.choose⟩).app V ((X₁.obj ⟨hexU.choose⟩).map ψ hexU.choose_spec.choose) :=
                  hexV.choose_spec.choose_spec.trans (hnat_p.trans
                    ((congrArg (c₁.pt.map ψ) hexU.choose_spec.choose_spec.symm).trans hnat_c.symm))
                obtain ⟨hj, hx⟩ := sset_coproduct_app_injective_and_disjoint X₁ c₁ h₁ V heq_c
                let jU := hexU.choose
                let jV := hexV.choose
                let xU := hexU.choose_spec.choose
                let xV := hexV.choose_spec.choose
                have hxU : (c₁.ι.app ⟨jU⟩).app U xU = p.app U e := hexU.choose_spec.choose_spec
                have hxV : (c₁.ι.app ⟨jV⟩).app V xV = p.app V (E.map ψ e) := hexV.choose_spec.choose_spec
                let zU : (Ej jU).obj U := SSet.yonedaEquiv
                  (pullback.lift (SSet.yonedaEquiv.symm xU) (SSet.yonedaEquiv.symm e) (by
                    apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxU]))
                let zV : (Ej jV).obj V := SSet.yonedaEquiv
                  (pullback.lift (SSet.yonedaEquiv.symm xV) (SSet.yonedaEquiv.symm (E.map ψ e)) (by
                    apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxV]))
                change (s.ι.app ⟨jV⟩).app V zV = s.pt.map ψ ((s.ι.app ⟨jU⟩).app U zU)
                have hns := NatTrans.naturality_apply (s.ι.app ⟨jU⟩) ψ zU
                change (s.ι.app ⟨jU⟩).app V ((Ej jU).map ψ zU) = s.pt.map ψ ((s.ι.app ⟨jU⟩).app U zU) at hns
                rw [← hns]
                suffices ∀ (j₁ : J) (x₁ : (X₁.obj ⟨j₁⟩).obj V)
                    (hx₁ : (c₁.ι.app ⟨j₁⟩).app V x₁ = p.app V (E.map ψ e))
                    (hj₁ : j₁ = jU) (hx₁_eq : hj₁ ▸ x₁ = (X₁.obj ⟨jU⟩).map ψ xU),
                    (s.ι.app ⟨j₁⟩).app V (SSet.yonedaEquiv
                      (pullback.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm (E.map ψ e)) (by
                        apply SSet.yonedaEquiv.injective
                        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx₁]))) =
                    (s.ι.app ⟨jU⟩).app V ((Ej jU).map ψ zU) from this jV xV hxV hj hx
                rintro _ x₁ hx₁ rfl hx₁_eq
                dsimp only at hx₁_eq
                apply congrArg ((s.ι.app ⟨jU⟩).app V)
                apply SSet.yonedaEquiv.symm.injective
                apply pullback.hom_ext
                · apply SSet.yonedaEquiv.injective
                  rw [Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply,
                    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                  have h2 : (pullback.fst (c₁.ι.app ⟨jU⟩) p).app V ((Ej jU).map ψ zU) = (X₁.obj ⟨jU⟩).map ψ xU := by
                    rw [NatTrans.naturality_apply (pullback.fst (c₁.ι.app ⟨jU⟩) p) ψ zU]
                    apply congrArg ((X₁.obj ⟨jU⟩).map ψ)
                    dsimp only [zU]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
                  exact hx₁_eq.trans h2.symm
                · apply SSet.yonedaEquiv.injective
                  rw [Equiv.symm_apply_apply, pullback.lift_snd, Equiv.apply_symm_apply,
                    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                  have h2 : (pullback.snd (c₁.ι.app ⟨jU⟩) p).app V ((Ej jU).map ψ zU) = E.map ψ e := by
                    rw [NatTrans.naturality_apply (pullback.snd (c₁.ι.app ⟨jU⟩) p) ψ zU]
                    apply congrArg (E.map ψ)
                    dsimp only [zU]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
                  exact h2.symm })
            (fun s ⟨j⟩ ↦ by
              ext U z
              dsimp only [cE, Discrete.natTrans_app, NatTrans.comp_app, types_comp_apply]
              let e := (pullback.snd (c₁.ι.app ⟨j⟩) p).app U z
              let hex := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U (p.app U e)
              have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := c₁.ι.app ⟨j⟩) (g := p)) U) z
              simp only [NatTrans.comp_app, types_comp_apply] at hc
              have heq_c : (c₁.ι.app ⟨hex.choose⟩).app U hex.choose_spec.choose =
                  (c₁.ι.app ⟨j⟩).app U ((pullback.fst (c₁.ι.app ⟨j⟩) p).app U z) :=
                hex.choose_spec.choose_spec.trans hc.symm
              obtain ⟨hj, hx⟩ := sset_coproduct_app_injective_and_disjoint X₁ c₁ h₁ U heq_c
              let j' := hex.choose
              let x' := hex.choose_spec.choose
              have hx' : (c₁.ι.app ⟨j'⟩).app U x' = p.app U e := hex.choose_spec.choose_spec
              let z' : (Ej j').obj U := SSet.yonedaEquiv
                (pullback.lift (SSet.yonedaEquiv.symm x') (SSet.yonedaEquiv.symm e) (by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx']))
              change (s.ι.app ⟨j'⟩).app U z' = (s.ι.app ⟨j⟩).app U z
              suffices ∀ (j₁ : J) (x₁ : (X₁.obj ⟨j₁⟩).obj U)
                  (hx₁ : (c₁.ι.app ⟨j₁⟩).app U x₁ = p.app U e)
                  (hj₁ : j₁ = j) (hx₁_eq : hj₁ ▸ x₁ = (pullback.fst (c₁.ι.app ⟨j⟩) p).app U z),
                  (s.ι.app ⟨j₁⟩).app U (SSet.yonedaEquiv
                    (pullback.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm e) (by
                      apply SSet.yonedaEquiv.injective
                      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx₁]))) =
                  (s.ι.app ⟨j⟩).app U z from this j' x' hx' hj hx
              rintro j₁ x₁ hx₁ rfl hx₁_eq
              dsimp only at hx₁_eq
              apply congrArg ((s.ι.app ⟨j₁⟩).app U)
              apply SSet.yonedaEquiv.symm.injective
              apply pullback.hom_ext
              · apply SSet.yonedaEquiv.injective
                rw [Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply,
                  SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                exact hx₁_eq
              · apply SSet.yonedaEquiv.injective
                rw [Equiv.symm_apply_apply, pullback.lift_snd, Equiv.apply_symm_apply,
                  SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
            (fun s m hm ↦ by
              ext U e
              let hex := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U (p.app U e)
              let j := hex.choose
              let x := hex.choose_spec.choose
              have hx : (c₁.ι.app ⟨j⟩).app U x = p.app U e := hex.choose_spec.choose_spec
              let z : (Ej j).obj U := SSet.yonedaEquiv
                (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]))
              have hz_snd : (pullback.snd (c₁.ι.app ⟨j⟩) p).app U z = e := by
                dsimp only [z]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
              have hmj := ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨j⟩) U) z
              simp only [cE, Discrete.natTrans_app, NatTrans.comp_app, types_comp_apply, hz_snd] at hmj
              exact hmj)
        let hE : E ⟶ F := hcE.desc { pt := F, ι := Discrete.natTrans fun ⟨j⟩ ↦ hEj j }
        have hE_comp : ∀ j, pullback.snd (c₁.ι.app ⟨j⟩) p ≫ hE = hEj j := fun j ↦ hcE.fac _ ⟨j⟩
        have hE_q : hE ≫ q = p ≫ φ := by
          apply hcE.hom_ext
          intro ⟨j⟩
          change pullback.snd (c₁.ι.app ⟨j⟩) p ≫ hE ≫ q = pullback.snd (c₁.ι.app ⟨j⟩) p ≫ p ≫ φ
          rw [← Category.assoc, hE_comp, hEj_q, ← Category.assoc, pullback.condition, Category.assoc]
        have hpb_E : IsPullback hE p q φ := by
          refine isPullback_of_app_existsUnique hE_q fun U y x hyx ↦ ?_
          obtain ⟨j, x₀, rfl⟩ := sset_coproduct_app_jointly_surjective X₁ c₁ h₁ U x
          obtain ⟨j', y₀, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Fj)
            (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U y
          change q.app U ((Sigma.ι Fj j').app U y₀) = _ at hyx
          have hq_app : q.app U ((Sigma.ι Fj j').app U y₀) = (c₂.ι.app ⟨j'⟩).app U ((qj j').app U y₀) := by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_comp_desc (fun j ↦ qj j ≫ c₂.ι.app ⟨j⟩) j') U) y₀
            simpa only [NatTrans.comp_app, types_comp_apply] using this
          have hφ_app : φ.app U ((c₁.ι.app ⟨j⟩).app U x₀) = (c₂.ι.app ⟨j⟩).app U ((f.app ⟨j⟩).app U x₀) := by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ ⟨j⟩) U) x₀
            simpa only [NatTrans.comp_app, types_comp_apply] using this
          rw [hq_app, hφ_app] at hyx
          obtain ⟨rfl, hqy⟩ := sset_coproduct_app_injective_and_disjoint X₂ c₂ h₂ U hyx.symm
          let zP : (pullback (f.app ⟨j⟩) (qj j)).obj U := SSet.yonedaEquiv
            (pullback.lift (SSet.yonedaEquiv.symm x₀) (SSet.yonedaEquiv.symm y₀) (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact hqy))
          let e₀ : (Ej j).obj U := (ej j).hom.app U zP
          refine ⟨(pullback.snd (c₁.ι.app ⟨j⟩) p).app U e₀, ⟨?_, ?_⟩, fun e' ⟨he'1, he'2⟩ ↦ ?_⟩
          · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hE_comp j) U) e₀
            simp only [NatTrans.comp_app, types_comp_apply] at h1
            rw [h1]
            dsimp only [hEj, e₀]
            have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j).hom_inv_id U) zP
            simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hinv
            change (Sigma.ι Fj j).app U ((pullback.snd (f.app ⟨j⟩) (qj j)).app U
              ((ej j).inv.app U ((ej j).hom.app U zP))) = _
            rw [hinv]
            apply congrArg ((Sigma.ι Fj j).app U)
            dsimp only [zP]
            rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
          · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := c₁.ι.app ⟨j⟩) (g := p)) U) e₀
            simp only [NatTrans.comp_app, types_comp_apply] at h1
            rw [← h1]
            apply congrArg ((c₁.ι.app ⟨j⟩).app U)
            have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hej j) U) zP
            simp only [NatTrans.comp_app, types_comp_apply] at h2
            change (pj j).app U ((ej j).hom.app U zP) = x₀
            rw [h2]
            dsimp only [zP]
            rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
          · obtain ⟨j₂, e₂, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Ej) cE hcE U e'
            have hp2 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := c₁.ι.app ⟨j₂⟩) (g := p)) U) e₂
            simp only [NatTrans.comp_app, types_comp_apply] at hp2
            change p.app U ((pullback.snd (c₁.ι.app ⟨j₂⟩) p).app U e₂) = (c₁.ι.app ⟨j⟩).app U x₀ at he'2
            rw [← hp2] at he'2
            obtain ⟨rfl, hpe⟩ := sset_coproduct_app_injective_and_disjoint X₁ c₁ h₁ U he'2
            apply congrArg ((pullback.snd (c₁.ι.app ⟨j₂⟩) p).app U)
            have he1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hE_comp j₂) U) e₂
            simp only [NatTrans.comp_app, types_comp_apply] at he1
            change hE.app U ((pullback.snd (c₁.ι.app ⟨j₂⟩) p).app U e₂) = (Sigma.ι Fj j₂).app U y₀ at he'1
            rw [he1] at he'1
            dsimp only [hEj] at he'1
            obtain ⟨_, hy2⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor Fj)
              (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U he'1
            have hz_eq : (ej j₂).inv.app U e₂ = zP := by
              apply SSet.yonedaEquiv.symm.injective
              apply pullback.hom_ext
              · apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                have hpf := ConcreteCategory.congr_hom (NatTrans.congr_app (hej j₂) U) ((ej j₂).inv.app U e₂)
                have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j₂).inv_hom_id U) e₂
                simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hpf hinv
                rw [hinv] at hpf
                dsimp only at hpe
                change (pj j₂).app U e₂ = x₀ at hpe
                rw [← hpf, hpe]
                dsimp only [zP]
                rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
              · apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                dsimp only [zP]
                rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
                exact hy2
            have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j₂).inv_hom_id U) e₂
            simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hinv
            rw [← hinv, hz_eq]
        exact ⟨F, q, hq_lf, isoPullbackOfIsPullback hpb_E, isoPullbackOfIsPullback_hom_comp hpb_E⟩ }

/-! ### 4. IsStableUnderCobaseChange (Pushouts along Monomorphisms) -/

/-- Set-theoretic characterization of a pushout along an injection in `Type u`. -/
lemma type_pushout_of_injective {A A' B B' : Type u}
    {g : A ⟶ B} {f : A ⟶ A'} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') (hf : Function.Injective f) :
    Function.Injective f' ∧
    (∀ y : B', (∃ b : B, f' b = y) ∨ (∃ a' : A', g' a' = y ∧ ¬∃ a : A, f a = a')) ∧
    (∀ (b : B) (a' : A'), f' b = g' a' ↔ ∃ a : A, f a = a' ∧ g a = b) ∧
    (∀ (a₁' a₂' : A'), g' a₁' = g' a₂' → (¬∃ a, f a = a₁') → a₁' = a₂') := by
  classical
  let P : Type u := B ⊕ {a' : A' // ¬∃ a : A, f a = a'}
  let inA'_fn : A' → P := fun a' ↦
    if h : ∃ a : A, f a = a' then Sum.inl (g h.choose) else Sum.inr ⟨a', h⟩
  let inB : B ⟶ P := TypeCat.ofHom Sum.inl
  let inA' : A' ⟶ P := TypeCat.ofHom inA'_fn
  have hinA'_app : ∀ a', inA' a' = inA'_fn a' := fun _ ↦ rfl
  have hcomm : g ≫ inB = f ≫ inA' := by
    ext a
    change Sum.inl (g a) = inA'_fn (f a)
    dsimp only [inA'_fn]
    have hex : ∃ a₀ : A, f a₀ = f a := ⟨a, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg Sum.inl (congrArg g (hf hex.choose_spec).symm)
  let cP : PushoutCocone g f := PushoutCocone.mk inB inA' hcomm
  have hcP : IsColimit cP := by
    refine PushoutCocone.isColimitAux' _ fun s ↦ ?_
    let desc_fn : P → s.pt := fun x ↦ match x with
      | Sum.inl b => s.inl b
      | Sum.inr ⟨a', _⟩ => s.inr a'
    let desc : P ⟶ s.pt := TypeCat.ofHom desc_fn
    refine ⟨desc, ?_, ?_, ?_⟩
    · ext b; rfl
    · ext a'
      change desc_fn (inA'_fn a') = s.inr a'
      dsimp only [inA'_fn, desc_fn]
      split_ifs with h
      · have hs := ConcreteCategory.congr_hom s.condition h.choose
        simpa only [types_comp_apply, h.choose_spec] using hs
      · rfl
    · intro m hm1 hm2
      ext x
      rcases x with b | ⟨a', ha'⟩
      · exact ConcreteCategory.congr_hom hm1 b
      · have h := ConcreteCategory.congr_hom hm2 a'
        change m (inA' a') = s.inr a' at h
        have hval : inA' a' = Sum.inr ⟨a', ha'⟩ := by
          rw [hinA'_app]; dsimp only [inA'_fn]; exact dite_eq_right ha'
        rw [hval] at h
        exact h
  let e : B' ≅ P := sq.isColimit.coconePointUniqueUpToIso hcP
  have he_f' : f' ≫ e.hom = inB := sq.isColimit.comp_coconePointUniqueUpToIso_hom hcP WalkingSpan.left
  have he_g' : g' ≫ e.hom = inA' := sq.isColimit.comp_coconePointUniqueUpToIso_hom hcP WalkingSpan.right
  have hf'_app : ∀ b, e.hom (f' b) = Sum.inl b := fun b ↦ ConcreteCategory.congr_hom he_f' b
  have hg'_app : ∀ a', e.hom (g' a') = inA'_fn a' := fun a' ↦ ConcreteCategory.congr_hom he_g' a'
  have he_inj : Function.Injective e.hom := (isIso_iff_bijective e.hom).1 inferInstance |>.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b₁ b₂ h
    have := congrArg e.hom h
    rw [hf'_app, hf'_app] at this
    exact Sum.inl.inj this
  · intro y
    rcases hx : e.hom y with b | ⟨a', ha'⟩
    · left; refine ⟨b, he_inj ?_⟩; rw [hf'_app, hx]
    · right; refine ⟨a', he_inj ?_, ha'⟩
      rw [hg'_app]; dsimp only [inA'_fn]; rw [dite_eq_right ha', hx]
  · intro b a'
    constructor
    · intro h
      have := congrArg e.hom h
      rw [hf'_app, hg'_app] at this
      dsimp only [inA'_fn] at this
      by_cases hex : ∃ a, f a = a'
      · rw [dite_eq_left hex] at this
        exact ⟨hex.choose, hex.choose_spec, (Sum.inl.inj this).symm⟩
      · rw [dite_eq_right hex] at this
        exact nomatch this
    · rintro ⟨a, rfl, rfl⟩
      exact ConcreteCategory.congr_hom sq.w a
  · intro a₁' a₂' h hnot
    have := congrArg e.hom h
    rw [hg'_app, hg'_app] at this
    dsimp only [inA'_fn] at this
    rw [dite_eq_right hnot] at this
    by_cases hex2 : ∃ a, f a = a₂'
    · rw [dite_eq_left hex2] at this
      exact nomatch this
    · rw [dite_eq_right hex2] at this
      exact congrArg Subtype.val (Sum.inr.inj this)

instance leftFibrationStrictExtension_isStableUnderCobaseChange :
    leftFibrationStrictExtension.{u}.IsStableUnderCobaseChange where
  of_isPushout {A A' B B'} {f g f' g'} sq hf := by
    rcases hf with ⟨hmonoF, hextF⟩
    have hf'_mono_app : ∀ U, Function.Injective (f'.app U) := fun U ↦ by
      let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
      have sqU := sq.map ev
      have hinjF : Function.Injective (f.app U) :=
        (CategoryTheory.mono_iff_injective (f.app U)).1 inferInstance
      exact (type_pushout_of_injective sqU hinjF).1
    have : ∀ U, Mono (f'.app U) := fun U ↦ (CategoryTheory.mono_iff_injective _).2 (hf'_mono_app U)
    have : Mono f' := NatTrans.mono_of_mono_app f'
    refine ⟨inferInstance, fun EB pB hpB ↦ ?_⟩
    let EA := pullback g pB
    let pA : EA ⟶ A := pullback.fst g pB
    let hAB : EA ⟶ EB := pullback.snd g pB
    have : LeftFibration pA := leftFibration_of_isPullback (IsPullback.of_hasPullback g pB)
    obtain ⟨FA', qA', hqA', eA, heA⟩ := hextF EA pA
    let hAA' : EA ⟶ FA' := eA.inv ≫ pullback.snd f qA'
    have hpbA' : IsPullback hAA' pA qA' f := isPullback_of_isoPullback eA heA
    have : Mono hAA' := by
      have : Mono (pullback.snd f qA') := pullback.snd_of_mono
      infer_instance
    let FB' := pushout hAB hAA'
    have hq_comm : hAB ≫ pB ≫ f' = hAA' ≫ qA' ≫ g' := by
      rw [← Category.assoc, ← pullback.condition (f := g) (g := pB), Category.assoc, sq.w,
        ← Category.assoc, ← hpbA'.w, Category.assoc]
    let qB' : FB' ⟶ B' := pushout.desc (pB ≫ f') (qA' ≫ g') hq_comm
    have sqE : IsPushout hAB hAA' (pushout.inl hAB hAA') (pushout.inr hAB hAA') :=
      IsPushout.of_hasPushout hAB hAA'
    have hpbB : IsPullback (pushout.inl hAB hAA') pB qB' f' := by
      refine isPullback_of_app_existsUnique (by simp [qB']) fun U y b hyb ↦ ?_
      let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
      have hinjF : Function.Injective (f.app U) := (CategoryTheory.mono_iff_injective (f.app U)).1 inferInstance
      have hinjHA : Function.Injective (hAA'.app U) := (CategoryTheory.mono_iff_injective (hAA'.app U)).1 inferInstance
      have hB' := type_pushout_of_injective (sq.map ev) hinjF
      have hFB' := type_pushout_of_injective (sqE.map ev) hinjHA
      dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB' hFB'
      have hq_inl : ∀ eB, qB'.app U ((pushout.inl hAB hAA').app U eB) = f'.app U (pB.app U eB) := fun eB ↦ by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) eB
        simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
      have hq_inr : ∀ xA', qB'.app U ((pushout.inr hAB hAA').app U xA') = g'.app U (qA'.app U xA') := fun xA' ↦ by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) xA'
        simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
      rcases hFB'.2.1 y with ⟨eB, rfl⟩ | ⟨xA', rfl, hnotA⟩
      · rw [hq_inl] at hyb
        refine ⟨eB, ⟨rfl, hB'.1 hyb⟩, fun eB' ⟨h1, _⟩ ↦ hFB'.1 h1⟩
      · rw [hq_inr] at hyb
        obtain ⟨a, hfa, _⟩ := (hB'.2.2.1 b (qA'.app U xA')).1 hyb.symm
        let eA0 : EA.obj U := SSet.yonedaEquiv
          (hpbA'.lift (SSet.yonedaEquiv.symm xA') (SSet.yonedaEquiv.symm a) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hfa.symm))
        exfalso
        refine hnotA ⟨eA0, ?_⟩
        dsimp only [eA0]
        rw [← SSet.yonedaEquiv_comp, hpbA'.lift_fst, Equiv.apply_symm_apply]
    have hpbA'_out : IsPullback (pushout.inr hAB hAA') qA' qB' g' := by
      refine isPullback_of_app_existsUnique (by simp [qB']) fun U y a' hya' ↦ ?_
      let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
      have hinjF : Function.Injective (f.app U) := (CategoryTheory.mono_iff_injective (f.app U)).1 inferInstance
      have hinjHA : Function.Injective (hAA'.app U) := (CategoryTheory.mono_iff_injective (hAA'.app U)).1 inferInstance
      have hB' := type_pushout_of_injective (sq.map ev) hinjF
      have hFB' := type_pushout_of_injective (sqE.map ev) hinjHA
      dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB' hFB'
      have hq_inl : ∀ eB, qB'.app U ((pushout.inl hAB hAA').app U eB) = f'.app U (pB.app U eB) := fun eB ↦ by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) eB
        simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
      have hq_inr : ∀ xA', qB'.app U ((pushout.inr hAB hAA').app U xA') = g'.app U (qA'.app U xA') := fun xA' ↦ by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) xA'
        simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
      rcases hFB'.2.1 y with ⟨eB, rfl⟩ | ⟨xA', rfl, hnotA⟩
      · rw [hq_inl] at hya'
        obtain ⟨a, hfa, hga⟩ := (hB'.2.2.1 (pB.app U eB) a').1 hya'
        let eA0 : EA.obj U := SSet.yonedaEquiv
          (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm eB) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hga))
        have heA0_fst : pA.app U eA0 = a := by
          dsimp only [eA0, pA]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
        have heA0_snd : hAB.app U eA0 = eB := by
          dsimp only [eA0, hAB]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
        refine ⟨hAA'.app U eA0, ⟨?_, ?_⟩, fun x' ⟨hx1, hx2⟩ ↦ ?_⟩
        · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app sqE.w U) eA0
          simp only [NatTrans.comp_app, types_comp_apply] at hc
          rw [← hc, heA0_snd]
        · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hpbA'.w U) eA0
          simp only [NatTrans.comp_app, types_comp_apply] at hc
          rw [hc, heA0_fst, hfa]
        · obtain ⟨eA1, he1, he2⟩ := (hFB'.2.2.1 eB x').1 hx1.symm
          have hpa1 : pA.app U eA1 = a := by
            apply hinjF
            have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hpbA'.w U) eA1
            simp only [NatTrans.comp_app, types_comp_apply] at hc
            rw [← hc, he1, hx2, hfa]
          have heA_eq : eA1 = eA0 := by
            apply SSet.yonedaEquiv.symm.injective
            apply pullback.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact hpa1.trans heA0_fst.symm
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact he2.trans heA0_snd.symm
          rw [← he1, heA_eq]
      · rw [hq_inr] at hya'
        have hnotF : ¬∃ a : A.obj U, f.app U a = qA'.app U xA' := by
          rintro ⟨a, hfa⟩
          let eA0 : EA.obj U := SSet.yonedaEquiv
            (hpbA'.lift (SSet.yonedaEquiv.symm xA') (SSet.yonedaEquiv.symm a) (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact hfa.symm))
          refine hnotA ⟨eA0, ?_⟩
          dsimp only [eA0]
          rw [← SSet.yonedaEquiv_comp, hpbA'.lift_fst, Equiv.apply_symm_apply]
        have hqa'_eq : qA'.app U xA' = a' := hB'.2.2.2 _ _ hya' hnotF
        refine ⟨xA', ⟨rfl, hqa'_eq⟩, fun x' ⟨hx1, _⟩ ↦ ?_⟩
        exact (hFB'.2.2.2 _ _ hx1.symm hnotA).symm
    have hqB'_lf : LeftFibration qB' := by
      refine leftFibration_of_pullback_cover qB' fun {m} σ ↦ ?_
      let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
      have hinjF : Function.Injective (f.app (op ⦋m⦌)) :=
        (CategoryTheory.mono_iff_injective (f.app (op ⦋m⦌))).1 inferInstance
      have hB' := type_pushout_of_injective (sq.map ev) hinjF
      dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB'
      rcases hB'.2.1 (SSet.yonedaEquiv σ) with ⟨b, hb⟩ | ⟨a', ha', _⟩
      · refine ⟨B, EB, f', pB, hpB, pushout.inl hAB hAA', hpbB, SSet.yonedaEquiv.symm b, ?_⟩
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
      · refine ⟨A', FA', g', qA', hqA', pushout.inr hAB hAA', hpbA'_out, SSet.yonedaEquiv.symm a', ?_⟩
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha']
    exact ⟨FB', qB', hqB'_lf, isoPullbackOfIsPullback hpbB, isoPullbackOfIsPullback_hom_comp hpbB⟩

/-! ### 5. IsStableUnderTransfiniteComposition -/

/-- Filtered colimit of a cartesian natural transformation of left fibrations over a nonempty
linearly ordered diagram `K` is again a left fibration, and every leg square is a pullback. -/
lemma leftFibration_colimit_of_cartesian {K : Type u} [LinearOrder K] [Nonempty K]
    (F G : K ⥤ SSet.{u}) (c : Cocone F) (hc : IsColimit c)
    (p : G ⟶ F) (hp : ∀ k : K, LeftFibration (p.app k))
    (hcart : ∀ {i j : K} (hij : i ≤ j),
      IsPullback (G.map (homOfLE hij)) (p.app i) (p.app j) (F.map (homOfLE hij))) :
    let q : colimit G ⟶ c.pt := colimit.desc G { pt := c.pt, ι := p ≫ c.ι }
    LeftFibration q ∧ ∀ k : K, IsPullback (colimit.ι G k) (p.app k) q (c.ι.app k) := by
  intro q
  have hpb_k : ∀ k : K, IsPullback (colimit.ι G k) (p.app k) q (c.ι.app k) := by
    intro k
    refine isPullback_of_app_existsUnique (by simp [q]) fun U y x hyx ↦ ?_
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
    have hcF : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
    have hcG : IsColimit (ev.mapCocone (colimit.cocone G)) :=
      isColimitOfPreserves ev (colimit.isColimit G)
    obtain ⟨l, yl, hy_eq⟩ := Types.jointly_surjective_of_isColimit hcG y
    dsimp only [ev, Functor.mapCocone_ι_app, evaluation_obj_obj, evaluation_obj_map, colimit.cocone_ι] at hy_eq
    subst hy_eq
    have hq_app : q.app U ((colimit.ι G l).app U yl) = (c.ι.app l).app U ((p.app l).app U yl) := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc { pt := c.pt, ι := p ≫ c.ι } l) U) yl
      simpa only [NatTrans.comp_app, types_comp_apply] using this
    rw [hq_app] at hyx
    obtain ⟨m, hlm, hkm, hm_eq⟩ := (Types.FilteredColimit.isColimit_eq_iff (F ⋙ ev) hcF).1 hyx
    let m' : K := max m (max l k)
    have hlm' : l ≤ m' := le_trans (le_max_left l k) (le_max_right m _)
    have hkm' : k ≤ m' := le_trans (le_max_right l k) (le_max_right m _)
    have hmm' : m ≤ m' := le_max_left m _
    have hm'_eq : (F.map (homOfLE hlm')).app U ((p.app l).app U yl) =
        (F.map (homOfLE hkm')).app U x := by
      have h1 : F.map (homOfLE hlm') = F.map hlm ≫ F.map (homOfLE hmm') := by
        rw [← F.map_comp]; rfl
      have h2 : F.map (homOfLE hkm') = F.map hkm ≫ F.map (homOfLE hmm') := by
        rw [← F.map_comp]; rfl
      rw [h1, h2]
      exact congrArg ((F.map (homOfLE hmm')).app U) hm_eq
    let ym' : (G.obj m').obj U := (G.map (homOfLE hlm')).app U yl
    have hpym' : (p.app m').app U ym' = (F.map (homOfLE hkm')).app U x := by
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality (homOfLE hlm')) U) yl
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      exact hnat.trans hm'_eq
    let zk : (G.obj k).obj U := SSet.yonedaEquiv
      ((hcart hkm').lift (SSet.yonedaEquiv.symm ym') (SSet.yonedaEquiv.symm x) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hpym'))
    have hzk_fst : (G.map (homOfLE hkm')).app U zk = ym' := by
      dsimp only [zk]; rw [← SSet.yonedaEquiv_comp, (hcart hkm').lift_fst, Equiv.apply_symm_apply]
    have hzk_snd : (p.app k).app U zk = x := by
      dsimp only [zk]; rw [← SSet.yonedaEquiv_comp, (hcart hkm').lift_snd, Equiv.apply_symm_apply]
    refine ⟨zk, ⟨?_, hzk_snd⟩, fun z' ⟨hz'1, hz'2⟩ ↦ ?_⟩
    · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w G (homOfLE hkm')) U) zk
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w G (homOfLE hlm')) U) yl
      simp only [NatTrans.comp_app, types_comp_apply] at h1 h2
      rw [← h1, hzk_fst, ← h2]
    · obtain ⟨n, hkn1, hkn2, hn_eq⟩ := (Types.FilteredColimit.isColimit_eq_iff (G ⋙ ev) hcG).1
        (hz'1.trans (by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w G (homOfLE hkm')) U) zk
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w G (homOfLE hlm')) U) yl
          simp only [NatTrans.comp_app, types_comp_apply] at h1 h2
          exact (h2.symm.trans (congrArg ((colimit.ι G m').app U) hzk_fst.symm)).trans h1))
      have hkn : k ≤ n := leOfHom hkn1
      have hkn_eq : hkn1 = homOfLE hkn := rfl
      have hkn2_eq : hkn2 = homOfLE hkn := rfl
      rw [hkn_eq, hkn2_eq] at hn_eq
      apply SSet.yonedaEquiv.symm.injective
      apply (hcart hkn).hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hn_eq
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hz'2.trans hzk_snd.symm
  refine ⟨?_, hpb_k⟩
  refine leftFibration_of_pullback_cover q fun {m} g ↦ ?_
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
  have hcF : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
  obtain ⟨k, x, hx⟩ := Types.jointly_surjective_of_isColimit hcF (SSet.yonedaEquiv g)
  dsimp only [ev, Functor.mapCocone_ι_app, evaluation_obj_obj, evaluation_obj_map] at hx
  refine ⟨F.obj k, G.obj k, c.ι.app k, p.app k, hp k, colimit.ι G k, hpb_k k, SSet.yonedaEquiv.symm x, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]

/-- Filtered colimit of monomorphisms over a nonempty linearly ordered diagram `K` has monic
colimit cocone legs. -/
lemma mono_colimit_ι_of_mono_transition {K : Type u} [LinearOrder K] [Nonempty K]
    (F : K ⥤ SSet.{u}) (c : Cocone F) (hc : IsColimit c)
    (hmono : ∀ {i j : K} (hij : i ≤ j), Mono (F.map (homOfLE hij))) (k : K) :
    Mono (c.ι.app k) := by
  have : ∀ U, Mono ((c.ι.app k).app U) := fun U ↦ (CategoryTheory.mono_iff_injective _).2 fun x₁ x₂ h ↦ by
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
    have hcF : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
    obtain ⟨m, hkm1, hkm2, hm_eq⟩ := (Types.FilteredColimit.isColimit_eq_iff (F ⋙ ev) hcF).1 h
    have hkm : k ≤ m := leOfHom hkm1
    have : Mono (F.map (homOfLE hkm)) := hmono hkm
    have hinj := (CategoryTheory.mono_iff_injective ((F.map (homOfLE hkm)).app U)).1 inferInstance
    exact hinj hm_eq
  exact NatTrans.mono_of_mono_app (c.ι.app k)

/-- Partial cartesian left-fibration bundle defined on a downward-closed initial segment `I ⊆ J`
of a transfinite composition `tc`. -/
structure PartialLeftFibBundle {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {X Y : SSet.{u}} {i : X ⟶ Y}
    (tc : leftFibrationStrictExtension.TransfiniteCompositionOfShape J i)
    {E₀ : SSet.{u}} (p₀ : E₀ ⟶ X) [LeftFibration p₀] where
  I : Set J
  bot_mem : ⊥ ∈ I
  down : ∀ ⦃a b : J⦄, b ∈ I → a ≤ b → a ∈ I
  obj : (j : J) → Over (tc.F.obj j)
  lf : ∀ ⦃j : J⦄, j ∈ I → LeftFibration (obj j).hom
  map : ∀ ⦃a b : J⦄, a ∈ I → b ∈ I → a ≤ b → ((obj a).left ⟶ (obj b).left)
  map_id : ∀ ⦃a : J⦄ (ha : a ∈ I), map ha ha (le_refl a) = 𝟙 (obj a).left
  map_comp : ∀ ⦃a b c : J⦄ (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hab : a ≤ b) (hbc : b ≤ c), map ha hc (le_trans hab hbc) = map ha hb hab ≫ map hb hc hbc
  pb : ∀ ⦃a b : J⦄ (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b),
    IsPullback (map ha hb hab) (obj a).hom (obj b).hom (tc.F.map (homOfLE hab))
  isoBot : (obj ⊥).left ≅ E₀
  isoBot_hom : isoBot.hom ≫ p₀ = (obj ⊥).hom ≫ tc.isoBot.hom

instance partialLeftFibBundle_preorder {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {X Y : SSet.{u}} {i : X ⟶ Y}
    (tc : leftFibrationStrictExtension.TransfiniteCompositionOfShape J i)
    {E₀ : SSet.{u}} (p₀ : E₀ ⟶ X) [LeftFibration p₀] :
    Preorder (PartialLeftFibBundle tc p₀) where
  le b₁ b₂ := ∃ (hI : b₁.I ⊆ b₂.I) (hobj : ∀ ⦃j : J⦄, j ∈ b₁.I → b₁.obj j = b₂.obj j),
    (∀ ⦃a b : J⦄ (ha : a ∈ b₁.I) (hb : b ∈ b₁.I) (hab : a ≤ b),
      HEq (b₁.map ha hb hab) (b₂.map (hI ha) (hI hb) hab)) ∧
    HEq b₁.isoBot b₂.isoBot
  le_refl b := ⟨Set.Subset.rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ HEq.rfl, HEq.rfl⟩
  le_trans b₁ b₂ b₃ h12 h23 := by
    rcases h12 with ⟨hI12, hobj12, hmap12, hiso12⟩
    rcases h23 with ⟨hI23, hobj23, hmap23, hiso23⟩
    exact ⟨hI12.trans hI23, fun j hj ↦ (hobj12 hj).trans (hobj23 (hI12 hj)),
      fun a b ha hb hab ↦ (hmap12 ha hb hab).trans (hmap23 (hI12 ha) (hI12 hb) hab),
      hiso12.trans hiso23⟩

private def castOverHom {A B : SSet.{u}} {o₁ o₁' : Over A} {o₂ o₂' : Over B}
    (h₁ : o₁ = o₁') (h₂ : o₂ = o₂') (f : o₁.left ⟶ o₂.left) : o₁'.left ⟶ o₂'.left :=
  eqToHom (congrArg Comma.left h₁.symm) ≫ f ≫ eqToHom (congrArg Comma.left h₂)

private lemma castOverHom_heq {A B : SSet.{u}} {o₁ o₁' : Over A} {o₂ o₂' : Over B}
    (h₁ : o₁ = o₁') (h₂ : o₂ = o₂') (f : o₁.left ⟶ o₂.left) :
    HEq (castOverHom h₁ h₂ f) f := by
  subst h₁; subst h₂; simp [castOverHom]

private lemma iso_trans_heq {A B C : SSet.{u}} (h : A = B) (e : B ≅ C) :
    HEq ((eqToIso h).trans e) e := by
  subst h; simp

private lemma over_heq_id {A : SSet.{u}} {o₁ o₂ : Over A} (h : o₁ = o₂)
    {m₁ : o₁.left ⟶ o₁.left} {m₂ : o₂.left ⟶ o₂.left} (hm : HEq m₁ m₂) (h2 : m₂ = 𝟙 o₂.left) :
    m₁ = 𝟙 o₁.left := by
  subst h; exact (eq_of_heq hm).trans h2

private lemma over_heq_comp {A B C : SSet.{u}}
    {oA₁ oA₂ : Over A} {oB₁ oB₂ : Over B} {oC₁ oC₂ : Over C}
    (hA : oA₁ = oA₂) (hB : oB₁ = oB₂) (hC : oC₁ = oC₂)
    {m₁ : oA₁.left ⟶ oC₁.left} {m₂ : oA₁.left ⟶ oB₁.left} {m₃ : oB₁.left ⟶ oC₁.left}
    {n₁ : oA₂.left ⟶ oC₂.left} {n₂ : oA₂.left ⟶ oB₂.left} {n₃ : oB₂.left ⟶ oC₂.left}
    (hm1 : HEq m₁ n₁) (hm2 : HEq m₂ n₂) (hm3 : HEq m₃ n₃) (hcomp : n₁ = n₂ ≫ n₃) :
    m₁ = m₂ ≫ m₃ := by
  subst hA; subst hB; subst hC
  rw [eq_of_heq hm1, eq_of_heq hm2, eq_of_heq hm3, hcomp]

private lemma over_isoBot_hom {A B E : SSet.{u}} {o₁ o₂ : Over A} (h : o₁ = o₂)
    (e : o₂.left ≅ E) (p : E ⟶ B) (f : A ⟶ B) (he : e.hom ≫ p = o₂.hom ≫ f) :
    ((eqToIso (congrArg Comma.left h)).trans e).hom ≫ p = o₁.hom ≫ f := by
  subst h; simpa using he

private lemma isPullback_of_heq {X Y : SSet.{u}}
    {oE₁ oE₂ : Over X} {oF₁ oF₂ : Over Y}
    (hE : oE₁ = oE₂) (hF : oF₁ = oF₂)
    {m₁ : oE₁.left ⟶ oF₁.left} {m₂ : oE₂.left ⟶ oF₂.left}
    (hm : HEq m₁ m₂) {f : X ⟶ Y}
    (hpb : IsPullback m₁ oE₁.hom oF₁.hom f) :
    IsPullback m₂ oE₂.hom oF₂.hom f := by
  subst hE; subst hF; cases eq_of_heq hm; exact hpb

instance leftFibrationStrictExtension_isStableUnderTransfiniteComposition :
    leftFibrationStrictExtension.{u}.IsStableUnderTransfiniteComposition.{u} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ :=
    { le := fun X Y i hi ↦ by
        classical
        rcases hi with ⟨tc⟩
        -- Step 1: All transition maps `tc.F.map (a ≤ b)` are monomorphisms (by well-founded induction on `b`)
        have hmono_trans : ∀ (b a : J) (hab : a ≤ b), Mono (tc.F.map (homOfLE hab)) := by
          intro b
          refine WellFoundedLT.induction (motive := fun b ↦ ∀ a (hab : a ≤ b), Mono (tc.F.map (homOfLE hab))) b fun b ih a hab ↦ ?_
          rcases lt_or_eq_of_le hab with hlt | rfl
          · by_cases hlim : Order.IsSuccLimit b
            · have hcB : IsColimit ((Set.principalSegIio b).cocone tc.F) :=
                (tc.isWellOrderContinuous.nonempty_isColimit b hlim).some
              have : Nonempty (Set.Iio b) := ⟨⟨a, hlt⟩⟩
              have hmono_sub : ∀ {x y : Set.Iio b} (hxy : x ≤ y),
                  Mono (((Set.principalSegIio b).monotone.functor ⋙ tc.F).map (homOfLE hxy)) :=
                fun {x y} hxy ↦ ih y.1 y.2 x.1 hxy
              exact mono_colimit_ι_of_mono_transition _ _ hcB hmono_sub ⟨a, hlt⟩
            · have hnotmin : ¬IsMin b := fun hmin ↦ not_lt_of_ge (hmin (le_of_lt hlt)) hlt
              have hnotpre : ¬Order.IsSuccPrelimit b := fun hpre ↦ hlim ((Order.isSuccLimit_iff b).2 ⟨hnotmin, hpre⟩)
              change ¬∀ b₀, ¬b₀ ⋖ _ at hnotpre
              push Not at hnotpre
              obtain ⟨b₀, hb₀_cov⟩ := hnotpre
              have hab₀ : a ≤ b₀ := hb₀_cov.le_of_lt hlt
              have hnotmax : ¬IsMax b₀ := fun hmax ↦ not_lt_of_ge (hmax (le_of_lt hb₀_cov.lt)) hb₀_cov.lt
              have : Mono (tc.F.map (homOfLE hab₀)) := ih b₀ hb₀_cov.lt a hab₀
              have hsucc : Order.succ b₀ = b := hb₀_cov.succ_eq
              have : Mono (tc.F.map (homOfLE (le_of_lt hb₀_cov.lt))) := by
                subst hsucc
                exact (tc.map_mem b₀ hnotmax).1
              have hfac : tc.F.map (homOfLE hab) =
                  tc.F.map (homOfLE hab₀) ≫ tc.F.map (homOfLE (le_of_lt hb₀_cov.lt)) := by
                rw [← tc.F.map_comp]; rfl
              rw [hfac]; infer_instance
          · change Mono (tc.F.map (𝟙 a))
            rw [tc.F.map_id]; infer_instance
        have : Nonempty J := ⟨⊥⟩
        have : Mono (tc.incl.app ⊥) :=
          mono_colimit_ι_of_mono_transition tc.F ⟨Y, tc.incl⟩ tc.isColimit (fun {a b} hab ↦ hmono_trans b a hab) ⊥
        have : Mono i := by rw [← tc.fac]; infer_instance
        refine ⟨inferInstance, fun E₀ p₀ hp₀ ↦ ?_⟩
        -- Step 2: Base partial bundle on `{⊥}`
        let obj₀ (j : J) : Over (tc.F.obj j) :=
          if h : j = ⊥ then Over.mk (p₀ ≫ tc.isoBot.inv ≫ eqToHom (congrArg tc.F.obj h.symm))
          else Over.mk (initial.to (tc.F.obj j))
        have hobj₀_bot : obj₀ ⊥ = Over.mk (p₀ ≫ tc.isoBot.inv) := by
          dsimp only [obj₀]; rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
        have : LeftFibration tc.isoBot.inv := leftFibration_of_isIso tc.isoBot.inv
        let b₀ : PartialLeftFibBundle tc p₀ :=
          { I := {⊥}
            bot_mem := rfl
            down := fun a b hb hab ↦ by
              rw [Set.mem_singleton_iff] at hb ⊢; exact le_bot_iff.1 (hb ▸ hab)
            obj := obj₀
            lf := fun j hj ↦ by
              rw [Set.mem_singleton_iff] at hj; subst hj
              rw [hobj₀_bot]
              exact leftFibration_comp p₀ tc.isoBot.inv
            map := fun a b ha hb _ ↦ eqToHom (congrArg (fun x ↦ (obj₀ x).left) (ha.trans hb.symm))
            map_id := fun a _ ↦ eqToHom_refl _ _
            map_comp := fun a b c ha hb hc _ _ ↦ by
              rw [Set.mem_singleton_iff] at ha hb hc; subst ha; subst hb; subst hc
              simp only [eqToHom_refl, Category.id_comp]
            pb := fun a b ha hb _ ↦ by
              rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb
              simp only [eqToHom_refl]
              change IsPullback (𝟙 _) (obj₀ ⊥).hom (obj₀ ⊥).hom (tc.F.map (𝟙 ⊥))
              rw [tc.F.map_id]
              exact IsPullback.of_id_fst
            isoBot := eqToIso (congrArg Comma.left hobj₀_bot)
            isoBot_hom := by
              have h1 : (eqToIso (congrArg Comma.left hobj₀_bot)).hom ≫ (Over.mk (p₀ ≫ tc.isoBot.inv)).hom =
                  (obj₀ ⊥).hom := by
                generalize hobj₀_bot = heq; revert heq
                generalize obj₀ ⊥ = oB
                intro heq; subst heq; simp
              change (eqToIso (congrArg Comma.left hobj₀_bot)).hom ≫ p₀ = (obj₀ ⊥).hom ≫ tc.isoBot.hom
              rw [← h1, Category.assoc]
              dsimp only [Over.mk_hom]
              rw [Category.assoc, tc.isoBot.inv_hom_id, Category.comp_id] }
        have : Nonempty (PartialLeftFibBundle tc p₀) := ⟨b₀⟩
        -- Step 3: Zorn's lemma on `PartialLeftFibBundle tc p₀`
        obtain ⟨bMax, hbMax⟩ := zorn_le_nonempty (α := PartialLeftFibBundle tc p₀) fun c hc hne ↦ by
          let I_u : Set J := ⋃ b ∈ c, b.I
          have hbot_u : ⊥ ∈ I_u := by
            obtain ⟨b, hb⟩ := hne
            exact Set.mem_biUnion hb b.bot_mem
          have hdown_u : ∀ ⦃a b : J⦄, b ∈ I_u → a ≤ b → a ∈ I_u := by
            intro a b hb hab
            rcases Set.mem_iUnion₂.1 hb with ⟨B, hBc, hbB⟩
            exact Set.mem_biUnion hBc (B.down hbB hab)
          have hchain_obj : ∀ {B₁ B₂ : PartialLeftFibBundle tc p₀}, B₁ ∈ c → B₂ ∈ c →
              ∀ {j : J}, j ∈ B₁.I → j ∈ B₂.I → B₁.obj j = B₂.obj j := by
            intro B₁ B₂ h1 h2 j hj1 hj2
            rcases hc.total h1 h2 with hle | hle
            · exact hle.choose_spec.choose hj1
            · exact (hle.choose_spec.choose hj2).symm
          have hchain_map : ∀ {B₁ B₂ : PartialLeftFibBundle tc p₀}, B₁ ∈ c → B₂ ∈ c →
              ∀ {a b : J} (ha1 : a ∈ B₁.I) (hb1 : b ∈ B₁.I) (ha2 : a ∈ B₂.I) (hb2 : b ∈ B₂.I) (hab : a ≤ b),
                HEq (B₁.map ha1 hb1 hab) (B₂.map ha2 hb2 hab) := by
            intro B₁ B₂ h1 h2 a b ha1 hb1 ha2 hb2 hab
            rcases hc.total h1 h2 with hle | hle
            · exact hle.choose_spec.choose_spec.1 ha1 hb1 hab
            · exact (hle.choose_spec.choose_spec.1 ha2 hb2 hab).symm
          have hchain_iso : ∀ {B₁ B₂ : PartialLeftFibBundle tc p₀}, B₁ ∈ c → B₂ ∈ c →
              HEq B₁.isoBot B₂.isoBot := by
            intro B₁ B₂ h1 h2
            rcases hc.total h1 h2 with hle | hle
            · exact hle.choose_spec.choose_spec.2
            · exact hle.choose_spec.choose_spec.2.symm
          let obj_u (j : J) : Over (tc.F.obj j) :=
            if hj : j ∈ I_u then (Set.mem_iUnion₂.1 hj).choose.obj j
            else Over.mk (initial.to (tc.F.obj j))
          have hobj_u_eq : ∀ {B : PartialLeftFibBundle tc p₀}, B ∈ c →
              ∀ {j : J}, j ∈ B.I → obj_u j = B.obj j := by
            intro B hBc j hjB
            have hj : j ∈ I_u := Set.mem_biUnion hBc hjB
            dsimp only [obj_u]; rw [dite_eq_left hj]
            have hspec := (Set.mem_iUnion₂.1 hj).choose_spec
            exact hchain_obj hspec.choose hBc hspec.choose_spec hjB
          let map_u ⦃a b : J⦄ (_ha : a ∈ I_u) (hb : b ∈ I_u) (hab : a ≤ b) : (obj_u a).left ⟶ (obj_u b).left :=
            let B := (Set.mem_iUnion₂.1 hb).choose
            have hBc : B ∈ c := (Set.mem_iUnion₂.1 hb).choose_spec.choose
            have hbB : b ∈ B.I := (Set.mem_iUnion₂.1 hb).choose_spec.choose_spec
            have haB : a ∈ B.I := B.down hbB hab
            castOverHom (hobj_u_eq hBc haB).symm (hobj_u_eq hBc hbB).symm (B.map haB hbB hab)
          have hmap_u_heq : ∀ {B : PartialLeftFibBundle tc p₀} (hBc : B ∈ c),
              ∀ {a b : J} (haB : a ∈ B.I) (hbB : b ∈ B.I) (hab : a ≤ b),
                HEq (map_u (Set.mem_biUnion hBc haB) (Set.mem_biUnion hBc hbB) hab) (B.map haB hbB hab) := by
            intro B hBc a b haB hbB hab
            have hb : b ∈ I_u := Set.mem_biUnion hBc hbB
            dsimp only [map_u]
            have hspec := (Set.mem_iUnion₂.1 hb).choose_spec
            exact (castOverHom_heq _ _ _).trans (hchain_map hspec.choose hBc
              ((Set.mem_iUnion₂.1 hb).choose.down hspec.choose_spec hab) hspec.choose_spec haB hbB hab)
          let B₀ := hne.some
          have hB₀ : B₀ ∈ c := hne.some_mem
          let isoBot_u : (obj_u ⊥).left ≅ E₀ :=
            (eqToIso (congrArg Comma.left (hobj_u_eq hB₀ B₀.bot_mem))).trans B₀.isoBot
          have hisoBot_u_heq : ∀ {B : PartialLeftFibBundle tc p₀}, B ∈ c → HEq isoBot_u B.isoBot := by
            intro B hBc
            exact (iso_trans_heq (congrArg Comma.left (hobj_u_eq hB₀ B₀.bot_mem)) B₀.isoBot).trans
              (hchain_iso hB₀ hBc)
          let b_u : PartialLeftFibBundle tc p₀ :=
            { I := I_u
              bot_mem := hbot_u
              down := hdown_u
              obj := obj_u
              lf := fun j hj ↦ by
                rcases Set.mem_iUnion₂.1 hj with ⟨B, hBc, hjB⟩
                rw [hobj_u_eq hBc hjB]; exact B.lf hjB
              map := map_u
              map_id := fun a ha ↦ by
                rcases Set.mem_iUnion₂.1 ha with ⟨B, hBc, haB⟩
                exact over_heq_id (hobj_u_eq hBc haB) (hmap_u_heq hBc haB haB (le_refl a)) (B.map_id haB)
              map_comp := fun a b d ha hb hd hab hbd ↦ by
                rcases Set.mem_iUnion₂.1 hd with ⟨B, hBc, hdB⟩
                have hbB : b ∈ B.I := B.down hdB hbd
                have haB : a ∈ B.I := B.down hbB hab
                exact over_heq_comp (hobj_u_eq hBc haB) (hobj_u_eq hBc hbB) (hobj_u_eq hBc hdB)
                  (hmap_u_heq hBc haB hdB (le_trans hab hbd)) (hmap_u_heq hBc haB hbB hab)
                  (hmap_u_heq hBc hbB hdB hbd) (B.map_comp haB hbB hdB hab hbd)
              pb := fun a b ha hb hab ↦ by
                rcases Set.mem_iUnion₂.1 hb with ⟨B, hBc, hbB⟩
                have haB : a ∈ B.I := B.down hbB hab
                exact isPullback_of_heq (hobj_u_eq hBc haB).symm (hobj_u_eq hBc hbB).symm
                  (hmap_u_heq hBc haB hbB hab).symm (B.pb haB hbB hab)
              isoBot := isoBot_u
              isoBot_hom := over_isoBot_hom (hobj_u_eq hB₀ B₀.bot_mem) B₀.isoBot p₀ tc.isoBot.hom B₀.isoBot_hom }
          refine ⟨b_u, fun B hBc ↦ ?_⟩
          exact ⟨fun j hj ↦ Set.mem_biUnion hBc hj,
            fun j hj ↦ (hobj_u_eq hBc hj).symm,
            fun a b ha hb hab ↦ (hmap_u_heq hBc ha hb hab).symm,
            (hisoBot_u_heq hBc).symm⟩
        -- Step 4: Show `bMax.I = Set.univ`
        have hbMax_univ : bMax.I = Set.univ := by
          by_contra hne_univ
          have hnonempty : bMax.Iᶜ.Nonempty := Set.nonempty_compl.2 hne_univ
          let m : J := (wellFounded_lt (α := J)).min bMax.Iᶜ hnonempty
          have hm_not : m ∉ bMax.I := (wellFounded_lt (α := J)).min_mem bMax.Iᶜ hnonempty
          have hm_min : ∀ x < m, x ∈ bMax.I := fun x hx ↦
            by_contra fun hnot ↦ (wellFounded_lt (α := J)).not_lt_min bMax.Iᶜ hnot hx
          have hI_eq : ∀ x, x ∈ bMax.I ↔ x < m := fun x ↦
            ⟨fun hx ↦ lt_of_not_ge fun hmx ↦ hm_not (bMax.down hx hmx), hm_min x⟩
          have hm_ne_bot : m ≠ ⊥ := fun h ↦ hm_not (h ▸ bMax.bot_mem)
          have hnotmin : ¬IsMin m := fun hmin ↦ hm_ne_bot (le_bot_iff.1 (hmin bot_le))
          have hexM : ∃ (om : Over (tc.F.obj m)), LeftFibration om.hom ∧
              ∃ (mapM : ∀ (a : J), a < m → ((bMax.obj a).left ⟶ om.left)),
                (∀ (a b : J) (hab : a ≤ b) (hbm : b < m),
                  mapM a (lt_of_le_of_lt hab hbm) = bMax.map (hm_min a (lt_of_le_of_lt hab hbm)) (hm_min b hbm) hab ≫ mapM b hbm) ∧
                (∀ (a : J) (ham : a < m),
                  IsPullback (mapM a ham) (bMax.obj a).hom om.hom (tc.F.map (homOfLE (le_of_lt ham)))) := by
            by_cases hlim : Order.IsSuccLimit m
            · have hcM : IsColimit ((Set.principalSegIio m).cocone tc.F) :=
                (tc.isWellOrderContinuous.nonempty_isColimit m hlim).some
              have : Nonempty (Set.Iio m) := ⟨⟨⊥, (hI_eq ⊥).1 bMax.bot_mem⟩⟩
              let G : Set.Iio m ⥤ SSet.{u} :=
                { obj := fun x ↦ (bMax.obj x.1).left
                  map := fun {x y} f ↦ bMax.map (hm_min x.1 x.2) (hm_min y.1 y.2) (leOfHom f)
                  map_id := fun x ↦ bMax.map_id (hm_min x.1 x.2)
                  map_comp := fun {x y z} f g ↦
                    bMax.map_comp (hm_min x.1 x.2) (hm_min y.1 y.2) (hm_min z.1 z.2) (leOfHom f) (leOfHom g) }
              let pG : G ⟶ (Set.principalSegIio m).monotone.functor ⋙ tc.F :=
                { app := fun x ↦ (bMax.obj x.1).hom
                  naturality := fun {x y} f ↦ (bMax.pb (hm_min x.1 x.2) (hm_min y.1 y.2) (leOfHom f)).w }
              have hres := leftFibration_colimit_of_cartesian
                ((Set.principalSegIio m).monotone.functor ⋙ tc.F) G
                ((Set.principalSegIio m).cocone tc.F) hcM pG
                (fun x ↦ bMax.lf (hm_min x.1 x.2))
                (fun {x y} hxy ↦ bMax.pb (hm_min x.1 x.2) (hm_min y.1 y.2) hxy)
              let qm := colimit.desc G { pt := tc.F.obj m, ι := pG ≫ ((Set.principalSegIio m).cocone tc.F).ι }
              refine ⟨Over.mk qm, hres.1, fun a ha ↦ colimit.ι G ⟨a, ha⟩, ?_, fun a ha ↦ hres.2 ⟨a, ha⟩⟩
              intro a b hab hbm
              exact (colimit.w G (homOfLE hab : (⟨a, lt_of_le_of_lt hab hbm⟩ : Set.Iio m) ⟶ ⟨b, hbm⟩)).symm
            · have hnotpre : ¬Order.IsSuccPrelimit m := fun hpre ↦ hlim ((Order.isSuccLimit_iff m).2 ⟨hnotmin, hpre⟩)
              change ¬∀ b₀, ¬b₀ ⋖ _ at hnotpre
              push Not at hnotpre
              obtain ⟨m₀, hm₀_cov⟩ := hnotpre
              have hm₀_mem : m₀ ∈ bMax.I := hm_min m₀ hm₀_cov.lt
              have hnotmax : ¬IsMax m₀ := fun hmax ↦ not_lt_of_ge (hmax (le_of_lt hm₀_cov.lt)) hm₀_cov.lt
              have hstep_aux : ∀ {m' : J} (_ : Order.succ m₀ = m') (hlt : m₀ < m'),
                  leftFibrationStrictExtension (tc.F.map (homOfLE (le_of_lt hlt))) := by
                rintro _ rfl _; exact tc.map_mem m₀ hnotmax
              have hstep : leftFibrationStrictExtension (tc.F.map (homOfLE (le_of_lt hm₀_cov.lt))) :=
                hstep_aux hm₀_cov.succ_eq hm₀_cov.lt
              have : LeftFibration (bMax.obj m₀).hom := bMax.lf hm₀_mem
              obtain ⟨Fm, qm, hqm, em, hem⟩ := hstep.2 (bMax.obj m₀).left (bMax.obj m₀).hom
              have hpb_step : IsPullback (em.inv ≫ pullback.snd (tc.F.map (homOfLE (le_of_lt hm₀_cov.lt))) qm)
                  (bMax.obj m₀).hom qm (tc.F.map (homOfLE (le_of_lt hm₀_cov.lt))) :=
                isPullback_of_isoPullback em hem
              let mapM (a : J) (ham : a < m) : (bMax.obj a).left ⟶ Fm :=
                bMax.map (hm_min a ham) hm₀_mem (hm₀_cov.le_of_lt ham) ≫
                  em.inv ≫ pullback.snd (tc.F.map (homOfLE (le_of_lt hm₀_cov.lt))) qm
              refine ⟨Over.mk qm, hqm, mapM, ?_, ?_⟩
              · intro a b hab hbm
                dsimp only [mapM]
                rw [bMax.map_comp (hm_min a (lt_of_le_of_lt hab hbm)) (hm_min b hbm) hm₀_mem hab (hm₀_cov.le_of_lt hbm)]
                simp only [Category.assoc]
              · intro a ham
                have h1 := bMax.pb (hm_min a ham) hm₀_mem (hm₀_cov.le_of_lt ham)
                have h2 := h1.paste_horiz hpb_step
                have hf : tc.F.map (homOfLE (hm₀_cov.le_of_lt ham)) ≫ tc.F.map (homOfLE (le_of_lt hm₀_cov.lt)) =
                    tc.F.map (homOfLE (le_of_lt ham)) := by rw [← tc.F.map_comp]; rfl
                rw [hf] at h2
                exact h2
          obtain ⟨om, hom_lf, mapM, hmapM_comp, hmapM_pb⟩ := hexM
          let objExt (j : J) : Over (tc.F.obj j) :=
            if h : j = m then h ▸ om else bMax.obj j
          have hobjExt_lt : ∀ {j : J}, j < m → objExt j = bMax.obj j := fun {j} hj ↦ by
            dsimp only [objExt]; exact dite_eq_right (ne_of_lt hj)
          have hobjExt_m : objExt m = om := by dsimp only [objExt]; exact dite_eq_left rfl
          let mapExt ⦃a b : J⦄ (ha : a ∈ Set.Iic m) (hb : b ∈ Set.Iic m) (hab : a ≤ b) :
              (objExt a).left ⟶ (objExt b).left :=
            if hb_lt : b < m then
              castOverHom (hobjExt_lt (lt_of_le_of_lt hab hb_lt)).symm (hobjExt_lt hb_lt).symm
                (bMax.map (hm_min a (lt_of_le_of_lt hab hb_lt)) (hm_min b hb_lt) hab)
            else
              have hbm : b = m := le_antisymm hb (not_lt.1 hb_lt)
              if ha_lt : a < m then
                hbm.symm ▸ (castOverHom (hobjExt_lt ha_lt).symm hobjExt_m.symm (mapM a ha_lt))
              else
                have ham : a = m := le_antisymm ha (not_lt.1 ha_lt)
                eqToHom (congrArg (fun x ↦ (objExt x).left) (ham.trans hbm.symm))
          let bExt : PartialLeftFibBundle tc p₀ :=
            { I := Set.Iic m
              bot_mem := bot_le
              down := fun a b hb hab ↦ le_trans hab hb
              obj := objExt
              lf := fun j hj ↦ by
                rcases lt_or_eq_of_le hj with hlt | rfl
                · rw [hobjExt_lt hlt]; exact bMax.lf (hm_min j hlt)
                · rw [hobjExt_m]; exact hom_lf
              map := mapExt
              map_id := fun a ha ↦ by
                rcases lt_or_eq_of_le ha with hlt | rfl
                · simp only [mapExt, dite_eq_left hlt, castOverHom, bMax.map_id (hm_min a hlt),
                    Category.id_comp, eqToHom_trans, eqToHom_refl]
                · simp only [mapExt, dite_eq_right (lt_irrefl m), eqToHom_refl]
              map_comp := fun a b d ha hb hd hab hbd ↦ by
                rcases lt_or_eq_of_le hd with hd_lt | rfl
                · have hb_lt : b < m := lt_of_le_of_lt hbd hd_lt
                  have ha_lt : a < m := lt_of_le_of_lt hab hb_lt
                  simp only [mapExt, dite_eq_left hd_lt, dite_eq_left hb_lt, castOverHom,
                    bMax.map_comp (hm_min a ha_lt) (hm_min b hb_lt) (hm_min d hd_lt) hab hbd,
                    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                · rcases lt_or_eq_of_le hb with hb_lt | rfl
                  · have ha_lt : a < m := lt_of_le_of_lt hab hb_lt
                    simp only [mapExt, dite_eq_right (lt_irrefl m), dite_eq_left ha_lt, dite_eq_left hb_lt,
                      castOverHom, hmapM_comp a b hab hb_lt, Category.assoc,
                      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                  · rcases lt_or_eq_of_le ha with ha_lt | rfl
                    · simp only [mapExt, dite_eq_right (lt_irrefl m), dite_eq_left ha_lt,
                        eqToHom_refl, Category.comp_id]
                    · simp only [mapExt, dite_eq_right (lt_irrefl m), eqToHom_refl, Category.id_comp]
              pb := fun a b ha hb hab ↦ by
                rcases lt_or_eq_of_le hb with hb_lt | rfl
                · have ha_lt : a < m := lt_of_le_of_lt hab hb_lt
                  dsimp only [mapExt]; rw [dite_eq_left hb_lt]
                  exact isPullback_of_heq (hobjExt_lt ha_lt).symm (hobjExt_lt hb_lt).symm
                    (castOverHom_heq _ _ _).symm (bMax.pb (hm_min a ha_lt) (hm_min b hb_lt) hab)
                · rcases lt_or_eq_of_le ha with ha_lt | rfl
                  · dsimp only [mapExt]; rw [dite_eq_right (lt_irrefl m), dite_eq_left ha_lt]
                    exact isPullback_of_heq (hobjExt_lt ha_lt).symm hobjExt_m.symm
                      (castOverHom_heq _ _ _).symm (hmapM_pb a ha_lt)
                  · dsimp only [mapExt]; rw [dite_eq_right (lt_irrefl m), dite_eq_right (lt_irrefl m), eqToHom_refl]
                    change IsPullback (𝟙 _) (objExt m).hom (objExt m).hom (tc.F.map (𝟙 m))
                    rw [tc.F.map_id]; exact IsPullback.of_id_fst
              isoBot := (eqToIso (congrArg Comma.left (hobjExt_lt ((hI_eq ⊥).1 bMax.bot_mem)))).trans bMax.isoBot
              isoBot_hom := over_isoBot_hom (hobjExt_lt ((hI_eq ⊥).1 bMax.bot_mem)) bMax.isoBot p₀ tc.isoBot.hom bMax.isoBot_hom }
          have hle : bMax ≤ bExt := by
            refine ⟨fun x hx ↦ le_of_lt ((hI_eq x).1 hx), fun j hj ↦ (hobjExt_lt ((hI_eq j).1 hj)).symm, ?_, ?_⟩
            · intro a b ha hb hab
              dsimp only [bExt, mapExt]; rw [dite_eq_left ((hI_eq b).1 hb)]
              exact (castOverHom_heq _ _ _).symm
            · exact (iso_trans_heq (congrArg Comma.left (hobjExt_lt ((hI_eq ⊥).1 bMax.bot_mem))) bMax.isoBot).symm
          have hge : bExt ≤ bMax := hbMax hle
          exact hm_not (hge.choose (le_refl m))
        -- Step 5: Assemble the global colimit over `J` via `leftFibration_colimit_of_cartesian`
        have hmem_all : ∀ j : J, j ∈ bMax.I := fun j ↦ hbMax_univ ▸ Set.mem_univ j
        let G : J ⥤ SSet.{u} :=
          { obj := fun j ↦ (bMax.obj j).left
            map := fun {a b} f ↦ bMax.map (hmem_all a) (hmem_all b) (leOfHom f)
            map_id := fun a ↦ bMax.map_id (hmem_all a)
            map_comp := fun {a b c} f g ↦
              bMax.map_comp (hmem_all a) (hmem_all b) (hmem_all c) (leOfHom f) (leOfHom g) }
        let pG : G ⟶ tc.F :=
          { app := fun j ↦ (bMax.obj j).hom
            naturality := fun {a b} f ↦ (bMax.pb (hmem_all a) (hmem_all b) (leOfHom f)).w }
        have hres := leftFibration_colimit_of_cartesian tc.F G ⟨Y, tc.incl⟩ tc.isColimit pG
          (fun j ↦ bMax.lf (hmem_all j))
          (fun {a b} hab ↦ bMax.pb (hmem_all a) (hmem_all b) hab)
        let q : colimit G ⟶ Y := colimit.desc G { pt := Y, ι := pG ≫ tc.incl }
        have hpb_bot : IsPullback (colimit.ι G ⊥) (bMax.obj ⊥).hom q (tc.incl.app ⊥) := hres.2 ⊥
        have hpb_i : IsPullback (bMax.isoBot.inv ≫ colimit.ι G ⊥) p₀ q i := by
          have hw : (bMax.isoBot.inv ≫ colimit.ι G ⊥) ≫ q = p₀ ≫ i := by
            rw [Category.assoc, hpb_bot.w, ← Category.assoc]
            have h1 : bMax.isoBot.inv ≫ (bMax.obj ⊥).hom = p₀ ≫ tc.isoBot.inv := by
              rw [Iso.inv_comp_eq, ← Category.assoc, bMax.isoBot_hom, Category.assoc, tc.isoBot.hom_inv_id, Category.comp_id]
            rw [h1, Category.assoc, tc.fac]
          refine IsPullback.of_isLimit (c := PullbackCone.mk (bMax.isoBot.inv ≫ colimit.ι G ⊥) p₀ hw) ?_
          refine PullbackCone.isLimitAux' _ fun s ↦ ?_
          have hs' : s.fst ≫ q = (s.snd ≫ tc.isoBot.inv) ≫ tc.incl.app ⊥ := by
            rw [Category.assoc, tc.fac, s.condition]
          refine ⟨hpb_bot.lift s.fst (s.snd ≫ tc.isoBot.inv) hs' ≫ bMax.isoBot.hom, ?_, ?_, ?_⟩
          · simp only [PullbackCone.mk_fst]
            rw [Category.assoc, ← Category.assoc bMax.isoBot.hom, bMax.isoBot.hom_inv_id, Category.id_comp, hpb_bot.lift_fst]
          · simp only [PullbackCone.mk_snd]
            rw [Category.assoc, bMax.isoBot_hom, ← Category.assoc, hpb_bot.lift_snd, Category.assoc, tc.isoBot.inv_hom_id, Category.comp_id]
          · intro m hm1 hm2
            simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
            rw [← Iso.comp_inv_eq]
            apply hpb_bot.hom_ext
            · rw [hpb_bot.lift_fst, Category.assoc, hm1]
            · rw [hpb_bot.lift_snd]
              apply (cancel_mono tc.isoBot.hom).1
              rw [Category.assoc, Category.assoc, ← bMax.isoBot_hom, ← Category.assoc bMax.isoBot.inv,
                bMax.isoBot.inv_hom_id, Category.id_comp, hm2, Category.assoc, tc.isoBot.inv_hom_id, Category.comp_id]
        exact ⟨colimit G, q, hres.1, isoPullbackOfIsPullback hpb_i, isoPullbackOfIsPullback_hom_comp hpb_i⟩ }

/-! ### 6. Main Theorem: Inner-Anodyne Left-Fibration Strict Extension -/

/-- Every inner horn inclusion has the strict left-fibration extension property. -/
theorem innerHornInclusions_le_leftFibrationStrictExtension :
    SSet.innerHornInclusions.{u} ≤ leftFibrationStrictExtension.{u} := by
  intro X Y f hf
  obtain @⟨n, i, h0, hn⟩ := hf
  refine ⟨inferInstance, fun E p hp ↦ ?_⟩
  exact innerHorn_leftFibration_strict_extension (n := n + 1) (k := i) h0 hn p

/-- **Inner-anodyne strict extension of left fibrations**: Every left fibration `p : E ⟶ X`
extends strictly along any inner anodyne extension `i : X ⟶ Y` to a left fibration `q : F ⟶ Y`
with `pullback i q ≅ E` over `X`. -/
theorem innerAnodyne_leftFibration_strict_extension
    {X Y : SSet.{u}} (i : X ⟶ Y) (hi : SSet.innerAnodyneExtensions i)
    {E : SSet.{u}} (p : E ⟶ X) [LeftFibration p] :
    ∃ (F : SSet.{u}) (q : F ⟶ Y), LeftFibration q ∧
      ∃ e : pullback i q ≅ E, e.hom ≫ p = pullback.fst i q := by
  have hle : SSet.innerAnodyneExtensions.{u} ≤ leftFibrationStrictExtension.{u} := by
    rw [SSet.innerAnodyneExtensions_eq_retracts_transfiniteCompositions]
    rw [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
    exact innerHornInclusions_le_leftFibrationStrictExtension
  exact (hle i hi).2 E p

end MergedSec43b

section MergedSec44

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty Opposite Simplicial
open scoped SSet.modelCategoryQuillen
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem


private lemma uncurry_injective_s44 {X Y Z : SSet.{u}} {f g : X ⟶ (ihom Y).obj Z}
    (h : MonoidalClosed.uncurry f = MonoidalClosed.uncurry g) : f = g := by
  simpa only [MonoidalClosed.curry_uncurry] using congrArg MonoidalClosed.curry h

private lemma uncurry'_injective_s44 {X Y : SSet.{u}} {f g : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y}
    (h : MonoidalClosed.uncurry' f = MonoidalClosed.uncurry' g) : f = g := by
  simpa only [MonoidalClosed.curry'_uncurry'] using congrArg MonoidalClosed.curry' h

private lemma quasicategory_stdSimplex1_s44 : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma quasicategory_stdSimplex0_s44 : SSet.Quasicategory (Δ[0] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 0).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 0).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private abbrev ihomVertex_s44 {X Y : SSet.{u}} (f : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)

private lemma quasicategory_overLMappingSpace_s44 {L X F : SSet.{u}}
    (pX : X ⟶ L) (r : F ⟶ L) [LeftFibration r] :
    SSet.Quasicategory (overLMappingSpace pX r) := by
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := quasicategory_stdSimplex0_s44
  have : LeftFibration ((ihom X).map r) := DirectRoofFiberClosure.leftFibration_ihom_map X r
  have : LeftFibration
      (pullback.fst (endpointVertex ((ihom X).obj L) (ihomVertex_s44 pX)) ((ihom X).map r)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact quasicategory_of_leftFibration
    (pullback.fst (endpointVertex ((ihom X).obj L) (ihomVertex_s44 pX)) ((ihom X).map r))

private lemma edgeIsEquivalence_of_nerveEquivalenceIntervalExtension_s44
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    (F : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q)
    {x y : Q _⦋0⦌} (e : SSet.Edge x y)
    (he : e.edge = SSet.yonedaEquiv (equivalenceIntervalInclusion.{u} ≫ F)) :
    EdgeIsEquivalence e := by
  have h1 : EdgeIsEquivalence (SSet.Edge.mk' (equivalenceIntervalRestriction F)) :=
    equivalenceIntervalRestriction_isEquivalence F
  have h2 : equivalenceIntervalRestriction F = e.edge := by
    rw [he]; rfl
  have h3 : EdgeIsEquivalence (SSet.Edge.mk' e.edge) := h2 ▸ h1
  exact edgeIsEquivalence_of_edge_eq e (SSet.Edge.mk' e.edge) rfl h3

private lemma uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44 {X Y : SSet.{u}} (f : X ⟶ Y) :
    MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))) =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ f := by
  have hsymm : SSet.yonedaEquiv.symm
      (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) =
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
        MonoidalClosed.curry' f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [hsymm, MonoidalClosed.uncurry_natural_left]
  dsimp only [MonoidalClosed.curry']
  rw [MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl

private noncomputable def twoIsoOfJHomotopy_s44
    {X Y : SSet.QCat.{u}} {a b : X ⟶ Y}
    (H : X.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Y.obj)
    (h0 : CartesianMonoidalCategory.lift (𝟙 X.obj)
        (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u})
          (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) ≫ H = a.hom)
    (h1 : CartesianMonoidalCategory.lift (𝟙 X.obj)
        (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u})
          (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) ≫ H = b.hom) :
    letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
    a ≅ b := by
  have : SSet.Quasicategory ((ihom X.obj).obj Y.obj) := quasicategory_ihom
  let F : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom X.obj).obj Y.obj :=
    MonoidalClosed.curry H
  let H' : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
    equivalenceIntervalInclusion.{u} ≫ F
  let e0 := (SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map H'
  have hsrc : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' a.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective_s44
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, show SSet.stdSimplex.δ (1 : Fin 2) ≫ H' =
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u}) ≫ F from (Category.assoc _ _ _).symm,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0U := ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    have hp2 : (SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u}).app U p.2 =
        (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u})
          (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)).app U p.1 := by
      apply CategoryTheory.Functor.ext
      · intro i j _; exact PUnit.ext _ _
      · intro i
        have hi : (SSet.stdSimplex.δ (1 : Fin 2)).app U p.2 = (SSet.const stdSimplex1Vertex0).app U p.1 := by
          apply SSet.stdSimplex.ext; intro t
          change Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 t) = 0
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 t)]; rfl
        change (equivalenceIntervalInclusion.{u}.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2)).obj i = _
        rw [hi]; rfl
    change H.app U (p.1, (SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u}).app U p.2) = a.hom.app U p.1
    rw [hp2]; exact h0U
  have htgt : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' b.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective_s44
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, show SSet.stdSimplex.δ (0 : Fin 2) ≫ H' =
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u}) ≫ F from (Category.assoc _ _ _).symm,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1U := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    have hp2 : (SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u}).app U p.2 =
        (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u})
          (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)).app U p.1 := by
      apply CategoryTheory.Functor.ext
      · intro i j _; exact PUnit.ext _ _
      · intro i
        have hi : (SSet.stdSimplex.δ (0 : Fin 2)).app U p.2 = (SSet.const stdSimplex1Vertex1).app U p.1 := by
          apply SSet.stdSimplex.ext; intro t
          change Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 t) = 1
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 t)]; rfl
        change (equivalenceIntervalInclusion.{u}.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p.2)).obj i = _
        rw [hi]; rfl
    change H.app U (p.1, (SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u}).app U p.2) = b.hom.app U p.1
    rw [hp2]; exact h1U
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' a.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' b.hom)) :=
    { edge := e0.edge
      src_eq := e0.src_eq.trans hsrc
      tgt_eq := e0.tgt_eq.trans htgt }
  have he : EdgeIsEquivalence e :=
    edgeIsEquivalence_of_nerveEquivalenceIntervalExtension_s44 F e (by
      change H'.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = SSet.yonedaEquiv H'
      rw [← SSet.yonedaEquiv_comp, Category.id_comp])
  exact twoIsoOfInternalHomEquivalenceEdge e he

private lemma internalHomPrecomp_id_s44 (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply uncurry_injective_s44
  dsimp only [internalHomPrecomp]
  rw [MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_pre,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

private lemma isBicategoricalEquivalence_of_op_s44 {X Y : SSet.QCat.{u}} {f : X ⟶ Y}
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
    dsimp [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    rw [hnat, ← Category.assoc, SSet.opFunctorCompOpFunctorIso.inv_hom_id_app]
    exact (Category.id_comp _).symm
  rw [hf]
  exact (isBicategoricalEquivalence_of_qcatIso eX.symm).comp
    (hOpOp.comp (isBicategoricalEquivalence_of_qcatIso eY))



/-! ## Section 4.4: Descent for Locally Constant Left & Right Fibrations

1. **Stage 1a (`singleInterval_locallyConstant_leftFibration_strict_extension`)**:
   Realign `singleInterval_locallyConstant_leftFibrantReplacement_isBicategoricalEquivalence`
   along `equivalenceIntervalInclusion : Δ[1] ⟶ nerve EquivalenceInterval` using
   `leftFibration_realign_of_fiberwise_equiv`.
2. **Stage 1b (`locallyConstantLeftFibration_toPresentation_strict_extension`)**:
   Glue the single-interval strict extensions across `S.toPresentation : X.obj ⟶ S.presentation`
   via coproduct and pushout-of-monomorphism gluing.
3. **Stage 2 (`locallyConstantLeftFibration_locMap_strict_extension`)**:
   Extend strictly across the inner-anodyne map `S.toLocQCat : S.presentation ⟶ S.locQCat.obj`
   via `innerAnodyne_leftFibration_strict_extension`.
4. **Stage 3 (`locallyConstantLeftFibration_descent_of_mappingLocalization`)**:
   Transfer across equivalent localizations via 2-isomorphism transport of left-fibration
   pullbacks, combine with `HasLeftFibrationPullbackLocalization` and
   `leftFibration_descent_of_overL_model_and_pullback_localization`, and dualize to
   `RightFibration` via `SSet.opFunctor` / `S.opSystem`.
-/

/-! ### 1. Stage 1a: Single-Interval Strict Extension -/

/-- Every bi-fibration (`LeftFibration` + `RightFibration`) over `Δ[1]` extends strictly along
`equivalenceIntervalInclusion : Δ[1] ⟶ nerve EquivalenceInterval` to a `LeftFibration`. -/
theorem singleInterval_locallyConstant_leftFibration_strict_extension
    {E : SSet.{u}} (p : E ⟶ (Δ[1] : SSet.{u})) [LeftFibration p] [RightFibration p] :
    ∃ (F : SSet.{u}) (q : F ⟶ CategoryTheory.nerve EquivalenceInterval.{u}),
      LeftFibration q ∧
      ∃ e : pullback equivalenceIntervalInclusion.{u} q ≅ E,
        e.hom ≫ p = pullback.fst equivalenceIntervalInclusion.{u} q := by
  let q := UnderSliceFibrantReplacement.leftFibrantReplacementProj
    (p ≫ equivalenceIntervalInclusion.{u})
  let c : E ⟶ pullback equivalenceIntervalInclusion.{u} q :=
    pullback.lift p
      (UnderSliceFibrantReplacement.toLeftFibrantReplacement
        (p ≫ equivalenceIntervalInclusion.{u}))
      (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj
        (p ≫ equivalenceIntervalInclusion.{u})).symm
  have hcp : c ≫ pullback.fst equivalenceIntervalInclusion.{u} q = p :=
    pullback.lift_fst _ _ _
  have hc_equiv := singleInterval_locallyConstant_leftFibrantReplacement_isBicategoricalEquivalence p
  have hfib : ∀ a : (Δ[1] : SSet.{u}) _⦋0⦌,
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := inferInstance
      have : LeftFibration (pullback.fst equivalenceIntervalInclusion.{u} q) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex (Δ[1] : SSet.{u}) a) p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration
          (pullback.fst (endpointVertex (Δ[1] : SSet.{u}) a)
            (pullback.fst equivalenceIntervalInclusion.{u} q)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (pullback (endpointVertex (Δ[1] : SSet.{u}) a) p) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      have : SSet.Quasicategory
          (pullback (endpointVertex (Δ[1] : SSet.{u}) a)
            (pullback.fst equivalenceIntervalInclusion.{u} q)) :=
        quasicategory_of_leftFibration (pullback.fst _ _)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex (Δ[1] : SSet.{u}) a) p)
            (pullback.snd (endpointVertex (Δ[1] : SSet.{u}) a) p ≫ c)
            (by rw [Category.assoc, hcp, pullback.condition])) :
          (⟨pullback (endpointVertex (Δ[1] : SSet.{u}) a) p, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex (Δ[1] : SSet.{u}) a)
              (pullback.fst equivalenceIntervalInclusion.{u} q), inferInstance⟩) := by
    intro a
    have : LeftFibration (pullback.fst equivalenceIntervalInclusion.{u} q) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    exact isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration
      (B := ⟨(Δ[1] : SSet.{u}), quasicategory_stdSimplex1_s44⟩)
      p (pullback.fst equivalenceIntervalInclusion.{u} q) c hcp hc_equiv a
  obtain ⟨F, q', hq', e, he⟩ := leftFibration_realign_of_fiberwise_equiv equivalenceIntervalInclusion.{u} p q c hcp hfib
  exact ⟨F, q', hq', e, he⟩

/-! ### 2. Stage 1b: Coproduct and Pushout Gluing Across `S.toPresentation` -/

/-- Gluing a family of strict left-fibration extensions over a coproduct. -/
theorem leftFibration_coproduct_glue
    {J : Type u} (A B : J → SSet.{u}) (f : ∀ j, A j ⟶ B j)
    {E : SSet.{u}} (p : E ⟶ ∐ A) [LeftFibration p]
    (hext : ∀ j : J,
      ∃ (Fj : SSet.{u}) (qj : Fj ⟶ B j), LeftFibration qj ∧
        ∃ ej : pullback (f j) qj ≅ pullback (Sigma.ι A j) p,
          ej.hom ≫ pullback.fst (Sigma.ι A j) p = pullback.fst (f j) qj) :
    let φ : (∐ A) ⟶ (∐ B) := Sigma.desc fun j ↦ f j ≫ Sigma.ι B j
    ∃ (F : SSet.{u}) (q : F ⟶ ∐ B), LeftFibration q ∧
      ∃ e : pullback φ q ≅ E, e.hom ≫ p = pullback.fst φ q := by
  intro φ
  let c₁ : Cocone (Discrete.functor A) := Cofan.mk (∐ A) (Sigma.ι A)
  let c₂ : Cocone (Discrete.functor B) := Cofan.mk (∐ B) (Sigma.ι B)
  have h₁ : IsColimit c₁ := coproductIsCoproduct A
  have h₂ : IsColimit c₂ := coproductIsCoproduct B
  have hφ : ∀ j : J, Sigma.ι A j ≫ φ = f j ≫ Sigma.ι B j := fun j ↦
    Sigma.ι_comp_desc (fun j ↦ f j ≫ Sigma.ι B j) j
  let Ej (j : J) : SSet.{u} := pullback (Sigma.ι A j) p
  let pj (j : J) : Ej j ⟶ A j := pullback.fst (Sigma.ι A j) p
  let Fj (j : J) : SSet.{u} := (hext j).choose
  let qj (j : J) : Fj j ⟶ B j := (hext j).choose_spec.choose
  have hqj (j : J) : LeftFibration (qj j) := (hext j).choose_spec.choose_spec.1
  let ej (j : J) : pullback (f j) (qj j) ≅ Ej j :=
    (hext j).choose_spec.choose_spec.2.choose
  have hej (j : J) : (ej j).hom ≫ pj j = pullback.fst (f j) (qj j) :=
    (hext j).choose_spec.choose_spec.2.choose_spec
  let F : SSet.{u} := ∐ Fj
  let q : F ⟶ ∐ B := Sigma.desc fun j ↦ qj j ≫ Sigma.ι B j
  have hpb_j : ∀ j : J, IsPullback (Sigma.ι Fj j) (qj j) q (Sigma.ι B j) := fun j ↦ by
    refine isPullback_of_app_existsUnique (Sigma.ι_comp_desc _ j) fun U y x hyx ↦ ?_
    obtain ⟨j', y₀, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Fj)
      (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U y
    have hq_app : q.app U ((Sigma.ι Fj j').app U y₀) =
        (Sigma.ι B j').app U ((qj j').app U y₀) := by
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Sigma.ι_comp_desc (fun j ↦ qj j ≫ Sigma.ι B j) j') U) y₀
      simpa only [NatTrans.comp_app, types_comp_apply] using this
    change q.app U ((Sigma.ι Fj j').app U y₀) = (c₂.ι.app ⟨j⟩).app U x at hyx
    rw [hq_app] at hyx
    obtain ⟨rfl, hqy⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor B) c₂ h₂ U hyx
    refine ⟨y₀, ⟨rfl, hqy⟩, fun z ⟨hz1, _⟩ ↦ ?_⟩
    obtain ⟨_, hzy⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor Fj)
      (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U hz1
    exact hzy
  have hq_lf : LeftFibration q := by
    refine leftFibration_of_pullback_cover q fun {n} g ↦ ?_
    obtain ⟨j, x, hx⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor B) c₂ h₂ (op ⦋n⦌)
      (SSet.yonedaEquiv g)
    refine ⟨B j, Fj j, Sigma.ι B j, qj j, hqj j, Sigma.ι Fj j, hpb_j j, SSet.yonedaEquiv.symm x, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx
  let hEj (j : J) : Ej j ⟶ F := (ej j).inv ≫ pullback.snd (f j) (qj j) ≫ Sigma.ι Fj j
  have hEj_q (j : J) : hEj j ≫ q = pj j ≫ Sigma.ι A j ≫ φ := by
    dsimp only [hEj, q]
    rw [Category.assoc, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc (pullback.snd _ _),
      ← pullback.condition, Category.assoc, ← hφ j, ← Category.assoc (pullback.fst _ _),
      ← hej j]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let cE : Cocone (Discrete.functor Ej) :=
    { pt := E
      ι := Discrete.natTrans fun ⟨j⟩ ↦ pullback.snd (Sigma.ι A j) p }
  have hcE : IsColimit cE := by
    refine IsColimit.mk (fun s ↦
      { app := fun U ↦ TypeCat.ofHom fun e ↦
          let hex := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ U (p.app U e)
          let j := hex.choose
          let x := hex.choose_spec.choose
          have hx : (Sigma.ι A j).app U x = p.app U e := hex.choose_spec.choose_spec
          let z : (Ej j).obj U := SSet.yonedaEquiv
            (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]))
          (s.ι.app ⟨j⟩).app U z
        naturality := fun U V ψ ↦ by
          ext e
          dsimp only [types_comp_apply]
          let hexU := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ U (p.app U e)
          let hexV := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ V (p.app V (E.map ψ e))
          have hnat_p := NatTrans.naturality_apply p ψ e
          have hnat_c := NatTrans.naturality_apply (Sigma.ι A hexU.choose) ψ hexU.choose_spec.choose
          have heq_c : (c₁.ι.app ⟨hexV.choose⟩).app V hexV.choose_spec.choose =
              (c₁.ι.app ⟨hexU.choose⟩).app V ((A hexU.choose).map ψ hexU.choose_spec.choose) :=
            hexV.choose_spec.choose_spec.trans (hnat_p.trans
              ((congrArg ((∐ A).map ψ) hexU.choose_spec.choose_spec.symm).trans hnat_c.symm))
          obtain ⟨hj, hx⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor A) c₁ h₁ V heq_c
          let jU := hexU.choose
          let jV := hexV.choose
          let xU := hexU.choose_spec.choose
          let xV := hexV.choose_spec.choose
          have hxU : (Sigma.ι A jU).app U xU = p.app U e := hexU.choose_spec.choose_spec
          have hxV : (Sigma.ι A jV).app V xV = p.app V (E.map ψ e) := hexV.choose_spec.choose_spec
          let zU : (Ej jU).obj U := SSet.yonedaEquiv
            (pullback.lift (SSet.yonedaEquiv.symm xU) (SSet.yonedaEquiv.symm e) (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxU]))
          change (s.ι.app ⟨jV⟩).app V _ = s.pt.map ψ ((s.ι.app ⟨jU⟩).app U zU)
          have hns := NatTrans.naturality_apply (s.ι.app ⟨jU⟩) ψ zU
          change (s.ι.app ⟨jU⟩).app V ((Ej jU).map ψ zU) = s.pt.map ψ ((s.ι.app ⟨jU⟩).app U zU) at hns
          rw [← hns]
          suffices ∀ (j₁ : J) (x₁ : (A j₁).obj V)
              (hx₁ : (Sigma.ι A j₁).app V x₁ = p.app V (E.map ψ e))
              (hj₁ : j₁ = jU) (hx₁_eq : hj₁ ▸ x₁ = (A jU).map ψ xU),
              (s.ι.app ⟨j₁⟩).app V (SSet.yonedaEquiv
                (pullback.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm (E.map ψ e)) (by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx₁]))) =
              (s.ι.app ⟨jU⟩).app V ((Ej jU).map ψ zU) from this jV xV hxV hj hx
          rintro _ x₁ hx₁ rfl hx₁_eq
          dsimp only at hx₁_eq
          apply congrArg ((s.ι.app ⟨jU⟩).app V)
          apply SSet.yonedaEquiv.symm.injective
          apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply,
              SSet.yonedaEquiv_comp]; erw [Equiv.apply_symm_apply]
            have h2 : (pullback.fst (Sigma.ι A jU) p).app V ((Ej jU).map ψ zU) = (A jU).map ψ xU := by
              rw [NatTrans.naturality_apply (pullback.fst (Sigma.ι A jU) p) ψ zU]
              apply congrArg ((A jU).map ψ)
              dsimp only [zU]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
            exact hx₁_eq.trans h2.symm
          · apply SSet.yonedaEquiv.injective
            rw [Equiv.symm_apply_apply, pullback.lift_snd, Equiv.apply_symm_apply,
              SSet.yonedaEquiv_comp]; erw [Equiv.apply_symm_apply]
            have h2 : (pullback.snd (Sigma.ι A jU) p).app V ((Ej jU).map ψ zU) = E.map ψ e := by
              rw [NatTrans.naturality_apply (pullback.snd (Sigma.ι A jU) p) ψ zU]
              apply congrArg (E.map ψ)
              dsimp only [zU]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
            exact h2.symm })
      (fun s ⟨j⟩ ↦ by
        ext U z
        dsimp only [cE, Discrete.natTrans_app, NatTrans.comp_app, types_comp_apply]
        let e := (pullback.snd (Sigma.ι A j) p).app U z
        let hex := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ U (p.app U e)
        have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := Sigma.ι A j) (g := p)) U) z
        simp only [NatTrans.comp_app, types_comp_apply] at hc
        have heq_c : (c₁.ι.app ⟨hex.choose⟩).app U hex.choose_spec.choose =
            (c₁.ι.app ⟨j⟩).app U ((pullback.fst (Sigma.ι A j) p).app U z) :=
          hex.choose_spec.choose_spec.trans hc.symm
        obtain ⟨hj, hx⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor A) c₁ h₁ U heq_c
        let j' := hex.choose
        let x' := hex.choose_spec.choose
        have hx' : (Sigma.ι A j').app U x' = p.app U e := hex.choose_spec.choose_spec
        change (s.ι.app ⟨j'⟩).app U _ = (s.ι.app ⟨j⟩).app U z
        suffices ∀ (j₁ : J) (x₁ : (A j₁).obj U)
            (hx₁ : (Sigma.ι A j₁).app U x₁ = p.app U e)
            (hj₁ : j₁ = j) (hx₁_eq : hj₁ ▸ x₁ = (pullback.fst (Sigma.ι A j) p).app U z),
            (s.ι.app ⟨j₁⟩).app U (SSet.yonedaEquiv
              (pullback.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm e) (by
                apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx₁]))) =
            (s.ι.app ⟨j⟩).app U z from this j' x' hx' hj hx
        rintro j₁ x₁ hx₁ rfl hx₁_eq
        dsimp only at hx₁_eq
        apply congrArg ((s.ι.app ⟨j₁⟩).app U)
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply,
            SSet.yonedaEquiv_comp]; erw [Equiv.apply_symm_apply]
          exact hx₁_eq
        · apply SSet.yonedaEquiv.injective
          rw [Equiv.symm_apply_apply, pullback.lift_snd, Equiv.apply_symm_apply,
            SSet.yonedaEquiv_comp]; erw [Equiv.apply_symm_apply])
      (fun s m hm ↦ by
        ext U e
        let hex := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ U (p.app U e)
        let j := hex.choose
        let x := hex.choose_spec.choose
        have hx : (Sigma.ι A j).app U x = p.app U e := hex.choose_spec.choose_spec
        let z : (Ej j).obj U := SSet.yonedaEquiv
          (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]))
        have hz : (pullback.snd (Sigma.ι A j) p).app U z = e := by
          dsimp only [z]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
        have hmj := ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨j⟩) U) z
        simp only [cE, Discrete.natTrans_app, NatTrans.comp_app, types_comp_apply] at hmj
        exact (congrArg (m.app U) hz.symm).trans hmj)
  let hE : E ⟶ F := hcE.desc { pt := F, ι := Discrete.natTrans fun ⟨j⟩ ↦ hEj j }
  have hE_comp : ∀ j, pullback.snd (Sigma.ι A j) p ≫ hE = hEj j := fun j ↦
    hcE.fac { pt := F, ι := Discrete.natTrans fun ⟨j⟩ ↦ hEj j } ⟨j⟩
  have hE_q : hE ≫ q = p ≫ φ := by
    refine hcE.hom_ext fun ⟨j⟩ ↦ ?_
    change pullback.snd (Sigma.ι A j) p ≫ hE ≫ q = pullback.snd (Sigma.ι A j) p ≫ p ≫ φ
    rw [← Category.assoc, hE_comp j, hEj_q j, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hpb_E : IsPullback hE p q φ := by
    refine isPullback_of_app_existsUnique hE_q fun U y x hyx ↦ ?_
    obtain ⟨j, x₀, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor A) c₁ h₁ U x
    obtain ⟨j', y₀, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Fj)
      (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U y
    change q.app U ((Sigma.ι Fj j').app U y₀) = _ at hyx
    have hq_app : q.app U ((Sigma.ι Fj j').app U y₀) = (Sigma.ι B j').app U ((qj j').app U y₀) := by
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Sigma.ι_comp_desc (fun j ↦ qj j ≫ Sigma.ι B j) j') U) y₀
      simpa only [NatTrans.comp_app, types_comp_apply] using this
    have hφ_app : φ.app U ((Sigma.ι A j).app U x₀) = (Sigma.ι B j).app U ((f j).app U x₀) := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ j) U) x₀
      simpa only [NatTrans.comp_app, types_comp_apply] using this
    change (q.app U) ((Sigma.ι Fj j').app U y₀) = φ.app U ((Sigma.ι A j).app U x₀) at hyx
    rw [hq_app, hφ_app] at hyx
    obtain ⟨rfl, hqy⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor B) c₂ h₂ U hyx.symm
    let zP : (pullback (f j) (qj j)).obj U := SSet.yonedaEquiv
      (pullback.lift (SSet.yonedaEquiv.symm x₀) (SSet.yonedaEquiv.symm y₀) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hqy))
    let e₀ : (Ej j).obj U := (ej j).hom.app U zP
    refine ⟨(pullback.snd (Sigma.ι A j) p).app U e₀, ⟨?_, ?_⟩, fun e' ⟨he'1, he'2⟩ ↦ ?_⟩
    · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hE_comp j) U) e₀
      simp only [NatTrans.comp_app, types_comp_apply] at h1
      rw [h1]
      dsimp only [hEj, e₀]
      have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j).hom_inv_id U) zP
      simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hinv
      change (Sigma.ι Fj j).app U ((pullback.snd (f j) (qj j)).app U
        ((ej j).inv.app U ((ej j).hom.app U zP))) = _
      rw [hinv]
      apply congrArg ((Sigma.ι Fj j).app U)
      dsimp only [zP]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    · have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := Sigma.ι A j) (g := p)) U) e₀
      simp only [NatTrans.comp_app, types_comp_apply] at h1
      rw [← h1]
      apply congrArg ((Sigma.ι A j).app U)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hej j) U) zP
      simp only [NatTrans.comp_app, types_comp_apply] at h2
      change (pj j).app U ((ej j).hom.app U zP) = x₀
      rw [h2]
      dsimp only [zP]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    · obtain ⟨j₂, e₂, rfl⟩ := sset_coproduct_app_jointly_surjective (Discrete.functor Ej) cE hcE U e'
      have hp2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := Sigma.ι A j₂) (g := p)) U) e₂
      simp only [NatTrans.comp_app, types_comp_apply] at hp2
      change p.app U ((pullback.snd (Sigma.ι A j₂) p).app U e₂) = (Sigma.ι A j).app U x₀ at he'2
      rw [← hp2] at he'2
      obtain ⟨rfl, hpe⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor A) c₁ h₁ U he'2
      apply congrArg ((pullback.snd (Sigma.ι A j₂) p).app U)
      have he1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hE_comp j₂) U) e₂
      simp only [NatTrans.comp_app, types_comp_apply] at he1
      change hE.app U ((pullback.snd (Sigma.ι A j₂) p).app U e₂) = (Sigma.ι Fj j₂).app U y₀ at he'1
      rw [he1] at he'1
      dsimp only [hEj] at he'1
      obtain ⟨_, hy2⟩ := sset_coproduct_app_injective_and_disjoint (Discrete.functor Fj)
        (Cofan.mk (∐ Fj) (Sigma.ι Fj)) (coproductIsCoproduct Fj) U he'1
      have hz_eq : (ej j₂).inv.app U e₂ = zP := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have hpf := ConcreteCategory.congr_hom (NatTrans.congr_app (hej j₂) U) ((ej j₂).inv.app U e₂)
          have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j₂).inv_hom_id U) e₂
          simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hpf hinv
          rw [hinv] at hpf
          dsimp only at hpe
          change (pj j₂).app U e₂ = x₀ at hpe
          rw [← hpf, hpe]
          dsimp only [zP]
          rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          dsimp only [zP]
          rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
          exact hy2
      have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app (ej j₂).inv_hom_id U) e₂
      simp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at hinv
      rw [← hinv, hz_eq]
  exact ⟨F, q, hq_lf, isoPullbackOfIsPullback hpb_E, isoPullbackOfIsPullback_hom_comp hpb_E⟩

/-- Gluing a `LeftFibration pB : EB ⟶ B` with a `LeftFibration qA' : FA' ⟶ A'` along a pushout
square `IsPushout f g f' g'` where `f` is a monomorphism and `pullback f qA' ≅ pullback g pB`
over `A`. -/
theorem leftFibration_pushout_glue_of_mono
    {A A' B B' : SSet.{u}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout f g g' f') [Mono f]
    {EB : SSet.{u}} (pB : EB ⟶ B) [LeftFibration pB]
    {FA' : SSet.{u}} (qA' : FA' ⟶ A') [LeftFibration qA']
    (eA : pullback f qA' ≅ pullback g pB)
    (heA : eA.hom ≫ pullback.fst g pB = pullback.fst f qA') :
    ∃ (FB' : SSet.{u}) (qB' : FB' ⟶ B'), LeftFibration qB' ∧
      ∃ e : pullback f' qB' ≅ EB, e.hom ≫ pB = pullback.fst f' qB' := by
  let EA := pullback g pB
  let pA : EA ⟶ A := pullback.fst g pB
  let hAB : EA ⟶ EB := pullback.snd g pB
  have hpbA' : IsPullback (eA.inv ≫ pullback.snd f qA') pA qA' f :=
    isPullback_of_isoPullback eA heA
  let hAA' : EA ⟶ FA' := eA.inv ≫ pullback.snd f qA'
  have : Mono hAA' := by
    have : Mono (pullback.snd f qA') := pullback.snd_of_mono
    exact mono_comp eA.inv (pullback.snd f qA')
  let FB' := pushout hAB hAA'
  have hq_comm : hAB ≫ pB ≫ f' = hAA' ≫ qA' ≫ g' := by
    rw [← Category.assoc, ← pullback.condition (f := g) (g := pB), Category.assoc, ← sq.w,
      ← Category.assoc, ← hpbA'.w, Category.assoc]
  let qB' : FB' ⟶ B' := pushout.desc (pB ≫ f') (qA' ≫ g') hq_comm
  have sqE : IsPushout hAB hAA' (pushout.inl hAB hAA') (pushout.inr hAB hAA') :=
    IsPushout.of_hasPushout hAB hAA'
  have hpbB : IsPullback (pushout.inl hAB hAA') pB qB' f' := by
    refine isPullback_of_app_existsUnique (by simp [qB']) fun U y b hyb ↦ ?_
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
    have hinjF : Function.Injective (f.app U) := (CategoryTheory.mono_iff_injective (f.app U)).1 inferInstance
    have hinjHA : Function.Injective (hAA'.app U) := (CategoryTheory.mono_iff_injective (hAA'.app U)).1 inferInstance
    have hB' := type_pushout_of_injective (sq.flip.map ev) hinjF
    have hFB' := type_pushout_of_injective (sqE.map ev) hinjHA
    dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB' hFB'
    have hq_inl : ∀ eB, qB'.app U ((pushout.inl hAB hAA').app U eB) = f'.app U (pB.app U eB) := fun eB ↦ by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) eB
      simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
    have hq_inr : ∀ xA', qB'.app U ((pushout.inr hAB hAA').app U xA') = g'.app U (qA'.app U xA') := fun xA' ↦ by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) xA'
      simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
    rcases hFB'.2.1 y with ⟨eB, rfl⟩ | ⟨xA', rfl, hnotA⟩
    · rw [hq_inl] at hyb
      refine ⟨eB, ⟨rfl, hB'.1 hyb⟩, fun eB' ⟨h1, _⟩ ↦ hFB'.1 h1⟩
    · rw [hq_inr] at hyb
      obtain ⟨a, hfa, _⟩ := (hB'.2.2.1 b (qA'.app U xA')).1 hyb.symm
      let eA0 : EA.obj U := SSet.yonedaEquiv
        (hpbA'.lift (SSet.yonedaEquiv.symm xA') (SSet.yonedaEquiv.symm a) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hfa.symm))
      exfalso
      refine hnotA ⟨eA0, ?_⟩
      dsimp only [eA0]
      rw [← SSet.yonedaEquiv_comp, hpbA'.lift_fst, Equiv.apply_symm_apply]
  have hpbA'_out : IsPullback (pushout.inr hAB hAA') qA' qB' g' := by
    refine isPullback_of_app_existsUnique (by simp [qB']) fun U y a' hya' ↦ ?_
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj U
    have hinjF : Function.Injective (f.app U) := (CategoryTheory.mono_iff_injective (f.app U)).1 inferInstance
    have hinjHA : Function.Injective (hAA'.app U) := (CategoryTheory.mono_iff_injective (hAA'.app U)).1 inferInstance
    have hB' := type_pushout_of_injective (sq.flip.map ev) hinjF
    have hFB' := type_pushout_of_injective (sqE.map ev) hinjHA
    dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB' hFB'
    have hq_inl : ∀ eB, qB'.app U ((pushout.inl hAB hAA').app U eB) = f'.app U (pB.app U eB) := fun eB ↦ by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) eB
      simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
    have hq_inr : ∀ xA', qB'.app U ((pushout.inr hAB hAA').app U xA') = g'.app U (qA'.app U xA') := fun xA' ↦ by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc (pB ≫ f') (qA' ≫ g') hq_comm) U) xA'
      simpa only [qB', NatTrans.comp_app, types_comp_apply] using this
    rcases hFB'.2.1 y with ⟨eB, rfl⟩ | ⟨xA', rfl, hnotA⟩
    · rw [hq_inl] at hya'
      obtain ⟨a, hfa, hga⟩ := (hB'.2.2.1 (pB.app U eB) a').1 hya'
      let eA0 : EA.obj U := SSet.yonedaEquiv
        (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm eB) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hga))
      have heA0_AB : hAB.app U eA0 = eB := by
        dsimp only [eA0, hAB]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      have heA0_pA : pA.app U eA0 = a := by
        dsimp only [eA0, pA]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      refine ⟨hAA'.app U eA0, ⟨?_, ?_⟩, fun x' ⟨hx'1, hx'2⟩ ↦ ?_⟩
      · have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sqE.w U) eA0
        simp only [NatTrans.comp_app, types_comp_apply, heA0_AB] at hw
        exact hw.symm
      · have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hpbA'.w U) eA0
        simp only [NatTrans.comp_app, types_comp_apply] at hw
        exact hw.trans (by rw [heA0_pA]; exact hfa)
      · obtain ⟨eA1, h1, h2⟩ := (hFB'.2.2.1 eB x').1 hx'1.symm
        have heA1_pA : pA.app U eA1 = a := by
          apply hinjF
          have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hpbA'.w U) eA1
          simp only [NatTrans.comp_app, types_comp_apply] at hw
          change qA'.app U (hAA'.app U eA1) = f.app U (pA.app U eA1) at hw
          rw [h1] at hw
          exact hw.symm.trans (hx'2.trans hfa.symm)
        have heA_eq : eA1 = eA0 := by
          apply SSet.yonedaEquiv.symm.injective
          apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact heA1_pA.trans heA0_pA.symm
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact h2.trans heA0_AB.symm
        rw [← h1, heA_eq]
    · rw [hq_inr] at hya'
      have hnot_f : ¬∃ a, f.app U a = qA'.app U xA' := by
        rintro ⟨a, ha⟩
        let eA0 : EA.obj U := SSet.yonedaEquiv
          (hpbA'.lift (SSet.yonedaEquiv.symm xA') (SSet.yonedaEquiv.symm a) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact ha.symm))
        refine hnotA ⟨eA0, ?_⟩
        dsimp only [eA0]; rw [← SSet.yonedaEquiv_comp, hpbA'.lift_fst, Equiv.apply_symm_apply]
      refine ⟨xA', ⟨rfl, hB'.2.2.2 _ _ hya' hnot_f⟩, fun x' ⟨hx'1, _⟩ ↦ ?_⟩
      exact (hFB'.2.2.2 _ _ hx'1.symm hnotA).symm
  have hqB'_lf : LeftFibration qB' := by
    refine leftFibration_of_pullback_cover qB' fun {n} s ↦ ?_
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
    have hinjF : Function.Injective (f.app (op ⦋n⦌)) :=
      (CategoryTheory.mono_iff_injective (f.app (op ⦋n⦌))).1 inferInstance
    have hB' := type_pushout_of_injective (sq.flip.map ev) hinjF
    dsimp only [ev, evaluation_obj_obj, evaluation_obj_map] at hB'
    rcases hB'.2.1 (SSet.yonedaEquiv s) with ⟨b, hb⟩ | ⟨a', ha', _⟩
    · refine ⟨B, EB, f', pB, inferInstance, pushout.inl hAB hAA', hpbB, SSet.yonedaEquiv.symm b, ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
    · refine ⟨A', FA', g', qA', inferInstance, pushout.inr hAB hAA', hpbA'_out, SSet.yonedaEquiv.symm a', ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha']
  exact ⟨FB', qB', hqB'_lf, isoPullbackOfIsPullback hpbB, isoPullbackOfIsPullback_hom_comp hpbB⟩

/-- `S.intervalsToEquivalences : (∐ S.intervalFamily) ⟶ (∐ S.equivalenceFamily)` is a
monomorphism. -/
lemma mono_intervalsToEquivalences {X : SSet.QCat.{u}} {W : EdgeMarking X.obj}
    (S : EquivalenceForcingSystem X W) : Mono S.intervalsToEquivalences := by
  have hmono_app : ∀ U, Mono (S.intervalsToEquivalences.app U) := fun U ↦ by
    rw [CategoryTheory.mono_iff_injective]
    intro x₁ x₂ hx
    let c₁ : Cocone (Discrete.functor S.intervalFamily) :=
      Cofan.mk (∐ S.intervalFamily) (Sigma.ι S.intervalFamily)
    let c₂ : Cocone (Discrete.functor S.equivalenceFamily) :=
      Cofan.mk (∐ S.equivalenceFamily) (Sigma.ι S.equivalenceFamily)
    obtain ⟨a₁, y₁, rfl⟩ := sset_coproduct_app_jointly_surjective
      (Discrete.functor S.intervalFamily) c₁ (coproductIsCoproduct S.intervalFamily) U x₁
    obtain ⟨a₂, y₂, rfl⟩ := sset_coproduct_app_jointly_surjective
      (Discrete.functor S.intervalFamily) c₁ (coproductIsCoproduct S.intervalFamily) U x₂
    have hfac : ∀ (a : S.Idx) (y : (S.intervalFamily a).obj U),
        S.intervalsToEquivalences.app U ((Sigma.ι S.intervalFamily a).app U y) =
          (Sigma.ι S.equivalenceFamily a).app U (equivalenceIntervalInclusion.{u}.app U y) := fun a y ↦ by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Sigma.ι_comp_desc (f := S.intervalFamily)
          (fun a ↦ equivalenceIntervalInclusion.{u} ≫ Sigma.ι S.equivalenceFamily a) a) U) y
      exact h
    change S.intervalsToEquivalences.app U ((Sigma.ι S.intervalFamily a₁).app U y₁) =
      S.intervalsToEquivalences.app U ((Sigma.ι S.intervalFamily a₂).app U y₂) at hx
    rw [hfac, hfac] at hx
    obtain ⟨rfl, hy⟩ := sset_coproduct_app_injective_and_disjoint
      (Discrete.functor S.equivalenceFamily) c₂ (coproductIsCoproduct S.equivalenceFamily) U hx
    dsimp only at hy
    have hinj : Function.Injective (equivalenceIntervalInclusion.{u}.app U) :=
      (CategoryTheory.mono_iff_injective (equivalenceIntervalInclusion.{u}.app U)).1 inferInstance
    rw [hinj hy]
  exact NatTrans.mono_of_mono_app S.intervalsToEquivalences

/-- **Stage 1 (Presentation Extension)**: Every `W`-locally constant `LeftFibration p : E ⟶ X.obj`
extends strictly along `S.toPresentation : X.obj ⟶ S.presentation` to a `LeftFibration`. -/
theorem locallyConstantLeftFibration_toPresentation_strict_extension
    {X : SSet.QCat.{u}} {W : EdgeMarking X.obj} (S : EquivalenceForcingSystem X W)
    {E : SSet.{u}} (p : E ⟶ X.obj) [LeftFibration p]
    (hp_lc : LocallyConstantLeftFibration W p) :
    ∃ (E_pres : SSet.{u}) (q_pres : E_pres ⟶ S.presentation),
      LeftFibration q_pres ∧
      ∃ e : pullback S.toPresentation q_pres ≅ E,
        e.hom ≫ p = pullback.fst S.toPresentation q_pres := by
  let EA := pullback S.intervalsToBase p
  let pA : EA ⟶ ∐ S.intervalFamily := pullback.fst S.intervalsToBase p
  have : LeftFibration pA := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have hext_j : ∀ a : S.Idx,
      ∃ (Fa : SSet.{u}) (qa : Fa ⟶ S.equivalenceFamily a), LeftFibration qa ∧
        ∃ ea : pullback equivalenceIntervalInclusion.{u} qa ≅ pullback (Sigma.ι S.intervalFamily a) pA,
          ea.hom ≫ pullback.fst (Sigma.ι S.intervalFamily a) pA =
            pullback.fst equivalenceIntervalInclusion.{u} qa := by
    intro a
    have hpb_paste : IsPullback (pullback.fst (Sigma.ι S.intervalFamily a) pA)
        (pullback.snd (Sigma.ι S.intervalFamily a) pA ≫ pullback.snd S.intervalsToBase p)
        (S.arrow a) p := by
      have hcomp : Sigma.ι S.intervalFamily a ≫ S.intervalsToBase = S.arrow a :=
        Sigma.ι_comp_desc S.arrow a
      have hp := (IsPullback.of_hasPullback (Sigma.ι S.intervalFamily a) pA).paste_vert
        (IsPullback.of_hasPullback S.intervalsToBase p)
      rwa [hcomp] at hp
    let iso_a : pullback (Sigma.ι S.intervalFamily a) pA ≅ pullback (S.arrow a) p :=
      hpb_paste.isoIsPullback _ _ (IsPullback.of_hasPullback (S.arrow a) p)
    have hiso_fst : iso_a.hom ≫ pullback.fst (S.arrow a) p =
        pullback.fst (Sigma.ι S.intervalFamily a) pA :=
      IsPullback.isoIsPullback_hom_fst _ _ _ _
    have : LeftFibration (pullback.fst (S.arrow a) p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : RightFibration (pullback.fst (S.arrow a) p) := by
      have hmrk := hp_lc (SSet.yonedaEquiv (S.arrow a)) (S.arrow_marked a)
      have heq : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (S.arrow a)) = S.arrow a :=
        Equiv.symm_apply_apply _ _
      exact heq ▸ hmrk
    obtain ⟨Fa, qa, hqa, ea, hea⟩ :=
      singleInterval_locallyConstant_leftFibration_strict_extension (pullback.fst (S.arrow a) p)
    refine ⟨Fa, qa, hqa, ea.trans iso_a.symm, ?_⟩
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← hiso_fst, ← Category.assoc iso_a.inv,
      iso_a.inv_hom_id, Category.id_comp, hea]
  obtain ⟨FJ, qJ, hqJ, eJ, heJ⟩ :=
    leftFibration_coproduct_glue S.intervalFamily S.equivalenceFamily
      (fun _ ↦ equivalenceIntervalInclusion.{u}) pA hext_j
  have : Mono S.intervalsToEquivalences := mono_intervalsToEquivalences S
  have sq : IsPushout S.intervalsToEquivalences S.intervalsToBase
      (pushout.inr S.intervalsToBase S.intervalsToEquivalences) S.toPresentation :=
    (IsPushout.of_hasPushout S.intervalsToBase S.intervalsToEquivalences).flip
  exact leftFibration_pushout_glue_of_mono sq p qJ eJ heJ

/-! ### 3. Stage 2: Strict Extension Across `S.locMap = S.toPresentation ≫ S.toLocQCat` -/

/-- **Stage 2 (Localization Model Extension)**: Every `W`-locally constant `LeftFibration`
`p : E ⟶ X.obj` extends strictly along `S.locMap.hom : X.obj ⟶ S.locQCat.obj` to a
`LeftFibration q : F ⟶ S.locQCat.obj` with `pullback S.locMap.hom q ≅ E` over `X.obj`. -/
theorem locallyConstantLeftFibration_locMap_strict_extension
    {X : SSet.QCat.{u}} {W : EdgeMarking X.obj} (S : EquivalenceForcingSystem X W)
    {E : SSet.{u}} (p : E ⟶ X.obj) [LeftFibration p]
    (hp_lc : LocallyConstantLeftFibration W p) :
    ∃ (F : SSet.{u}) (q : F ⟶ S.locQCat.obj), LeftFibration q ∧
      ∃ e : pullback S.locMap.hom q ≅ E, e.hom ≫ p = pullback.fst S.locMap.hom q := by
  obtain ⟨E_pres, q_pres, hq_pres, e₁, he₁⟩ :=
    locallyConstantLeftFibration_toPresentation_strict_extension S p hp_lc
  obtain ⟨F, q, hq, e₂, he₂⟩ :=
    innerAnodyne_leftFibration_strict_extension S.toLocQCat S.toLocQCat_innerAnodyne q_pres
  have hpb₁ : IsPullback (e₁.inv ≫ pullback.snd S.toPresentation q_pres) p q_pres S.toPresentation :=
    isPullback_of_isoPullback e₁ he₁
  have hpb₂ : IsPullback (e₂.inv ≫ pullback.snd S.toLocQCat q) q_pres q S.toLocQCat :=
    isPullback_of_isoPullback e₂ he₂
  have hpb : IsPullback
      ((e₁.inv ≫ pullback.snd S.toPresentation q_pres) ≫ (e₂.inv ≫ pullback.snd S.toLocQCat q))
      p q S.locMap.hom :=
    hpb₁.paste_horiz hpb₂
  exact ⟨F, q, hq, isoPullbackOfIsPullback hpb, isoPullbackOfIsPullback_hom_comp hpb⟩

/-! ### 4. Stage 3: 2-Iso Pullback Transport, Descent for Any Localization, and Right Dual -/

/-- Involution on `nerve EquivalenceInterval.{u}` swapping `0` and `1`. -/
private def equivIntervalSwapFunctor_s44 : EquivalenceInterval.{u} ⥤ EquivalenceInterval.{u} where
  obj
    | .zero => .one
    | .one => .zero
  map _ := PUnit.unit

private def equivIntervalSwapIso_s44 :
    CategoryTheory.nerve EquivalenceInterval.{u} ≅ CategoryTheory.nerve EquivalenceInterval.{u} where
  hom := CategoryTheory.nerveMap equivIntervalSwapFunctor_s44
  inv := CategoryTheory.nerveMap equivIntervalSwapFunctor_s44
  hom_inv_id := by
    ext U x
    apply CategoryTheory.Functor.ext
    · intro i j _; exact PUnit.ext _ _
    · intro i
      change equivIntervalSwapFunctor_s44.obj (equivIntervalSwapFunctor_s44.obj (x.obj i)) = x.obj i
      cases x.obj i <;> rfl
  inv_hom_id := by
    ext U x
    apply CategoryTheory.Functor.ext
    · intro i j _; exact PUnit.ext _ _
    · intro i
      change equivIntervalSwapFunctor_s44.obj (equivIntervalSwapFunctor_s44.obj (x.obj i)) = x.obj i
      cases x.obj i <;> rfl

/-- Contraction homotopy `J ⊗ J ⟶ J` from `const b` (at `0`) to `id` (at `1`). -/
private def equivIntervalContract_s44 (b : EquivalenceInterval.{u}) :
    CategoryTheory.nerve EquivalenceInterval.{u} ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} where
  app U := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ match p.1.obj i with
        | .zero => b
        | .one => p.2.obj i
      map := fun _ ↦ PUnit.unit }
  naturality _ _ _ := by
    ext p
    apply CategoryTheory.Functor.ext
    · intro i j _; exact PUnit.ext _ _
    · intro i; rfl

/-- Both `0`-section and `1`-section `A ⟶ A ⊗ nerve EquivalenceInterval` are bicategorical
equivalences for any quasicategory `A`. -/
private theorem section_isBicategoricalEquivalence
    (A : SSet.QCat.{u}) (b : EquivalenceInterval.{u}) :
    have : SSet.Quasicategory (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) :=
      quasicategory_tensor
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (CartesianMonoidalCategory.lift (𝟙 A.obj)
          (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u}) (CategoryTheory.nerveEquiv.symm b))) :
        A ⟶ ⟨A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) := by
  have : SSet.Quasicategory (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) :=
    quasicategory_tensor
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let sec : A ⟶ ⟨A.obj ⊗ J, inferInstance⟩ :=
    ObjectProperty.homMk
      (CartesianMonoidalCategory.lift (𝟙 A.obj)
        (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm b)))
  let pr : (⟨A.obj ⊗ J, inferInstance⟩ : SSet.QCat.{u}) ⟶ A :=
    ObjectProperty.homMk (CartesianMonoidalCategory.fst A.obj _)
  have hsec_pr : sec ≫ pr = 𝟙 A := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact CartesianMonoidalCategory.lift_fst _ _
  let H' : (A.obj ⊗ J) ⊗ J ⟶ A.obj ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _)
        (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫
        equivIntervalContract_s44 b)
  have hiso_pr_sec : Nonempty (pr ≫ sec ≅ 𝟙 _) :=
    ⟨twoIsoOfJHomotopy_s44 (X := ⟨A.obj ⊗ J, inferInstance⟩) (Y := ⟨A.obj ⊗ J, inferInstance⟩)
      (a := pr ≫ sec) (b := 𝟙 _) H'
      (by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, j⟩
        apply Prod.ext
        · rfl
        · apply CategoryTheory.Functor.ext
          · intro i k _; exact PUnit.ext _ _
          · intro i; rfl)
      (by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, j⟩
        apply Prod.ext
        · rfl
        · apply CategoryTheory.Functor.ext
          · intro i k _; exact PUnit.ext _ _
          · intro i; rfl)⟩
  obtain ⟨α⟩ := hiso_pr_sec
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hsec_pr.symm) α, rfl⟩

/-- **2-isomorphism transport of left-fibration pullbacks**: given a 2-isomorphism `α : f₀ ≅ f₁`
between maps `A ⟶ L` in `SSet.QCat` and a `LeftFibration q : F ⟶ L.obj`, there exists a map
`u : pullback f₁.hom q ⟶ pullback f₀.hom q` over `A.obj` which is a bicategorical equivalence. -/
theorem leftFibration_pullback_twoIso_equiv
    {A L : SSet.QCat.{u}} {f₀ f₁ : A ⟶ L} (α : f₀ ≅ f₁)
    {F : SSet.{u}} (q : F ⟶ L.obj) [LeftFibration q] :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory A.obj := A.property
    have : LeftFibration (pullback.fst f₀.hom q) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst f₁.hom q) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (pullback f₀.hom q) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    have : SSet.Quasicategory (pullback f₁.hom q) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    ∃ (u : pullback f₁.hom q ⟶ pullback f₀.hom q),
      u ≫ pullback.fst f₀.hom q = pullback.fst f₁.hom q ∧
      IsBicategoricalEquivalence
        (ObjectProperty.homMk u :
          (⟨pullback f₁.hom q, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback f₀.hom q, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory ((ihom A.obj).obj L.obj) := @quasicategory_ihom A.obj L.obj L.property
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  have : SSet.Quasicategory (A.obj ⊗ J) := quasicategory_tensor
  let e := internalHomEdgeOfTwoIso α
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence α
  let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence e he
  let Φ : A.obj ⊗ J ⟶ L.obj := MonoidalClosed.uncurry ext.map
  let j0 : A.obj ⟶ A.obj ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 A.obj)
      (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u}) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero))
  let j1 : A.obj ⟶ A.obj ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 A.obj)
      (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u}) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne))
  have huncurry_const : ∀ (b : EquivalenceInterval.{u}),
      CartesianMonoidalCategory.lift (𝟙 A.obj)
          (SSet.const (Y := CategoryTheory.nerve EquivalenceInterval.{u}) (CategoryTheory.nerveEquiv.symm b)) ≫ Φ =
        internalHomVertexMap A.obj L.obj
          (ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm b)) := by
    intro b
    dsimp only [Φ, internalHomVertexMap]
    let vb : J _⦋0⦌ := CategoryTheory.nerveEquiv.symm b
    have h1 : CartesianMonoidalCategory.lift (𝟙 A.obj) (SSet.const vb) =
        (ρ_ A.obj).inv ≫ MonoidalCategory.whiskerLeft A.obj (SSet.const vb) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.assoc, ← MonoidalClosed.uncurry_natural_left]
    have hconst : SSet.const vb ≫ ext.map =
        (SSet.unitHomEquiv ((ihom A.obj).obj L.obj)).symm (ext.map.app (op ⦋0⦌) vb) := by
      ext U x
      change ext.map.app U (J.map (SimplexCategory.const U.unop ⦋0⦌ 0).op vb) =
        ((ihom A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (ext.map.app (op ⦋0⦌) vb)
      exact NatTrans.naturality_apply ext.map (SimplexCategory.const U.unop ⦋0⦌ 0).op _
    rw [hconst]; rfl
  have h0 : j0 ≫ Φ = f₀.hom := by
    rw [huncurry_const equivalenceIntervalZero]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) =
        SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj L.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex0) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalZero := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 =
          SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex0.{u} = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom A.obj).obj L.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex0).op e.edge = _
        rw [hδ]; exact e.src_eq
      calc ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)
          = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex0 := by
            change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0)
            rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := hres
        _ = SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := hsrc
    rw [hv]; unfold internalHomVertexMap; rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₀.hom
  have h1 : j1 ≫ Φ = f₁.hom := by
    rw [huncurry_const equivalenceIntervalOne]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) =
        SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj L.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex1) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalOne := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 =
          SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom A.obj).obj L.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op e.edge = _
        rw [hδ]; exact e.tgt_eq
      calc ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)
          = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex1 := by
            change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1)
            rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 := hres
        _ = SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := htgt
    rw [hv]; unfold internalHomVertexMap; rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₁.hom
  let E₀ := pullback f₀.hom q
  let E₁ := pullback f₁.hom q
  let EΦ := pullback Φ q
  let p₀ : E₀ ⟶ A.obj := pullback.fst f₀.hom q
  let p₁ : E₁ ⟶ A.obj := pullback.fst f₁.hom q
  let s₁ : E₁ ⟶ F := pullback.snd f₁.hom q
  let pΦ : EΦ ⟶ A.obj ⊗ J := pullback.fst Φ q
  have : LeftFibration p₀ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration p₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration pΦ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory E₀ := quasicategory_of_leftFibration p₀
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory EΦ := quasicategory_of_leftFibration pΦ
  have : SSet.Quasicategory (E₁ ⊗ J) := quasicategory_tensor
  let zeroE₁ : E₁ ⟶ (Δ[1] : SSet.{u}) ⊗ E₁ :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁)
  let oneE₁ : E₁ ⟶ (Δ[1] : SSet.{u}) ⊗ E₁ :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁)
  let swExt : J ⊗ E₁ ⟶ A.obj ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ p₁)
      (CartesianMonoidalCategory.fst _ _ ≫ equivIntervalSwapIso_s44.{u}.hom)
  let sw : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ A.obj ⊗ J :=
    (equivalenceIntervalInclusion.{u} ▷ E₁) ≫ swExt
  have hzero_sw : zeroE₁ ≫ sw = p₁ ≫ j1 := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply Prod.ext
    · rfl
    · apply CategoryTheory.Functor.ext
      · intro i k _; exact PUnit.ext _ _
      · intro i; rfl
  have hone_sw : oneE₁ ≫ sw = p₁ ≫ j0 := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply Prod.ext
    · rfl
    · apply CategoryTheory.Functor.ext
      · intro i k _; exact PUnit.ext _ _
      · intro i; rfl
  have hsq_lift : CommSq s₁ zeroE₁ q (sw ≫ Φ) := by
    refine ⟨?_⟩
    rw [← Category.assoc, hzero_sw, Category.assoc, h1, pullback.condition]
  have : HasLiftingProperty zeroE₁ q :=
    leftAnodyneExtensions_hasLiftingProperty (leftAnodyneExtensions_zeroSection E₁)
  let H : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ F := hsq_lift.lift
  have hH_zero : zeroE₁ ≫ H = s₁ := hsq_lift.fac_left
  have hH_q : H ≫ q = sw ≫ Φ := hsq_lift.fac_right
  let t : E₁ ⟶ F := oneE₁ ≫ H
  have ht_q : t ≫ q = p₁ ≫ f₀.hom := by
    dsimp only [t]
    rw [Category.assoc, hH_q, ← Category.assoc, hone_sw, Category.assoc, h0]
  let u : E₁ ⟶ E₀ := pullback.lift p₁ t ht_q.symm
  have hu_fst : u ≫ p₀ = p₁ := pullback.lift_fst _ _ _
  -- Show `u` is a bicategorical equivalence via `EΦ := pullback Φ q` and right properness.
  let i0 : E₀ ⟶ EΦ := pullback.lift (p₀ ≫ j0) (pullback.snd f₀.hom q)
    (by rw [Category.assoc, h0, pullback.condition])
  let i1 : E₁ ⟶ EΦ := pullback.lift (p₁ ≫ j1) s₁
    (by rw [Category.assoc, h1, pullback.condition])
  have hpb0 : IsPullback p₀ i0 j0 pΦ := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk p₀ i0 (by simp [i0, pΦ])) ?_
    refine PullbackCone.isLimitAux' _ fun s ↦ ?_
    have hs_cond : s.fst ≫ f₀.hom = (s.snd ≫ pullback.snd Φ q) ≫ q := by
      have hsc : s.fst ≫ j0 = s.snd ≫ pullback.fst Φ q := s.condition
      rw [← h0, ← Category.assoc, hsc, Category.assoc, pullback.condition, ← Category.assoc]
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd Φ q) hs_cond, ?_, ?_, ?_⟩
    · simp [p₀]
    · apply pullback.hom_ext
      · simp [i0, p₀, pΦ, s.condition]
      · simp [i0]
    · intro m hm1 hm2
      apply pullback.hom_ext (f := f₀.hom) (g := q)
      · simpa [p₀] using hm1
      · have := congrArg (fun k ↦ k ≫ pullback.snd Φ q) hm2
        simpa [i0] using this
  have hpb1 : IsPullback p₁ i1 j1 pΦ := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk p₁ i1 (by simp [i1, pΦ])) ?_
    refine PullbackCone.isLimitAux' _ fun s ↦ ?_
    have hs_cond : s.fst ≫ f₁.hom = (s.snd ≫ pullback.snd Φ q) ≫ q := by
      have hsc : s.fst ≫ j1 = s.snd ≫ pullback.fst Φ q := s.condition
      rw [← h1, ← Category.assoc, hsc, Category.assoc, pullback.condition, ← Category.assoc]
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd Φ q) hs_cond, ?_, ?_, ?_⟩
    · simp [p₁]
    · apply pullback.hom_ext
      · simp [i1, p₁, pΦ, s.condition]
      · simp [i1, s₁]
    · intro m hm1 hm2
      apply pullback.hom_ext (f := f₁.hom) (g := q)
      · simpa [p₁] using hm1
      · have := congrArg (fun k ↦ k ≫ pullback.snd Φ q) hm2
        simpa [i1] using this
  have hi0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk i0 : (⟨E₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) := by
    have hraw := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb0 IsPullback.of_id_snd (qcatIsofibration_of_leftFibration pΦ) j0 (Category.comp_id j0)
      (section_isBicategoricalEquivalence A equivalenceIntervalZero)
    have heq : (ObjectProperty.homMk
        (IsPullback.of_id_snd.lift (p₀ ≫ j0) i0 (by rw [Category.assoc, Category.comp_id]; exact hpb0.w)) :
          (⟨E₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) =
        ObjectProperty.homMk i0 := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact IsPullback.of_id_snd.lift_snd (p₀ ≫ j0) i0
        (by rw [Category.assoc, Category.comp_id]; exact hpb0.w)
    exact heq ▸ hraw
  have hi1_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk i1 : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) := by
    have hraw := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb1 IsPullback.of_id_snd (qcatIsofibration_of_leftFibration pΦ) j1 (Category.comp_id j1)
      (section_isBicategoricalEquivalence A equivalenceIntervalOne)
    have heq : (ObjectProperty.homMk
        (IsPullback.of_id_snd.lift (p₁ ≫ j1) i1 (by rw [Category.assoc, Category.comp_id]; exact hpb1.w)) :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) =
        ObjectProperty.homMk i1 := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact IsPullback.of_id_snd.lift_snd (p₁ ≫ j1) i1
        (by rw [Category.assoc, Category.comp_id]; exact hpb1.w)
    exact heq ▸ hraw
  let H' : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ EΦ := pullback.lift sw H hH_q.symm
  have h0_H' : zeroE₁ ≫ H' = i1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hzero_sw]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hH_zero]
  have h1_H' : oneE₁ ≫ H' = u ≫ i0 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        hone_sw, ← Category.assoc, hu_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have : SSet.Quasicategory ((ihom E₁).obj EΦ) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₁).obj (A.obj ⊗ J)) := quasicategory_ihom
  have : LeftFibration ((ihom E₁).map pΦ) := DirectRoofFiberClosure.leftFibration_ihom_map E₁ pΦ
  let H'swap : E₁ ⊗ (Δ[1] : SSet.{u}) ⟶ EΦ := (β_ E₁ (Δ[1] : SSet.{u})).hom ≫ H'
  let H'cur : (Δ[1] : SSet.{u}) ⟶ (ihom E₁).obj EΦ := MonoidalClosed.curry H'swap
  let e0 := (SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map H'cur
  have hsrc : H'cur.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom E₁).obj EΦ) (MonoidalClosed.curry' i1) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective_s44
    have hL : SSet.yonedaEquiv.symm
        (H'cur.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ H'cur := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'cur.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0U := ConcreteCategory.congr_hom (NatTrans.congr_app h0_H' U) p.1
    have hp2 : (SSet.stdSimplex.δ (1 : Fin 2)).app U p.2 =
        (SSet.const stdSimplex1Vertex0).app U p.1 := by
      apply SSet.stdSimplex.ext; intro k
      change Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 k) = 0
      rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 k)]; rfl
    change H'.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2, p.1) = i1.app U p.1
    rw [hp2]; exact h0U
  have htgt : H'cur.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom E₁).obj EΦ) (MonoidalClosed.curry' (u ≫ i0)) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective_s44
    have hL : SSet.yonedaEquiv.symm
        (H'cur.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ H'cur := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'cur.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1U := ConcreteCategory.congr_hom (NatTrans.congr_app h1_H' U) p.1
    have hp2 : (SSet.stdSimplex.δ (0 : Fin 2)).app U p.2 =
        (SSet.const stdSimplex1Vertex1).app U p.1 := by
      apply SSet.stdSimplex.ext; intro k
      change Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom p.2 k) = 1
      rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom p.2 k)]; rfl
    change H'.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p.2, p.1) = (u ≫ i0).app U p.1
    rw [hp2]; exact h1U
  let eH' : SSet.Edge
      (SSet.unitHomEquiv ((ihom E₁).obj EΦ) (MonoidalClosed.curry' i1))
      (SSet.unitHomEquiv ((ihom E₁).obj EΦ) (MonoidalClosed.curry' (u ≫ i0))) :=
    { edge := e0.edge
      src_eq := e0.src_eq.trans hsrc
      tgt_eq := e0.tgt_eq.trans htgt }
  have heH'_map : EdgeIsEquivalence (eH'.map ((ihom E₁).map pΦ)) := by
    let swExtSwap : E₁ ⊗ J ⟶ A.obj ⊗ J := (β_ E₁ J).hom ≫ swExt
    refine edgeIsEquivalence_of_nerveEquivalenceIntervalExtension_s44
      (MonoidalClosed.curry swExtSwap) (eH'.map ((ihom E₁).map pΦ)) ?_
    change (H'cur ≫ (ihom E₁).map pΦ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    congr 1
    apply uncurry_injective_s44
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    dsimp only [H'swap, swExtSwap]
    rw [Category.assoc, pullback.lift_fst]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have heH' : EdgeIsEquivalence eH' :=
    LeftFibration.edgeIsEquivalence_of_map ((ihom E₁).map pΦ) eH' heH'_map
  have h2iso :
      (ObjectProperty.homMk i1 : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) ≅
      (ObjectProperty.homMk u : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₀, inferInstance⟩) ≫
      (ObjectProperty.homMk i0 : (⟨E₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩) :=
    twoIsoOfInternalHomEquivalenceEdge eH' heH'
  have hu_i0_eq : IsBicategoricalEquivalence
      ((ObjectProperty.homMk u :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₀, inferInstance⟩) ≫
      (ObjectProperty.homMk i0 :
        (⟨E₀, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨EΦ, inferInstance⟩)) :=
    isBicategoricalEquivalence_of_twoIso h2iso hi1_eq
  exact ⟨u, hu_fst, IsBicategoricalEquivalence.of_comp_right hi0_eq hu_i0_eq⟩

/-- **Over-`L` Model Existence for Any Mapping Localization**: given any mapping localization
`ell : A ⟶ L` at `W` and any `W`-locally constant `LeftFibration p : E ⟶ A.obj`, there exists a
`LeftFibration p' : E' ⟶ L.obj` and `j : E ⟶ E'` with `j ≫ p' = p ≫ ell.hom` such that the
canonical comparison `E ⟶ pullback ell.hom p'` is a bicategorical equivalence. -/
theorem locallyConstantLeftFibration_overL_model_of_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    {E : SSet.{u}} (p : E ⟶ A.obj) [LeftFibration p]
    (hp_lc : LocallyConstantLeftFibration W p) :
    ∃ (E' : SSet.{u}) (p' : E' ⟶ L.obj) (_ : LeftFibration p'),
      ∃ (j : E ⟶ E') (hjp : j ≫ p' = p ≫ ell.hom),
        have : SSet.Quasicategory A.obj := A.property
        have : SSet.Quasicategory E := quasicategory_of_leftFibration p
        have : LeftFibration (pullback.fst ell.hom p') :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        have : SSet.Quasicategory (pullback ell.hom p') :=
          quasicategory_of_leftFibration (pullback.fst _ _)
        IsBicategoricalEquivalence
          (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
            (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) := by
  let S : EquivalenceForcingSystem A W :=
    { Idx := { w : A.obj _⦋1⦌ // W.marked w }
      arrow a := SSet.yonedaEquiv.symm a.1
      arrow_marked a := by rw [Equiv.apply_symm_apply]; exact a.2
      marked_iff e he := Or.inr ⟨⟨e, he⟩, Equiv.apply_symm_apply _ _⟩ }
  obtain ⟨F, q, hq, eS, heS⟩ := locallyConstantLeftFibration_locMap_strict_extension S p hp_lc
  obtain ⟨h, _hh, ⟨α⟩⟩ := exists_bicategoricalEquivalence_of_mappingLocalization hloc S.mappingLocalization
  -- `h : L ⟶ S.locQCat` and `α : ell ≫ h ≅ S.locMap`.
  let E' := pullback h.hom q
  let p' : E' ⟶ L.obj := pullback.fst h.hom q
  have : LeftFibration p' := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  obtain ⟨u, hu_fst, hu_eq⟩ := leftFibration_pullback_twoIso_equiv α q
  -- Paste `pullback ell.hom p'` with `pullback h.hom q` to identify with `pullback (ell ≫ h).hom q`.
  have hpaste : IsPullback (pullback.fst ell.hom p')
      (pullback.snd ell.hom p' ≫ pullback.snd h.hom q) (ell ≫ h).hom q :=
    (IsPullback.of_hasPullback ell.hom p').paste_vert (IsPullback.of_hasPullback h.hom q)
  let isoP : pullback (ell ≫ h).hom q ≅ pullback ell.hom p' :=
    (IsPullback.of_hasPullback (ell ≫ h).hom q).isoIsPullback _ _ hpaste
  have hisoP_fst : isoP.hom ≫ pullback.fst ell.hom p' = pullback.fst (ell ≫ h).hom q :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  let compE : E ⟶ pullback ell.hom p' := eS.inv ≫ u ≫ isoP.hom
  have hcompE_fst : compE ≫ pullback.fst ell.hom p' = p := by
    dsimp only [compE]
    rw [Category.assoc, Category.assoc, hisoP_fst, hu_fst, ← heS,
      ← Category.assoc, eS.inv_hom_id, Category.id_comp]
  let j : E ⟶ E' := compE ≫ pullback.snd ell.hom p'
  have hjp : j ≫ p' = p ≫ ell.hom := by
    dsimp only [j]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hcompE_fst]
  have hlift_eq : pullback.lift p j hjp.symm = compE := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hcompE_fst]
    · rw [pullback.lift_snd]
  refine ⟨E', p', inferInstance, j, hjp, ?_⟩
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : LeftFibration (pullback.fst ell.hom p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ell.hom p') :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  have : LeftFibration (pullback.fst S.locMap.hom q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback S.locMap.hom q) :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  have : LeftFibration (pullback.fst (ell ≫ h).hom q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback (ell ≫ h).hom q) :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  let eSQ : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨pullback S.locMap.hom q, inferInstance⟩ :=
    { hom := ObjectProperty.homMk eS.inv
      inv := ObjectProperty.homMk eS.hom
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eS.inv_hom_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact eS.hom_inv_id }
  let isoPQ : (⟨pullback (ell ≫ h).hom q, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback ell.hom p', inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoP.hom
      inv := ObjectProperty.homMk isoP.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoP.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoP.inv_hom_id }
  have hmor : (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
      (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) =
      eSQ.hom ≫ (ObjectProperty.homMk u :
        (⟨pullback S.locMap.hom q, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (ell ≫ h).hom q, inferInstance⟩) ≫ isoPQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hlift_eq
  exact Eq.mp (congrArg IsBicategoricalEquivalence hmor.symm) ((isBicategoricalEquivalence_of_qcatIso eSQ).comp
    (hu_eq.comp (isBicategoricalEquivalence_of_qcatIso isoPQ)))

/-- **Main Left-Fibration Descent Theorem (Cisinski 7.1.11 / 7.2.8)**:
For any mapping localization `ell : A ⟶ L` at `W` and any `W`-locally constant `LeftFibration`
`p_A : E_A ⟶ A.obj`, the canonical descent unit
`E_A ⟶ pullback ell.hom (leftFibrantReplacementProj (p_A ≫ ell.hom))`
is a bicategorical equivalence in `SSet.QCat`. -/
theorem locallyConstantLeftFibration_descent_of_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    {E_A : SSet.{u}} (p_A : E_A ⟶ A.obj) [LeftFibration p_A]
    (hp_lc : LocallyConstantLeftFibration W p_A) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory E_A := quasicategory_of_leftFibration p_A
    have : LeftFibration
        (pullback.fst ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom))) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift p_A
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement (p_A ≫ ell.hom))
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p_A ≫ ell.hom)).symm) :
        (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom
            (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p_A ≫ ell.hom)),
            inferInstance⟩) := by
  let S : EquivalenceForcingSystem A W :=
    { Idx := { w : A.obj _⦋1⦌ // W.marked w }
      arrow a := SSet.yonedaEquiv.symm a.1
      arrow_marked a := by rw [Equiv.apply_symm_apply]; exact a.2
      marked_iff e he := Or.inr ⟨⟨e, he⟩, Equiv.apply_symm_apply _ _⟩ }
  obtain ⟨E', p', hp', j, hjp, hc'_eq⟩ :=
    locallyConstantLeftFibration_overL_model_of_mappingLocalization hloc p_A hp_lc
  have hPbLoc := S.hasLeftFibrationPullbackLocalization_of_mappingLocalization hloc p'
  exact leftFibration_descent_of_overL_model_and_pullback_localization ell W p_A p' j hjp hc'_eq hPbLoc


/-- Precomposition `internalHomPrecomp · Q` preserves 2-isomorphisms in `SSet.QCat`. -/
private def internalHomPrecomp_twoIso
    {X Y : SSet.QCat.{u}} {f₀ f₁ : X ⟶ Y} (α : f₀ ≅ f₁) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory ((ihom Y.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
    (ObjectProperty.homMk (internalHomPrecomp f₀.hom Q.obj) :
      (⟨(ihom Y.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom X.obj).obj Q.obj, inferInstance⟩) ≅
    (ObjectProperty.homMk (internalHomPrecomp f₁.hom Q.obj) :
      (⟨(ihom Y.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom X.obj).obj Q.obj, inferInstance⟩) := by
  have : SSet.Quasicategory ((ihom X.obj).obj Y.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Y.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let e := internalHomEdgeOfTwoIso α
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence α
  let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence e he
  let Φ : X.obj ⊗ J ⟶ Y.obj := MonoidalClosed.uncurry ext.map
  have h0 : CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) ≫ Φ = f₀.hom := by
    have h1 : CartesianMonoidalCategory.lift (𝟙 X.obj)
        (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) =
        (ρ_ X.obj).inv ≫ MonoidalCategory.whiskerLeft X.obj
          (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.assoc, ← MonoidalClosed.uncurry_natural_left]
    have hconst : SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) ≫ ext.map =
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)).symm
          (ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) := by
      ext U x
      exact NatTrans.naturality_apply ext.map (SimplexCategory.const U.unop ⦋0⦌ 0).op _
    rw [hconst]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) =
        SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex0) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalZero := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 =
          SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex0.{u} = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom X.obj).obj Y.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex0).op e.edge = _
        rw [hδ]; exact e.src_eq
      calc ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)
          = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex0 := by
            change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0)
            rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := hres
        _ = SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := hsrc
    rw [hv, Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₀.hom
  have h1 : CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) ≫ Φ = f₁.hom := by
    have h1' : CartesianMonoidalCategory.lift (𝟙 X.obj)
        (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) =
        (ρ_ X.obj).inv ≫ MonoidalCategory.whiskerLeft X.obj
          (SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1', Category.assoc, ← MonoidalClosed.uncurry_natural_left]
    have hconst : SSet.const (Y := J) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) ≫ ext.map =
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)).symm
          (ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) := by
      ext U x
      exact NatTrans.naturality_apply ext.map (SimplexCategory.const U.unop ⦋0⦌ 0).op _
    rw [hconst]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) =
        SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex1) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalOne := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 =
          SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom X.obj).obj Y.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op e.edge = _
        rw [hδ]; exact e.tgt_eq
      calc ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)
          = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex1 := by
            change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1)
            rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 := hres
        _ = SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := htgt
    rw [hv, Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₁.hom
  -- Build `H : ((ihom Y.obj).obj Q.obj) ⊗ J ⟶ (ihom X.obj).obj Q.obj` by currying evaluation.
  let evY : Y.obj ⊗ (ihom Y.obj).obj Q.obj ⟶ Q.obj := (ihom.ev Y.obj).app Q.obj
  let H_raw : X.obj ⊗ ((ihom Y.obj).obj Q.obj ⊗ J) ⟶ Q.obj :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ Φ)
      (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) ≫ evY
  let H : ((ihom Y.obj).obj Q.obj) ⊗ J ⟶ (ihom X.obj).obj Q.obj := MonoidalClosed.curry H_raw
  exact twoIsoOfJHomotopy_s44
    (X := ⟨(ihom Y.obj).obj Q.obj, inferInstance⟩)
    (Y := ⟨(ihom X.obj).obj Q.obj, inferInstance⟩)
    (a := ObjectProperty.homMk (internalHomPrecomp f₀.hom Q.obj))
    (b := ObjectProperty.homMk (internalHomPrecomp f₁.hom Q.obj))
    H
    (by
      apply uncurry_injective_s44
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      dsimp only [H_raw, internalHomPrecomp, evY, ObjectProperty.homMk]
      rw [MonoidalClosed.uncurry_pre, ← Category.assoc]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, g⟩
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) x
      · rfl)
    (by
      apply uncurry_injective_s44
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      dsimp only [H_raw, internalHomPrecomp, evY, ObjectProperty.homMk]
      rw [MonoidalClosed.uncurry_pre, ← Category.assoc]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, g⟩
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) x
      · rfl)

/-- Any bicategorical equivalence `u : E₁ ⟶ E₂` induces a bicategorical equivalence on
`internalHomPrecomp u.hom Q.obj : Fun(E₂, Q) ⟶ Fun(E₁, Q)`. -/
private theorem isBicategoricalEquivalence_internalHomPrecomp_of_isBicategoricalEquivalence
    {E₁ E₂ : SSet.QCat.{u}} {u : E₁ ⟶ E₂} (hu : IsBicategoricalEquivalence u)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory ((ihom E₂.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom E₁.obj).obj Q.obj) := quasicategory_ihom
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp u.hom Q.obj) :
        (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) := by
  have : SSet.Quasicategory ((ihom E₂.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₁.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨e, rfl⟩ := hu
  have hunit :
      (ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj) :
        (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) ≫
      (ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj) :
        (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩) =
      ObjectProperty.homMk (internalHomPrecomp (e.inv ≫ e.hom).hom Q.obj) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (internalHomPrecomp_comp e.inv.hom e.hom.hom Q.obj).symm
  have hcounit :
      (ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj) :
        (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩) ≫
      (ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj) :
        (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) =
      ObjectProperty.homMk (internalHomPrecomp (e.hom ≫ e.inv).hom Q.obj) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (internalHomPrecomp_comp e.hom.hom e.inv.hom Q.obj).symm
  have hid2 : (ObjectProperty.homMk (internalHomPrecomp (𝟙 E₂.obj) Q.obj) :
      (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩) = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact internalHomPrecomp_id_s44 E₂.obj Q.obj
  have hid1 : (ObjectProperty.homMk (internalHomPrecomp (𝟙 E₁.obj) Q.obj) :
      (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact internalHomPrecomp_id_s44 E₁.obj Q.obj
  let α : 𝟙 (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ≅
      (ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj) :
        (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) ≫
      (ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj) :
        (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩) :=
    (eqToIso hid2.symm).trans ((internalHomPrecomp_twoIso e.counit.symm Q).trans (eqToIso hunit.symm))
  let β :
      (ObjectProperty.homMk (internalHomPrecomp e.inv.hom Q.obj) :
        (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩) ≫
      (ObjectProperty.homMk (internalHomPrecomp e.hom.hom Q.obj) :
        (⟨(ihom E₂.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩) ≅
      𝟙 (⟨(ihom E₁.obj).obj Q.obj, inferInstance⟩ : SSet.QCat.{u}) :=
    (eqToIso hcounit).trans ((internalHomPrecomp_twoIso e.unit.symm Q).trans (eqToIso hid1))
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit α β, rfl⟩

/-- Any bicategorical equivalence `u : E₁ ⟶ E₂` between objects over `L` induces a bicategorical
equivalence on over-`L` mapping spaces `overLMappingSpacePrecomp u hu r` into any
`LeftFibration r : F ⟶ L.obj`. -/
theorem overLMappingSpacePrecomp_isBicategoricalEquivalence_of_isBicategoricalEquivalence
    {L E₁ E₂ F : SSet.QCat.{u}} {p₁ : E₁.obj ⟶ L.obj} {p₂ : E₂.obj ⟶ L.obj}
    (u : E₁ ⟶ E₂) (hu : u.hom ≫ p₂ = p₁)
    (hu_eq : IsBicategoricalEquivalence u)
    (r : F.obj ⟶ L.obj) [LeftFibration r] :
    have : LeftFibration ((ihom E₂.obj).map r) := DirectRoofFiberClosure.leftFibration_ihom_map E₂.obj r
    have : LeftFibration ((ihom E₁.obj).map r) := DirectRoofFiberClosure.leftFibration_ihom_map E₁.obj r
    have : LeftFibration
        (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂)) ((ihom E₂.obj).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration
        (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁)) ((ihom E₁.obj).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (overLMappingSpace p₂ r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace p₁ r) := quasicategory_overLMappingSpace_s44 _ _
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (overLMappingSpacePrecomp u.hom hu r) :
        (⟨overLMappingSpace p₂ r, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨overLMappingSpace p₁ r, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory F.obj := F.property
  have : SSet.Quasicategory ((ihom E₂.obj).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₁.obj).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₂.obj).obj F.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom E₁.obj).obj F.obj) := quasicategory_ihom
  have : LeftFibration ((ihom E₂.obj).map r) := DirectRoofFiberClosure.leftFibration_ihom_map E₂.obj r
  have : LeftFibration ((ihom E₁.obj).map r) := DirectRoofFiberClosure.leftFibration_ihom_map E₁.obj r
  let preL : (ihom E₂.obj).obj L.obj ⟶ (ihom E₁.obj).obj L.obj := internalHomPrecomp u.hom L.obj
  let preF : (ihom E₂.obj).obj F.obj ⟶ (ihom E₁.obj).obj F.obj := internalHomPrecomp u.hom F.obj
  have hpreL_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk preL :
        (⟨(ihom E₂.obj).obj L.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj L.obj, inferInstance⟩) :=
    isBicategoricalEquivalence_internalHomPrecomp_of_isBicategoricalEquivalence hu_eq L
  have hpreF_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk preF :
        (⟨(ihom E₂.obj).obj F.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom E₁.obj).obj F.obj, inferInstance⟩) :=
    isBicategoricalEquivalence_internalHomPrecomp_of_isBicategoricalEquivalence hu_eq F
  have hsq : ((ihom E₂.obj).map r) ≫ preL = preF ≫ ((ihom E₁.obj).map r) := by
    dsimp only [preL, preF, internalHomPrecomp]
    exact (MonoidalClosed.pre u.hom).naturality r
  let P := pullback preL ((ihom E₁.obj).map r)
  have : LeftFibration (pullback.fst preL ((ihom E₁.obj).map r)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory P := quasicategory_of_leftFibration (pullback.fst _ _)
  -- By right properness along isofibrations, `pullback.snd preL ((ihom E₁).map r)` is a bicat equiv.
  have hsnd_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (pullback.snd preL ((ihom E₁.obj).map r)) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom E₁.obj).obj F.obj, inferInstance⟩) := by
    have hraw := isBicategoricalEquivalence_pullback_left_of_isofibration
      (IsPullback.of_hasPullback preL ((ihom E₁.obj).map r))
      IsPullback.of_id_snd
      (qcatIsofibration_of_leftFibration ((ihom E₁.obj).map r))
      preL (Category.comp_id preL) hpreL_eq
    have heq : (ObjectProperty.homMk
        (IsPullback.of_id_snd.lift (pullback.fst preL ((ihom E₁.obj).map r) ≫ preL)
          (pullback.snd preL ((ihom E₁.obj).map r))
          (by rw [Category.assoc, Category.comp_id]; exact pullback.condition)) :
          (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom E₁.obj).obj F.obj, inferInstance⟩) =
        ObjectProperty.homMk (pullback.snd preL ((ihom E₁.obj).map r)) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact IsPullback.of_id_snd.lift_snd (pullback.fst preL ((ihom E₁.obj).map r) ≫ preL)
        (pullback.snd preL ((ihom E₁.obj).map r))
        (by rw [Category.assoc, Category.comp_id]; exact pullback.condition)
    exact heq ▸ hraw
  let comp : (ihom E₂.obj).obj F.obj ⟶ P := pullback.lift ((ihom E₂.obj).map r) preF hsq
  have hcomp_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk comp :
        (⟨(ihom E₂.obj).obj F.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P, inferInstance⟩) := by
    have hfac :
        (ObjectProperty.homMk comp :
          (⟨(ihom E₂.obj).obj F.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P, inferInstance⟩) ≫
        (ObjectProperty.homMk (pullback.snd preL ((ihom E₁.obj).map r)) :
          (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom E₁.obj).obj F.obj, inferInstance⟩) =
        ObjectProperty.homMk preF := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact pullback.lift_snd _ _ _
    exact IsBicategoricalEquivalence.of_comp_right hsnd_eq (by rw [hfac]; exact hpreF_eq)
  -- Take fibers over `ihomVertex_s44 p₂`!
  have hfib := isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration
    (B := ⟨(ihom E₂.obj).obj L.obj, inferInstance⟩)
    ((ihom E₂.obj).map r) (pullback.fst preL ((ihom E₁.obj).map r))
    comp (pullback.lift_fst _ _ _) hcomp_eq (ihomVertex_s44 p₂)
  -- Paste `pullback (endpointVertex _ (ihomVertex_s44 p₂)) (pullback.fst preL _)` with `pullback preL _`
  -- to identify it with `overLMappingSpace p₁ r`.
  have hv_eq : endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂) ≫ preL =
      endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change preL.app (op ⦋0⦌) (ihomVertex_s44 p₂) = ihomVertex_s44 p₁
    dsimp only [preL, ihomVertex_s44, internalHomPrecomp]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective_s44
    have hnat : SSet.yonedaEquiv.symm
        (((MonoidalClosed.pre u.hom).app L.obj).app (op ⦋0⦌)
          (SSet.unitHomEquiv ((ihom E₂.obj).obj L.obj) (MonoidalClosed.curry' p₂))) =
        SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom E₂.obj).obj L.obj) (MonoidalClosed.curry' p₂)) ≫
          (MonoidalClosed.pre u.hom).app L.obj := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hnat, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq]
    rw [uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44 p₂]
    rw [uncurry_yonedaEquiv_symm_unitHomEquiv_curry'_s44 p₁]
    rw [← hu]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  have hpaste : IsPullback
      (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
        (pullback.fst preL ((ihom E₁.obj).map r)))
      (pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
        (pullback.fst preL ((ihom E₁.obj).map r)) ≫ pullback.snd preL ((ihom E₁.obj).map r))
      (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁)) ((ihom E₁.obj).map r) := by
    have hp := (IsPullback.of_hasPullback (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
      (pullback.fst preL ((ihom E₁.obj).map r))).paste_vert
      (IsPullback.of_hasPullback preL ((ihom E₁.obj).map r))
    rwa [hv_eq] at hp
  have : LeftFibration (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
      (pullback.fst preL ((ihom E₁.obj).map r))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
      (pullback.fst preL ((ihom E₁.obj).map r))) :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  have : LeftFibration
      (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂)) ((ihom E₂.obj).map r)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration
      (pullback.fst (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁)) ((ihom E₁.obj).map r)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (overLMappingSpace p₂ r) := quasicategory_overLMappingSpace_s44 _ _
  have : SSet.Quasicategory (overLMappingSpace p₁ r) := quasicategory_overLMappingSpace_s44 _ _
  let isoPaste : pullback (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
      (pullback.fst preL ((ihom E₁.obj).map r)) ≅ overLMappingSpace p₁ r :=
    hpaste.isoIsPullback _ _
      (IsPullback.of_hasPullback (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁))
        ((ihom E₁.obj).map r))
  let isoPasteQ :
      (⟨pullback (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
          (pullback.fst preL ((ihom E₁.obj).map r)), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨overLMappingSpace p₁ r, inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoPaste.hom
      inv := ObjectProperty.homMk isoPaste.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPaste.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPaste.inv_hom_id }
  have hmor :
      (ObjectProperty.homMk (overLMappingSpacePrecomp u.hom hu r) :
        (⟨overLMappingSpace p₂ r, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨overLMappingSpace p₁ r, inferInstance⟩) =
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂)) ((ihom E₂.obj).map r))
          (pullback.snd (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂)) ((ihom E₂.obj).map r) ≫ comp)
          (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
        (⟨overLMappingSpace p₂ r, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex ((ihom E₂.obj).obj L.obj) (ihomVertex_s44 p₂))
            (pullback.fst preL ((ihom E₁.obj).map r)), inferInstance⟩) ≫ isoPasteQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change overLMappingSpacePrecomp u.hom hu r =
      pullback.lift _ _ _ ≫ isoPaste.hom
    apply pullback.hom_ext
    · rw [Category.assoc]
      have h1 := IsPullback.isoIsPullback_hom_fst _ _ hpaste
        (IsPullback.of_hasPullback (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁)) ((ihom E₁.obj).map r))
      erw [pullback.lift_fst, h1, pullback.lift_fst]; rfl
    · rw [Category.assoc]
      have h2 := IsPullback.isoIsPullback_hom_snd _ _ hpaste
        (IsPullback.of_hasPullback (endpointVertex ((ihom E₁.obj).obj L.obj) (ihomVertex_s44 p₁)) ((ihom E₁.obj).map r))
      dsimp only [overLMappingSpacePrecomp]
      rw [pullback.lift_snd]
      erw [h2]
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]; rfl
  exact Eq.mp (congrArg IsBicategoricalEquivalence hmor.symm)
    (hfib.comp (isBicategoricalEquivalence_of_qcatIso isoPasteQ))

/-- **Two-step over-`A` to over-`L` left-fibrant replacement descent**:
Given any map `f : X ⟶ A.obj` whose over-`A` left-fibrant replacement `leftFibrantReplacementProj f`
is `W`-locally constant, and any mapping localization `ell : A ⟶ L` at `W`, the canonical
comparison `leftFibrantReplacement f ⟶ pullback ell.hom (leftFibrantReplacementProj (f ≫ ell.hom))`
is a bicategorical equivalence in `SSet.QCat`. -/
theorem locallyConstantLeftFibration_overAToOverLPullback_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    {X : SSet.{u}} (f : X ⟶ A.obj)
    (hf_lc : LocallyConstantLeftFibration W (leftFibrantReplacementProj f)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory (leftFibrantReplacement f) :=
      quasicategory_of_leftFibration (leftFibrantReplacementProj f)
    have : LeftFibration (pullback.fst ell.hom (leftFibrantReplacementProj (f ≫ ell.hom))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (pullback ell.hom (leftFibrantReplacementProj (f ≫ ell.hom))) :=
      quasicategory_of_leftFibration (pullback.fst _ _)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (leftFibrantReplacementLift f
          (pullback.fst ell.hom (leftFibrantReplacementProj (f ≫ ell.hom)))
          (pullback.lift f (toLeftFibrantReplacement (f ≫ ell.hom))
            (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom)).symm)
          (pullback.lift_fst _ _ _)) :
        (⟨leftFibrantReplacement f, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (leftFibrantReplacementProj (f ≫ ell.hom)), inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let E_A := leftFibrantReplacement f
  let p_A : E_A ⟶ A.obj := leftFibrantReplacementProj f
  let F_L := leftFibrantReplacement (f ≫ ell.hom)
  let q_L : F_L ⟶ L.obj := leftFibrantReplacementProj (f ≫ ell.hom)
  let F_L' := leftFibrantReplacement (p_A ≫ ell.hom)
  let q_L' : F_L' ⟶ L.obj := leftFibrantReplacementProj (p_A ≫ ell.hom)
  have : SSet.Quasicategory E_A := quasicategory_of_leftFibration p_A
  have : SSet.Quasicategory F_L := quasicategory_of_leftFibration q_L
  have : SSet.Quasicategory F_L' := quasicategory_of_leftFibration q_L'
  have : LeftFibration (pullback.fst ell.hom q_L) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.fst ell.hom q_L') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ell.hom q_L) :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  have : SSet.Quasicategory (pullback ell.hom q_L') :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  -- Step 1: Canonical comparison `v : F_L ⟶ F_L'` over `L.obj` is a bicategorical equivalence.
  let iX_L' : X ⟶ F_L' := toLeftFibrantReplacement f ≫ toLeftFibrantReplacement (p_A ≫ ell.hom)
  have hiX_L'_la : leftAnodyneExtensions iX_L' :=
    leftAnodyneExtensions.comp_mem _ _
      (toLeftFibrantReplacement_leftAnodyne f)
      (toLeftFibrantReplacement_leftAnodyne (p_A ≫ ell.hom))
  have hiX_L'_q : iX_L' ≫ q_L' = f ≫ ell.hom := by
    dsimp only [iX_L', q_L', p_A]
    rw [Category.assoc, toLeftFibrantReplacement_comp_proj, ← Category.assoc,
      toLeftFibrantReplacement_comp_proj]
  let v : F_L ⟶ F_L' := leftFibrantReplacementLift (f ≫ ell.hom) q_L' iX_L' hiX_L'_q
  have hv_q : v ≫ q_L' = q_L := leftFibrantReplacementLift_comp_proj _ _ _ _
  have hv_pre : ∀ (F : SSet.QCat.{u}) (r : F.obj ⟶ L.obj) [LeftFibration r],
      have : LeftFibration ((ihom F_L').map r) := DirectRoofFiberClosure.leftFibration_ihom_map F_L' r
      have : LeftFibration ((ihom F_L).map r) := DirectRoofFiberClosure.leftFibration_ihom_map F_L r
      have : LeftFibration
          (pullback.fst (endpointVertex ((ihom F_L').obj L.obj) (ihomVertex_s44 q_L')) ((ihom F_L').map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration
          (pullback.fst (endpointVertex ((ihom F_L).obj L.obj) (ihomVertex_s44 q_L)) ((ihom F_L).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (overLMappingSpace q_L' r) := quasicategory_overLMappingSpace_s44 _ _
      have : SSet.Quasicategory (overLMappingSpace q_L r) := quasicategory_overLMappingSpace_s44 _ _
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp v hv_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace q_L r, inferInstance⟩) := by
    intro F r hr
    have : LeftFibration ((ihom X).map r) := DirectRoofFiberClosure.leftFibration_ihom_map X r
    have : LeftFibration ((ihom F_L).map r) := DirectRoofFiberClosure.leftFibration_ihom_map F_L r
    have : LeftFibration ((ihom F_L').map r) := DirectRoofFiberClosure.leftFibration_ihom_map F_L' r
    have : LeftFibration (pullback.fst (endpointVertex ((ihom X).obj L.obj) (ihomVertex_s44 (f ≫ ell.hom))) ((ihom X).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom F_L).obj L.obj) (ihomVertex_s44 q_L)) ((ihom F_L).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom F_L').obj L.obj) (ihomVertex_s44 q_L')) ((ihom F_L').map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (overLMappingSpace (f ≫ ell.hom) r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace q_L r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace q_L' r) := quasicategory_overLMappingSpace_s44 _ _
    have h1 := overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne
      (toLeftFibrantReplacement (f ≫ ell.hom)) (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom))
      (toLeftFibrantReplacement_leftAnodyne (f ≫ ell.hom)) r
    have h2 := overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne
      iX_L' hiX_L'_q hiX_L'_la r
    have heq1 : IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (overLMappingSpacePrecomp (toLeftFibrantReplacement (f ≫ ell.hom))
            (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom)) r) :
          (⟨overLMappingSpace q_L r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (f ≫ ell.hom) r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _ h1
    have heq2 : IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp iX_L' hiX_L'_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (f ≫ ell.hom) r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _ h2
    have hcomp :
        (ObjectProperty.homMk (overLMappingSpacePrecomp v hv_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace q_L r, inferInstance⟩) ≫
        (ObjectProperty.homMk
          (overLMappingSpacePrecomp (toLeftFibrantReplacement (f ≫ ell.hom))
            (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom)) r) :
          (⟨overLMappingSpace q_L r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (f ≫ ell.hom) r, inferInstance⟩) =
        ObjectProperty.homMk (overLMappingSpacePrecomp iX_L' hiX_L'_q r) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change overLMappingSpacePrecomp v hv_q r ≫
          overLMappingSpacePrecomp (toLeftFibrantReplacement (f ≫ ell.hom))
            (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom)) r =
        overLMappingSpacePrecomp iX_L' hiX_L'_q r
      apply pullback.hom_ext
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
          Category.assoc, internalHomPrecomp_comp, toLeftFibrantReplacement_comp_lift]
    exact IsBicategoricalEquivalence.of_comp_right heq1 (by rw [hcomp]; exact heq2)
  have : LeftFibration ((ihom F_L).map q_L) := DirectRoofFiberClosure.leftFibration_ihom_map F_L q_L
  have : LeftFibration ((ihom F_L').map q_L) := DirectRoofFiberClosure.leftFibration_ihom_map F_L' q_L
  have : LeftFibration ((ihom F_L).map q_L') := DirectRoofFiberClosure.leftFibration_ihom_map F_L q_L'
  have : LeftFibration ((ihom F_L').map q_L') := DirectRoofFiberClosure.leftFibration_ihom_map F_L' q_L'
  have hv_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk v : (⟨F_L, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F_L', inferInstance⟩) :=
    isBicategoricalEquivalence_of_overLMappingSpacePrecomp (L := L)
      (E₁ := ⟨F_L, inferInstance⟩) (E₂ := ⟨F_L', inferInstance⟩)
      q_L q_L' (ObjectProperty.homMk v) hv_q
      ⟨qcatIsofibration_of_leftFibration ((ihom F_L).map q_L),
        qcatIsofibration_of_leftFibration ((ihom F_L').map q_L)⟩
      ⟨qcatIsofibration_of_leftFibration ((ihom F_L).map q_L'),
        qcatIsofibration_of_leftFibration ((ihom F_L').map q_L')⟩
      (hv_pre ⟨F_L, inferInstance⟩ q_L)
      (hv_pre ⟨F_L', inferInstance⟩ q_L')
  -- Step 2: Pull back `v` along `ell.hom` to get a bicategorical equivalence `pbv`.
  let pbv : pullback ell.hom q_L ⟶ pullback ell.hom q_L' :=
    pullback.lift (pullback.fst ell.hom q_L) (pullback.snd ell.hom q_L ≫ v)
      (by rw [Category.assoc, hv_q, pullback.condition])
  have hpbv_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk pbv :
        (⟨pullback ell.hom q_L, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom q_L', inferInstance⟩) :=
    DirectRoofDescent.isBicategoricalEquivalence_pullback_of_leftFibrations_over_base ell.hom q_L q_L' v hv_q hv_eq
  -- Step 3: Compare `d ≫ pbv` with `d'` via `isBicategoricalEquivalence_of_overLMappingSpacePrecomp`.
  let d : E_A ⟶ pullback ell.hom q_L :=
    leftFibrantReplacementLift f (pullback.fst ell.hom q_L)
      (pullback.lift f (toLeftFibrantReplacement (f ≫ ell.hom))
        (toLeftFibrantReplacement_comp_proj (f ≫ ell.hom)).symm)
      (pullback.lift_fst _ _ _)
  let d' : E_A ⟶ pullback ell.hom q_L' :=
    pullback.lift p_A (toLeftFibrantReplacement (p_A ≫ ell.hom))
      (toLeftFibrantReplacement_comp_proj (p_A ≫ ell.hom)).symm
  have hd'_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk d' :
        (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom q_L', inferInstance⟩) :=
    locallyConstantLeftFibration_descent_of_mappingLocalization hloc p_A hf_lc
  have hd_fst : d ≫ pullback.fst ell.hom q_L = p_A :=
    leftFibrantReplacementLift_comp_proj _ _ _ _
  have hdpbv_fst : (d ≫ pbv) ≫ pullback.fst ell.hom q_L' = p_A := by
    rw [Category.assoc, pullback.lift_fst, hd_fst]
  have hd'_fst : d' ≫ pullback.fst ell.hom q_L' = p_A := pullback.lift_fst _ _ _
  have hagree : toLeftFibrantReplacement f ≫ (d ≫ pbv) = toLeftFibrantReplacement f ≫ d' := by
    apply pullback.hom_ext
    · rw [Category.assoc, hdpbv_fst, Category.assoc, hd'_fst]
    · dsimp only [d, pbv, d']
      rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc,
        toLeftFibrantReplacement_comp_lift, Category.assoc, pullback.lift_snd,
        ← Category.assoc, pullback.lift_snd, toLeftFibrantReplacement_comp_lift]
  have hdpbv_pre : ∀ (F : SSet.QCat.{u}) (r : F.obj ⟶ A.obj) [LeftFibration r],
      have : LeftFibration ((ihom (pullback ell.hom q_L')).map r) :=
        DirectRoofFiberClosure.leftFibration_ihom_map _ r
      have : LeftFibration ((ihom E_A).map r) :=
        DirectRoofFiberClosure.leftFibration_ihom_map _ r
      have : LeftFibration
          (pullback.fst (endpointVertex ((ihom (pullback ell.hom q_L')).obj A.obj)
            (ihomVertex_s44 (pullback.fst ell.hom q_L'))) ((ihom (pullback ell.hom q_L')).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration
          (pullback.fst (endpointVertex ((ihom E_A).obj A.obj) (ihomVertex_s44 p_A)) ((ihom E_A).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (overLMappingSpace (pullback.fst ell.hom q_L') r) := quasicategory_overLMappingSpace_s44 _ _
      have : SSet.Quasicategory (overLMappingSpace p_A r) := quasicategory_overLMappingSpace_s44 _ _
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp (d ≫ pbv) hdpbv_fst r) :
          (⟨overLMappingSpace (pullback.fst ell.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p_A r, inferInstance⟩) := by
    intro F r hr
    have : LeftFibration ((ihom X).map r) := DirectRoofFiberClosure.leftFibration_ihom_map X r
    have : LeftFibration ((ihom E_A).map r) := DirectRoofFiberClosure.leftFibration_ihom_map E_A r
    have : LeftFibration ((ihom (pullback ell.hom q_L')).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map (pullback ell.hom q_L') r
    have : LeftFibration (pullback.fst (endpointVertex ((ihom X).obj A.obj) (ihomVertex_s44 f)) ((ihom X).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom E_A).obj A.obj) (ihomVertex_s44 p_A)) ((ihom E_A).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (pullback ell.hom q_L')).obj A.obj)
        (ihomVertex_s44 (pullback.fst ell.hom q_L'))) ((ihom (pullback ell.hom q_L')).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (overLMappingSpace f r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace p_A r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace (pullback.fst ell.hom q_L') r) := quasicategory_overLMappingSpace_s44 _ _
    have htriv := overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne
      (toLeftFibrantReplacement f) (toLeftFibrantReplacement_comp_proj f)
      (toLeftFibrantReplacement_leftAnodyne f) r
    have htriv_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (overLMappingSpacePrecomp (toLeftFibrantReplacement f)
            (toLeftFibrantReplacement_comp_proj f) r) :
          (⟨overLMappingSpace p_A r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace f r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _ htriv
    have hd'_pre_eq := overLMappingSpacePrecomp_isBicategoricalEquivalence_of_isBicategoricalEquivalence
      (L := A) (E₁ := ⟨E_A, inferInstance⟩) (E₂ := ⟨pullback ell.hom q_L', inferInstance⟩)
      (F := F) (p₁ := p_A) (p₂ := pullback.fst ell.hom q_L')
      (ObjectProperty.homMk d') hd'_fst hd'_eq r
    have hcomp_eq :
        (ObjectProperty.homMk (overLMappingSpacePrecomp (d ≫ pbv) hdpbv_fst r) :
          (⟨overLMappingSpace (pullback.fst ell.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p_A r, inferInstance⟩) ≫
        (ObjectProperty.homMk
          (overLMappingSpacePrecomp (toLeftFibrantReplacement f)
            (toLeftFibrantReplacement_comp_proj f) r) :
          (⟨overLMappingSpace p_A r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace f r, inferInstance⟩) =
        (ObjectProperty.homMk (overLMappingSpacePrecomp d' hd'_fst r) :
          (⟨overLMappingSpace (pullback.fst ell.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace p_A r, inferInstance⟩) ≫
        (ObjectProperty.homMk
          (overLMappingSpacePrecomp (toLeftFibrantReplacement f)
            (toLeftFibrantReplacement_comp_proj f) r) :
          (⟨overLMappingSpace p_A r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace f r, inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change overLMappingSpacePrecomp (d ≫ pbv) hdpbv_fst r ≫
          overLMappingSpacePrecomp (toLeftFibrantReplacement f) (toLeftFibrantReplacement_comp_proj f) r =
        overLMappingSpacePrecomp d' hd'_fst r ≫
          overLMappingSpacePrecomp (toLeftFibrantReplacement f) (toLeftFibrantReplacement_comp_proj f) r
      apply pullback.hom_ext
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
          Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [overLMappingSpacePrecomp]
        conv_lhs =>
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, internalHomPrecomp_comp]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, internalHomPrecomp_comp]
        rw [hagree]
    exact IsBicategoricalEquivalence.of_comp_right htriv_eq
      (by rw [hcomp_eq]; exact hd'_pre_eq.comp htriv_eq)
  have : LeftFibration ((ihom E_A).map p_A) := DirectRoofFiberClosure.leftFibration_ihom_map E_A p_A
  have : LeftFibration ((ihom (pullback ell.hom q_L')).map p_A) :=
    DirectRoofFiberClosure.leftFibration_ihom_map (pullback ell.hom q_L') p_A
  have : LeftFibration ((ihom E_A).map (pullback.fst ell.hom q_L')) :=
    DirectRoofFiberClosure.leftFibration_ihom_map E_A (pullback.fst ell.hom q_L')
  have : LeftFibration ((ihom (pullback ell.hom q_L')).map (pullback.fst ell.hom q_L')) :=
    DirectRoofFiberClosure.leftFibration_ihom_map (pullback ell.hom q_L') (pullback.fst ell.hom q_L')
  have hdpbv_eq : IsBicategoricalEquivalence
      ((ObjectProperty.homMk d :
          (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom q_L, inferInstance⟩) ≫
        (ObjectProperty.homMk pbv :
          (⟨pullback ell.hom q_L, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ell.hom q_L', inferInstance⟩)) :=
    isBicategoricalEquivalence_of_overLMappingSpacePrecomp (L := A)
      (E₁ := ⟨E_A, inferInstance⟩) (E₂ := ⟨pullback ell.hom q_L', inferInstance⟩)
      p_A (pullback.fst ell.hom q_L') (ObjectProperty.homMk (d ≫ pbv)) hdpbv_fst
      ⟨qcatIsofibration_of_leftFibration ((ihom E_A).map p_A),
        qcatIsofibration_of_leftFibration ((ihom (pullback ell.hom q_L')).map p_A)⟩
      ⟨qcatIsofibration_of_leftFibration ((ihom E_A).map (pullback.fst ell.hom q_L')),
        qcatIsofibration_of_leftFibration ((ihom (pullback ell.hom q_L')).map (pullback.fst ell.hom q_L'))⟩
      (hdpbv_pre ⟨E_A, inferInstance⟩ p_A)
      (hdpbv_pre ⟨pullback ell.hom q_L', inferInstance⟩ (pullback.fst ell.hom q_L'))
  exact IsBicategoricalEquivalence.of_comp_right hpbv_eq hdpbv_eq

/-! ### 5. Dualization to Right Fibrations via `SSet.opFunctor` -/

/-- The opposite of a `W`-locally constant `RightFibration` is an `opEdgeMarking W`-locally
constant `LeftFibration`. -/
theorem locallyConstantLeftFibration_op_of_locallyConstantRightFibration
    {E B : SSet.{u}} {W : EdgeMarking B} (p : E ⟶ B) [RightFibration p]
    (hp : LocallyConstantRightFibration W p) :
    LocallyConstantLeftFibration (opEdgeMarking W) (SSet.opFunctor.map p) := by
  intro w hw
  have hlw : LeftFibration (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p) :=
    hp (SSet.opObjEquiv w) hw
  have hrop : RightFibration (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p)) :=
    inferInstance
  -- Identify `SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv w))` with
  -- `stdSimplex1OpIso.inv ≫ SSet.yonedaEquiv.symm w`.
  have hmap : stdSimplex1OpIso.{u}.hom ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) =
      SSet.yonedaEquiv.symm w := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SSet.opObjEquiv.injective
    have hid : SimplexCategory.rev.map (𝟙 ⦋1⦌) = 𝟙 ⦋1⦌ := SimplexCategory.rev.map_id ⦋1⦌
    change (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (𝟙 ⦋1⦌))) =
      SSet.opObjEquiv w
    rw [hid]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.opObjEquiv w)
  have hpb_op : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p))
      (SSet.opFunctor.map (pullback.snd (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p))
      (SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)))
      (SSet.opFunctor.map p) :=
    (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p).map SSet.opFunctor
  have hpb_iso : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p) ≫
        stdSimplex1OpIso.{u}.inv)
      (SSet.opFunctor.map (pullback.snd (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p))
      (SSet.yonedaEquiv.symm w)
      (SSet.opFunctor.map p) := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk
      (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p) ≫
        stdSimplex1OpIso.{u}.inv)
      (SSet.opFunctor.map (pullback.snd (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p))
      (by rw [Category.assoc, ← hmap, ← Category.assoc stdSimplex1OpIso.inv,
        stdSimplex1OpIso.inv_hom_id, Category.id_comp, hpb_op.w])) ?_
    refine PullbackCone.isLimitAux' _ fun s ↦ ?_
    have hs : (s.fst ≫ stdSimplex1OpIso.{u}.hom) ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) =
        s.snd ≫ SSet.opFunctor.map p := by
      rw [Category.assoc, hmap, s.condition]
    refine ⟨hpb_op.lift (s.fst ≫ stdSimplex1OpIso.{u}.hom) s.snd hs, ?_, ?_, ?_⟩
    · simp only [PullbackCone.mk_fst]
      rw [← Category.assoc, hpb_op.lift_fst, Category.assoc, stdSimplex1OpIso.hom_inv_id, Category.comp_id]
    · simp only [PullbackCone.mk_snd]
      exact hpb_op.lift_snd _ _ _
    · intro m hm1 hm2
      simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
      apply hpb_op.hom_ext
      · rw [hpb_op.lift_fst]
        have := congrArg (· ≫ stdSimplex1OpIso.{u}.hom) hm1
        simpa only [Category.assoc, stdSimplex1OpIso.inv_hom_id, Category.comp_id] using this
      · rw [hpb_op.lift_snd]; exact hm2
  let e := (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm w) (SSet.opFunctor.map p)).isoIsPullback
    _ _ hpb_iso
  have hfst : e.hom ≫ (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p) ≫
      stdSimplex1OpIso.{u}.inv) = pullback.fst (SSet.yonedaEquiv.symm w) (SSet.opFunctor.map p) :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  rw [← hfst]
  have : RightFibration (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (SSet.opObjEquiv w)) p) ≫
      stdSimplex1OpIso.{u}.inv) :=
    rightFibration_comp_iso _ stdSimplex1OpIso.{u}.symm
  have : RightFibration e.hom := ⟨fun _ _ _ _ ↦ ⟨fun {f g} sq ↦ ⟨⟨⟨g ≫ e.inv, by rw [← Category.assoc, ← sq.w, Category.assoc, e.hom_inv_id, Category.comp_id], by rw [Category.assoc, e.inv_hom_id, Category.comp_id]⟩⟩⟩⟩⟩
  exact rightFibration_comp e.hom _

/-- **Two-step over-`A` to over-`L` right-fibrant replacement descent**:
Exact dual of `locallyConstantLeftFibration_overAToOverLPullback_isBicategoricalEquivalence`
via `SSet.opFunctor`. -/
theorem locallyConstantRightFibration_overAToOverLPullback_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    {X : SSet.{u}} (f : X ⟶ A.obj)
    (hf_lc : LocallyConstantRightFibration W (rightFibrantReplacementProj f)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory (rightFibrantReplacement f) :=
      quasicategory_of_rightFibration (rightFibrantReplacementProj f)
    have : RightFibration (pullback.fst ell.hom (rightFibrantReplacementProj (f ≫ ell.hom))) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (pullback ell.hom (rightFibrantReplacementProj (f ≫ ell.hom))) :=
      quasicategory_of_rightFibration (pullback.fst _ _)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (rightFibrantReplacementLift f
          (pullback.fst ell.hom (rightFibrantReplacementProj (f ≫ ell.hom)))
          (pullback.lift f (toRightFibrantReplacement (f ≫ ell.hom))
            (toRightFibrantReplacement_comp_proj (f ≫ ell.hom)).symm)
          (pullback.lift_fst _ _ _)) :
        (⟨rightFibrantReplacement f, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (rightFibrantReplacementProj (f ≫ ell.hom)), inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let E_A := rightFibrantReplacement f
  let p_A : E_A ⟶ A.obj := rightFibrantReplacementProj f
  let F_L := rightFibrantReplacement (f ≫ ell.hom)
  let q_L : F_L ⟶ L.obj := rightFibrantReplacementProj (f ≫ ell.hom)
  have : SSet.Quasicategory E_A := quasicategory_of_rightFibration p_A
  have : SSet.Quasicategory F_L := quasicategory_of_rightFibration q_L
  have : RightFibration (pullback.fst ell.hom q_L) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ell.hom q_L) :=
    quasicategory_of_rightFibration (pullback.fst _ _)
  let d : E_A ⟶ pullback ell.hom q_L :=
    rightFibrantReplacementLift f (pullback.fst ell.hom q_L)
      (pullback.lift f (toRightFibrantReplacement (f ≫ ell.hom))
        (toRightFibrantReplacement_comp_proj (f ≫ ell.hom)).symm)
      (pullback.lift_fst _ _ _)
  -- Pass to opposite quasicategories: it suffices to show `opQCatMap d` is a bicat equiv!
  suffices hOp : IsBicategoricalEquivalence
      (opQCatMap (ObjectProperty.homMk d :
        (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom q_L, inferInstance⟩)) by
    exact isBicategoricalEquivalence_of_op_s44 hOp
  -- Identify `SSet.opFunctor.obj (pullback ell.hom q_L)` with
  -- `pullback (opQCatMap ell).hom (SSet.opFunctor.map q_L)`.
  let ellOp := opQCatMap ell
  have hlocOp : MappingQuasicategoryLocalizationProperty (opEdgeMarking W) ellOp :=
    mappingLocalization_op hloc
  let pA_op : SSet.opFunctor.obj E_A ⟶ (opQCat A).obj := SSet.opFunctor.map p_A
  let qL_op : SSet.opFunctor.obj F_L ⟶ (opQCat L).obj := SSet.opFunctor.map q_L
  have : LeftFibration pA_op := inferInstance
  have : LeftFibration qL_op := inferInstance
  have hpA_op_lc : LocallyConstantLeftFibration (opEdgeMarking W) pA_op :=
    locallyConstantLeftFibration_op_of_locallyConstantRightFibration p_A hf_lc
  have : LeftFibration (pullback.fst ellOp.hom qL_op) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ellOp.hom qL_op) :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  have hpb_op : IsPullback
      (SSet.opFunctor.map (pullback.fst ell.hom q_L))
      (SSet.opFunctor.map (pullback.snd ell.hom q_L))
      ellOp.hom qL_op :=
    (IsPullback.of_hasPullback ell.hom q_L).map SSet.opFunctor
  let isoOp : SSet.opFunctor.obj (pullback ell.hom q_L) ≅ pullback ellOp.hom qL_op :=
    hpb_op.isoIsPullback _ _ (IsPullback.of_hasPullback ellOp.hom qL_op)
  let isoOpQ :
      (opQCat ⟨pullback ell.hom q_L, inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨pullback ellOp.hom qL_op, inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoOp.hom
      inv := ObjectProperty.homMk isoOp.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoOp.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoOp.inv_hom_id }
  -- Compare `SSet.opFunctor.obj F_L` with `leftFibrantReplacement (pA_op ≫ ellOp.hom)` via
  -- `locallyConstantLeftFibration_descent_of_mappingLocalization`!
  let F_L' := leftFibrantReplacement (pA_op ≫ ellOp.hom)
  let q_L' : F_L' ⟶ (opQCat L).obj := leftFibrantReplacementProj (pA_op ≫ ellOp.hom)
  have : SSet.Quasicategory F_L' := quasicategory_of_leftFibration q_L'
  have : LeftFibration (pullback.fst ellOp.hom q_L') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ellOp.hom q_L') :=
    quasicategory_of_leftFibration (pullback.fst _ _)
  let fOp : SSet.opFunctor.obj X ⟶ (opQCat A).obj := SSet.opFunctor.map f
  let iA_op : SSet.opFunctor.obj X ⟶ SSet.opFunctor.obj E_A :=
    SSet.opFunctor.map (toRightFibrantReplacement f)
  let iL_op : SSet.opFunctor.obj X ⟶ SSet.opFunctor.obj F_L :=
    SSet.opFunctor.map (toRightFibrantReplacement (f ≫ ell.hom))
  have hiA_la : leftAnodyneExtensions iA_op :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).1 (toRightFibrantReplacement_rightAnodyne f)
  have hiL_la : leftAnodyneExtensions iL_op :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).1 (toRightFibrantReplacement_rightAnodyne (f ≫ ell.hom))
  have hiA_p : iA_op ≫ pA_op = fOp := by
    rw [← SSet.opFunctor.map_comp, toRightFibrantReplacement_comp_proj]
  have hiL_q : iL_op ≫ qL_op = fOp ≫ ellOp.hom := by
    change SSet.opFunctor.map (toRightFibrantReplacement (f ≫ ell.hom)) ≫
        SSet.opFunctor.map (rightFibrantReplacementProj (f ≫ ell.hom)) =
      SSet.opFunctor.map f ≫ SSet.opFunctor.map ell.hom
    rw [← SSet.opFunctor.map_comp, toRightFibrantReplacement_comp_proj, SSet.opFunctor.map_comp]
  let iX_L' : SSet.opFunctor.obj X ⟶ F_L' := iA_op ≫ toLeftFibrantReplacement (pA_op ≫ ellOp.hom)
  have hiX_L'_la : leftAnodyneExtensions iX_L' :=
    leftAnodyneExtensions.comp_mem _ _ hiA_la
      (toLeftFibrantReplacement_leftAnodyne (pA_op ≫ ellOp.hom))
  have hiX_L'_q : iX_L' ≫ q_L' = fOp ≫ ellOp.hom := by
    dsimp only [iX_L', q_L']
    rw [Category.assoc, toLeftFibrantReplacement_comp_proj, ← Category.assoc, hiA_p]
  -- Lift `iX_L'` along the left-anodyne `iL_op` against the `LeftFibration q_L'` to get `v : op F_L ⟶ F_L'`.
  have : HasLiftingProperty iL_op q_L' := leftAnodyneExtensions_hasLiftingProperty hiL_la
  have hsq_v : CommSq iX_L' iL_op q_L' qL_op := ⟨by rw [hiX_L'_q, hiL_q]⟩
  let v : SSet.opFunctor.obj F_L ⟶ F_L' := hsq_v.lift
  have hv_comp : iL_op ≫ v = iX_L' := hsq_v.fac_left
  have hv_q : v ≫ q_L' = qL_op := hsq_v.fac_right
  -- Show `v` is a bicategorical equivalence by over-`op L` Yoneda.
  have hv_pre : ∀ (F : SSet.QCat.{u}) (r : F.obj ⟶ (opQCat L).obj) [LeftFibration r],
      have : LeftFibration ((ihom F_L').map r) := DirectRoofFiberClosure.leftFibration_ihom_map F_L' r
      have : LeftFibration ((ihom (SSet.opFunctor.obj F_L)).map r) :=
        DirectRoofFiberClosure.leftFibration_ihom_map _ r
      have : LeftFibration (pullback.fst (endpointVertex ((ihom F_L').obj (opQCat L).obj) (ihomVertex_s44 q_L')) ((ihom F_L').map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj F_L)).obj (opQCat L).obj) (ihomVertex_s44 qL_op)) ((ihom (SSet.opFunctor.obj F_L)).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (overLMappingSpace q_L' r) := quasicategory_overLMappingSpace_s44 _ _
      have : SSet.Quasicategory (overLMappingSpace qL_op r) := quasicategory_overLMappingSpace_s44 _ _
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp v hv_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace qL_op r, inferInstance⟩) := by
    intro F r hr
    have : LeftFibration ((ihom (SSet.opFunctor.obj X)).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration ((ihom (SSet.opFunctor.obj F_L)).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration ((ihom F_L').map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj X)).obj (opQCat L).obj) (ihomVertex_s44 (fOp ≫ ellOp.hom))) ((ihom (SSet.opFunctor.obj X)).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj F_L)).obj (opQCat L).obj) (ihomVertex_s44 qL_op)) ((ihom (SSet.opFunctor.obj F_L)).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom F_L').obj (opQCat L).obj) (ihomVertex_s44 q_L')) ((ihom F_L').map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (overLMappingSpace (fOp ≫ ellOp.hom) r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace qL_op r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace q_L' r) := quasicategory_overLMappingSpace_s44 _ _
    have heq1 : IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp iL_op hiL_q r) :
          (⟨overLMappingSpace qL_op r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (fOp ≫ ellOp.hom) r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _
        (overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne iL_op hiL_q hiL_la r)
    have heq2 : IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp iX_L' hiX_L'_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (fOp ≫ ellOp.hom) r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _
        (overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne iX_L' hiX_L'_q hiX_L'_la r)
    have hcomp :
        (ObjectProperty.homMk (overLMappingSpacePrecomp v hv_q r) :
          (⟨overLMappingSpace q_L' r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace qL_op r, inferInstance⟩) ≫
        (ObjectProperty.homMk (overLMappingSpacePrecomp iL_op hiL_q r) :
          (⟨overLMappingSpace qL_op r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace (fOp ≫ ellOp.hom) r, inferInstance⟩) =
        ObjectProperty.homMk (overLMappingSpacePrecomp iX_L' hiX_L'_q r) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change overLMappingSpacePrecomp v hv_q r ≫ overLMappingSpacePrecomp iL_op hiL_q r =
        overLMappingSpacePrecomp iX_L' hiX_L'_q r
      apply pullback.hom_ext
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
          Category.assoc, internalHomPrecomp_comp, hv_comp]
    exact IsBicategoricalEquivalence.of_comp_right heq1 (by rw [hcomp]; exact heq2)
  have : LeftFibration ((ihom (SSet.opFunctor.obj F_L)).map qL_op) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ qL_op
  have : LeftFibration ((ihom F_L').map qL_op) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ qL_op
  have : LeftFibration ((ihom (SSet.opFunctor.obj F_L)).map q_L') :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ q_L'
  have : LeftFibration ((ihom F_L').map q_L') :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ q_L'
  have hv_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk v :
        (opQCat ⟨F_L, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F_L', inferInstance⟩) :=
    isBicategoricalEquivalence_of_overLMappingSpacePrecomp (L := opQCat L)
      (E₁ := opQCat ⟨F_L, inferInstance⟩) (E₂ := ⟨F_L', inferInstance⟩)
      qL_op q_L' (ObjectProperty.homMk v) hv_q
      ⟨qcatIsofibration_of_leftFibration ((ihom (SSet.opFunctor.obj F_L)).map qL_op),
        qcatIsofibration_of_leftFibration ((ihom F_L').map qL_op)⟩
      ⟨qcatIsofibration_of_leftFibration ((ihom (SSet.opFunctor.obj F_L)).map q_L'),
        qcatIsofibration_of_leftFibration ((ihom F_L').map q_L')⟩
      (hv_pre (opQCat ⟨F_L, inferInstance⟩) qL_op)
      (hv_pre ⟨F_L', inferInstance⟩ q_L')
  -- Pull back `v` along `ellOp.hom`.
  let pbv : pullback ellOp.hom qL_op ⟶ pullback ellOp.hom q_L' :=
    pullback.lift (pullback.fst ellOp.hom qL_op) (pullback.snd ellOp.hom qL_op ≫ v)
      (by rw [Category.assoc, hv_q, pullback.condition])
  have hpbv_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk pbv :
        (⟨pullback ellOp.hom qL_op, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ellOp.hom q_L', inferInstance⟩) :=
    DirectRoofDescent.isBicategoricalEquivalence_pullback_of_leftFibrations_over_base ellOp.hom qL_op q_L' v hv_q hv_eq
  -- Compare `dOp ≫ pbv` with `d'` (from `locallyConstantLeftFibration_descent_of_mappingLocalization`).
  let dOp : SSet.opFunctor.obj E_A ⟶ pullback ellOp.hom qL_op :=
    SSet.opFunctor.map d ≫ isoOp.hom
  let d' : SSet.opFunctor.obj E_A ⟶ pullback ellOp.hom q_L' :=
    pullback.lift pA_op (toLeftFibrantReplacement (pA_op ≫ ellOp.hom))
      (toLeftFibrantReplacement_comp_proj (pA_op ≫ ellOp.hom)).symm
  have hd'_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk d' :
        (opQCat ⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ellOp.hom q_L', inferInstance⟩) :=
    locallyConstantLeftFibration_descent_of_mappingLocalization hlocOp pA_op hpA_op_lc
  have hdOp_fst : dOp ≫ pullback.fst ellOp.hom qL_op = pA_op := by
    dsimp only [dOp, pA_op]
    have h1 := IsPullback.isoIsPullback_hom_fst _ _ hpb_op (IsPullback.of_hasPullback ellOp.hom qL_op)
    rw [Category.assoc, h1, ← SSet.opFunctor.map_comp, rightFibrantReplacementLift_comp_proj]
  have hdpbv_fst : (dOp ≫ pbv) ≫ pullback.fst ellOp.hom q_L' = pA_op := by
    rw [Category.assoc, pullback.lift_fst, hdOp_fst]
  have hd'_fst : d' ≫ pullback.fst ellOp.hom q_L' = pA_op := pullback.lift_fst _ _ _
  have hagree : iA_op ≫ (dOp ≫ pbv) = iA_op ≫ d' := by
    apply pullback.hom_ext
    · rw [Category.assoc, hdpbv_fst, Category.assoc, hd'_fst]
    · dsimp only [dOp, pbv, d']
      have h2 := IsPullback.isoIsPullback_hom_snd _ _ hpb_op (IsPullback.of_hasPullback ellOp.hom qL_op)
      calc iA_op ≫ ((SSet.opFunctor.map d ≫ isoOp.hom) ≫
            pullback.lift (pullback.fst ellOp.hom qL_op) (pullback.snd ellOp.hom qL_op ≫ v) _) ≫
            pullback.snd ellOp.hom q_L'
          = iA_op ≫ SSet.opFunctor.map d ≫ (isoOp.hom ≫ pullback.snd ellOp.hom qL_op) ≫ v := by
            simp only [Category.assoc, pullback.lift_snd]
        _ = (iA_op ≫ SSet.opFunctor.map d ≫ SSet.opFunctor.map (pullback.snd ell.hom q_L)) ≫ v := by
            rw [h2]; simp only [Category.assoc]
        _ = SSet.opFunctor.map ((toRightFibrantReplacement f ≫ d) ≫ pullback.snd ell.hom q_L) ≫ v := by
            simp only [iA_op, SSet.opFunctor.map_comp, Category.assoc]
        _ = iL_op ≫ v := by
            dsimp only [d, iL_op]
            rw [toRightFibrantReplacement_comp_lift, pullback.lift_snd]
        _ = iX_L' := hv_comp
        _ = (iA_op ≫ pullback.lift pA_op (toLeftFibrantReplacement (pA_op ≫ ellOp.hom)) _) ≫
            pullback.snd ellOp.hom q_L' := by
            rw [Category.assoc, pullback.lift_snd]
  have hdpbv_pre : ∀ (F : SSet.QCat.{u}) (r : F.obj ⟶ (opQCat A).obj) [LeftFibration r],
      have : LeftFibration ((ihom (pullback ellOp.hom q_L')).map r) :=
        DirectRoofFiberClosure.leftFibration_ihom_map _ r
      have : LeftFibration ((ihom (SSet.opFunctor.obj E_A)).map r) :=
        DirectRoofFiberClosure.leftFibration_ihom_map _ r
      have : LeftFibration (pullback.fst (endpointVertex ((ihom (pullback ellOp.hom q_L')).obj (opQCat A).obj)
          (ihomVertex_s44 (pullback.fst ellOp.hom q_L'))) ((ihom (pullback ellOp.hom q_L')).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj E_A)).obj (opQCat A).obj)
          (ihomVertex_s44 pA_op)) ((ihom (SSet.opFunctor.obj E_A)).map r)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (overLMappingSpace (pullback.fst ellOp.hom q_L') r) := quasicategory_overLMappingSpace_s44 _ _
      have : SSet.Quasicategory (overLMappingSpace pA_op r) := quasicategory_overLMappingSpace_s44 _ _
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp (dOp ≫ pbv) hdpbv_fst r) :
          (⟨overLMappingSpace (pullback.fst ellOp.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace pA_op r, inferInstance⟩) := by
    intro F r hr
    have : LeftFibration ((ihom (SSet.opFunctor.obj X)).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration ((ihom (SSet.opFunctor.obj E_A)).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration ((ihom (pullback ellOp.hom q_L')).map r) :=
      DirectRoofFiberClosure.leftFibration_ihom_map _ r
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj X)).obj (opQCat A).obj)
        (ihomVertex_s44 fOp)) ((ihom (SSet.opFunctor.obj X)).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (SSet.opFunctor.obj E_A)).obj (opQCat A).obj)
        (ihomVertex_s44 pA_op)) ((ihom (SSet.opFunctor.obj E_A)).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.fst (endpointVertex ((ihom (pullback ellOp.hom q_L')).obj (opQCat A).obj)
        (ihomVertex_s44 (pullback.fst ellOp.hom q_L'))) ((ihom (pullback ellOp.hom q_L')).map r)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (overLMappingSpace fOp r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace pA_op r) := quasicategory_overLMappingSpace_s44 _ _
    have : SSet.Quasicategory (overLMappingSpace (pullback.fst ellOp.hom q_L') r) := quasicategory_overLMappingSpace_s44 _ _
    have htriv_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk (overLMappingSpacePrecomp iA_op hiA_p r) :
          (⟨overLMappingSpace pA_op r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace fOp r, inferInstance⟩) :=
      isBicategoricalEquivalence_of_monomorphisms_rlp _
        (overLMappingSpacePrecomp_mem_monomorphisms_rlp_of_leftAnodyne iA_op hiA_p hiA_la r)
    have hd'_pre_eq := overLMappingSpacePrecomp_isBicategoricalEquivalence_of_isBicategoricalEquivalence
      (L := opQCat A) (E₁ := opQCat ⟨E_A, inferInstance⟩) (E₂ := ⟨pullback ellOp.hom q_L', inferInstance⟩)
      (F := F) (p₁ := pA_op) (p₂ := pullback.fst ellOp.hom q_L')
      (ObjectProperty.homMk d') hd'_fst hd'_eq r
    have hcomp_eq :
        (ObjectProperty.homMk (overLMappingSpacePrecomp (dOp ≫ pbv) hdpbv_fst r) :
          (⟨overLMappingSpace (pullback.fst ellOp.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace pA_op r, inferInstance⟩) ≫
        (ObjectProperty.homMk (overLMappingSpacePrecomp iA_op hiA_p r) :
          (⟨overLMappingSpace pA_op r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace fOp r, inferInstance⟩) =
        (ObjectProperty.homMk (overLMappingSpacePrecomp d' hd'_fst r) :
          (⟨overLMappingSpace (pullback.fst ellOp.hom q_L') r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace pA_op r, inferInstance⟩) ≫
        (ObjectProperty.homMk (overLMappingSpacePrecomp iA_op hiA_p r) :
          (⟨overLMappingSpace pA_op r, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overLMappingSpace fOp r, inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change overLMappingSpacePrecomp (dOp ≫ pbv) hdpbv_fst r ≫
          overLMappingSpacePrecomp iA_op hiA_p r =
        overLMappingSpacePrecomp d' hd'_fst r ≫
          overLMappingSpacePrecomp iA_op hiA_p r
      apply pullback.hom_ext
      · dsimp only [overLMappingSpacePrecomp]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
          Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [overLMappingSpacePrecomp]
        conv_lhs =>
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, internalHomPrecomp_comp]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, internalHomPrecomp_comp]
        rw [hagree]
    exact IsBicategoricalEquivalence.of_comp_right htriv_eq
      (by rw [hcomp_eq]; exact hd'_pre_eq.comp htriv_eq)
  have : LeftFibration ((ihom (SSet.opFunctor.obj E_A)).map pA_op) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ pA_op
  have : LeftFibration ((ihom (pullback ellOp.hom q_L')).map pA_op) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ pA_op
  have : LeftFibration ((ihom (SSet.opFunctor.obj E_A)).map (pullback.fst ellOp.hom q_L')) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ (pullback.fst ellOp.hom q_L')
  have : LeftFibration ((ihom (pullback ellOp.hom q_L')).map (pullback.fst ellOp.hom q_L')) :=
    DirectRoofFiberClosure.leftFibration_ihom_map _ (pullback.fst ellOp.hom q_L')
  have hdpbv_eq : IsBicategoricalEquivalence
      ((ObjectProperty.homMk dOp :
          (opQCat ⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ellOp.hom qL_op, inferInstance⟩) ≫
        (ObjectProperty.homMk pbv :
          (⟨pullback ellOp.hom qL_op, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ellOp.hom q_L', inferInstance⟩)) :=
    isBicategoricalEquivalence_of_overLMappingSpacePrecomp (L := opQCat A)
      (E₁ := opQCat ⟨E_A, inferInstance⟩) (E₂ := ⟨pullback ellOp.hom q_L', inferInstance⟩)
      pA_op (pullback.fst ellOp.hom q_L') (ObjectProperty.homMk (dOp ≫ pbv)) hdpbv_fst
      ⟨qcatIsofibration_of_leftFibration ((ihom (SSet.opFunctor.obj E_A)).map pA_op),
        qcatIsofibration_of_leftFibration ((ihom (pullback ellOp.hom q_L')).map pA_op)⟩
      ⟨qcatIsofibration_of_leftFibration ((ihom (SSet.opFunctor.obj E_A)).map (pullback.fst ellOp.hom q_L')),
        qcatIsofibration_of_leftFibration ((ihom (pullback ellOp.hom q_L')).map (pullback.fst ellOp.hom q_L'))⟩
      (hdpbv_pre (opQCat ⟨E_A, inferInstance⟩) pA_op)
      (hdpbv_pre ⟨pullback ellOp.hom q_L', inferInstance⟩ (pullback.fst ellOp.hom q_L'))
  have hdOp_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk dOp :
        (opQCat ⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ellOp.hom qL_op, inferInstance⟩) :=
    IsBicategoricalEquivalence.of_comp_right hpbv_eq hdpbv_eq
  have hmor : (opQCatMap (ObjectProperty.homMk d :
        (⟨E_A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom q_L, inferInstance⟩)) ≫
      isoOpQ.hom = ObjectProperty.homMk dOp := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; rfl
  exact IsBicategoricalEquivalence.of_comp_right
    (isBicategoricalEquivalence_of_qcatIso isoOpQ)
    (by rw [hmor]; exact hdOp_eq)

end MergedSec44

section MergedSec45a

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty Opposite Simplicial
open scoped SSet.modelCategoryQuillen MonoidalClosed
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts


/-! ## Section 5.1: General `RightFibration` Criterion for a `LeftFibration` over `Δ[1]` -/

section RightFibrationOverDeltaOne

private lemma kanComplex_stdSimplex0_s45 : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma quasicategory_stdSimplex1_s45 : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma leftFibration_comp_iso_s45 {E B B' : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    (e : B ≅ B') : LeftFibration (p ≫ e.hom) := by
  have : LeftFibration e.hom := ⟨fun _ _ _ _ ↦ ⟨fun {f g} sq ↦ ⟨⟨⟨g ≫ e.inv,
    by rw [← Category.assoc, ← sq.w, Category.assoc, e.hom_inv_id, Category.comp_id],
    by rw [Category.assoc, e.inv_hom_id, Category.comp_id]⟩⟩⟩⟩⟩
  exact leftFibration_comp p e.hom

private lemma leftFibration_of_rightFibration_op_s45 {E B : SSet.{u}} (p : E ⟶ B)
    [RightFibration (SSet.opFunctor.map p)] : LeftFibration p := by
  refine ⟨fun A C j hj ↦ ?_⟩
  have hmem : UnderSliceBasepointAnodyne.rightAnodyneExtensions (SSet.opFunctor.map j) :=
    (rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).2
      (by
        have h1 : leftAnodyneExtensions j := leftHornInclusions_le_leftAnodyneExtensions _ hj
        have hiso : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map j)) ≅ Arrow.mk j :=
          Arrow.isoMk (SSet.opEquivalence.{u}.unitIso.app A).symm
            (SSet.opEquivalence.{u}.unitIso.app C).symm
            (SSet.opEquivalence.{u}.unitIso.inv.naturality j).symm
        exact (leftAnodyneExtensions.arrow_mk_iso_iff hiso).2 h1)
  have hlift : HasLiftingProperty (SSet.opFunctor.map j) (SSet.opFunctor.map p) :=
    rightAnodyneExtensions_hasLiftingProperty hmem
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sqOp : CommSq (SSet.opFunctor.map f) (SSet.opFunctor.map j)
      (SSet.opFunctor.map p) (SSet.opFunctor.map g) :=
    ⟨by rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, sq.w]⟩
  let l : C ⟶ E := SSet.opFunctor.preimage sqOp.lift
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply SSet.opFunctor.map_injective
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_preimage]; exact sqOp.fac_left
  · apply SSet.opFunctor.map_injective
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_preimage]; exact sqOp.fac_right

/-- The projection `fst : X ⊗ K ⟶ X` onto the first factor is a `LeftFibration` whenever `K` is
a Kan complex. -/
private lemma leftFibration_fst_of_kanComplex (X K : SSet.{u}) [SSet.KanComplex K] :
    LeftFibration (CartesianMonoidalCategory.fst X K) := by
  have hLFK : LeftFibration (toDeltaZero K) := by
    refine ⟨fun A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩⟩
    cases hi with
    | @intro n k hk =>
      obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (S := K) f
      refine ⟨⟨⟨l, hl.symm, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  have hpb : IsPullback (CartesianMonoidalCategory.fst X K) (CartesianMonoidalCategory.snd X K)
      (toDeltaZero X) (toDeltaZero K) :=
    { w := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ CartesianMonoidalCategory.lift s.fst s.snd)
        (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s m h1 h2 ↦ CartesianMonoidalCategory.hom_ext _ _ h1 h2)⟩ }
  exact leftFibration_of_isPullback hpb

/-- When the codomain `K` is a `KanComplex`, every functor `X ⟶ K` inverts every edge of `X`,
so `(relativeInternalHom (allEdges X) K).ι` is an isomorphism in `SSet`. -/
private lemma relativeInternalHom_allEdges_isIso_of_kanComplex_codomain
    (X K : SSet.{u}) [K.KanComplex] :
    IsIso (relativeInternalHom (allEdges X) K).ι := by
  have : SSet.Quasicategory K := inferInstance
  have hmem : ∀ (U : SimplexCategoryᵒᵖ) (x : ((ihom X).obj K).obj U),
      x ∈ (relativeInternalHom (allEdges X) K).obj U := by
    intro U x i e _
    exact edgeIsEquivalence_of_kan K _
  refine ⟨⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x, hmem U x⟩, naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩⟩
  · ext U ⟨x, hx⟩; rfl
  · ext U x; rfl

/-- Composition compatibility of `relativeInternalHomPrecompQCatOfMarking` at `allEdges`. -/
private lemma relativeInternalHomPrecompQCatOfMarking_allEdges_comp {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (Q : SSet.QCat.{u}) :
    relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Z) (f ≫ g)
        (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges Y) (WY := allEdges Z) g
        (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Y) f
        (fun _ _ ↦ trivial) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
  change relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Z) (f ≫ g)
      (fun _ _ ↦ trivial) Q ≫ _ =
    (relativeInternalHomPrecompOfMarking (WX := allEdges Y) (WY := allEdges Z) g
      (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Y) f
      (fun _ _ ↦ trivial) Q) ≫ _
  rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc,
    relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
    relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp]

/-- Two-of-three composition for `IsWLocalizationEquivalence` at `allEdges`. -/
private lemma isWLocalizationEquivalence_allEdges_comp_s45a {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial))
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial) := by
  intro Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp f g Q]
  exact (hg Q).comp (hf Q)

/-- Two-of-three right cancellation for `IsWLocalizationEquivalence` at `allEdges`. -/
private lemma isWLocalizationEquivalence_allEdges_of_comp_left {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial))
    (hfg : IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial) := by
  intro Q
  have hcomp := hfg Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp f g Q] at hcomp
  exact IsBicategoricalEquivalence.of_comp_right (hf Q) hcomp

/-- Two-of-three left cancellation for `IsWLocalizationEquivalence` at `allEdges`. -/
private lemma isWLocalizationEquivalence_allEdges_of_comp_right_s45a {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial))
    (hfg : IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial) := by
  intro Q
  have hcomp := hfg Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp f g Q] at hcomp
  exact IsBicategoricalEquivalence.of_comp_left (hg Q) hcomp

/-- Precomposition with a bicategorical equivalence `f : X ⟶ Y` induces a bicategorical
equivalence `internalHomQCat Y Q ⟶ internalHomQCat X Q`. -/
private lemma internalHomPrecomp_isBicategoricalEquivalence_s45
    {X Y : SSet.QCat.{u}} (f : X ⟶ Y) (hf : IsBicategoricalEquivalence f) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f.hom Q.obj) :
        internalHomQCat Y.obj Q.obj (@quasicategory_ihom Y.obj Q.obj Q.property) ⟶
          internalHomQCat X.obj Q.obj (@quasicategory_ihom X.obj Q.obj Q.property)) := by
  exact internalHomPrecomp_isBicategoricalEquivalence hf Q

/-- Every bicategorical equivalence between Kan complexes is an `allEdges`-localization
equivalence. -/
private lemma isWLocalizationEquivalence_allEdges_of_isBicategoricalEquivalence_kanComplex
    {X Y : SSet.QCat.{u}} [SSet.KanComplex X.obj] [SSet.KanComplex Y.obj]
    (f : X ⟶ Y) (hf : IsBicategoricalEquivalence f) :
    IsWLocalizationEquivalence (allEdges X.obj) (allEdges Y.obj) f.hom (fun _ _ ↦ trivial) := by
  intro Q
  have hIsoX : IsIso (relativeInternalHom (allEdges X.obj) Q.obj).ι :=
    relativeInternalHom_allEdges_isIso_of_kanComplex X.obj Q
  have hIsoY : IsIso (relativeInternalHom (allEdges Y.obj) Q.obj).ι :=
    relativeInternalHom_allEdges_isIso_of_kanComplex Y.obj Q
  let ιXQ : relativeInternalHomQCat (allEdges X.obj) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ≅
      internalHomQCat X.obj Q.obj (@quasicategory_ihom X.obj Q.obj Q.property) :=
    ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges X.obj) Q.obj).ι)
  let ιYQ : relativeInternalHomQCat (allEdges Y.obj) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ≅
      internalHomQCat Y.obj Q.obj (@quasicategory_ihom Y.obj Q.obj Q.property) :=
    ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges Y.obj) Q.obj).ι)
  have hsq :
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X.obj) (WY := allEdges Y.obj) f.hom
          (fun _ _ ↦ trivial) Q ≫ ιXQ.hom =
      ιYQ.hom ≫ (ObjectProperty.homMk (internalHomPrecomp f.hom Q.obj) :
        internalHomQCat Y.obj Q.obj (@quasicategory_ihom Y.obj Q.obj Q.property) ⟶
          internalHomQCat X.obj Q.obj (@quasicategory_ihom X.obj Q.obj Q.property)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact relativeInternalHomPrecompOfMarking_comp_ι
      (WX := allEdges X.obj) (WY := allEdges Y.obj) f.hom (fun _ _ ↦ trivial) Q
  exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_strictIso ιXQ) (by
    rw [hsq]
    exact (isBicategoricalEquivalence_of_strictIso ιYQ).comp
      (internalHomPrecomp_isBicategoricalEquivalence_s45 f hf Q))

/-- **General `RightFibration` Criterion over `Δ[1]`**:
if `q : F ⟶ Δ[1]` is a `LeftFibration` whose fiber inclusion `F₀ ↪ F` over `0 ∈ Δ[1]` is an
`allEdges`-localization equivalence, then `q` is also a `RightFibration` (hence a Kan fibration). -/
theorem rightFibration_of_leftFibration_over_deltaOne_of_fiberZero_allEdges_equiv
    {F : SSet.{u}} (q : F ⟶ (Δ[1] : SSet.{u})) [LeftFibration q]
    (hi₀ : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) q))
      (allEdges F)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q)
      (fun _ _ ↦ trivial)) :
    RightFibration q := by
  have hQ1 : SSet.Quasicategory (Δ[1] : SSet.{u}) := quasicategory_stdSimplex1_s45
  have hKan0 : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_s45
  let F₀ : SSet.{u} := pullback (SSet.stdSimplex.δ (1 : Fin 2)) q
  let F₁ : SSet.{u} := pullback (SSet.stdSimplex.δ (0 : Fin 2)) q
  let i₀ : F₀ ⟶ F := pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q
  let i₁ : F₁ ⟶ F := pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q
  have : LeftFibration (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have hKanF₀ : SSet.KanComplex F₀ := kanComplex_of_leftFibration (pullback.fst _ q)
  have hKanF₁ : SSet.KanComplex F₁ := kanComplex_of_leftFibration (pullback.fst _ q)
  have : SSet.Quasicategory F := quasicategory_of_leftFibration q
  have : SSet.Quasicategory F₀ := inferInstance
  have : SSet.Quasicategory F₁ := inferInstance
  let Q₀ : SSet.QCat.{u} := ⟨F₀, inferInstance⟩
  let Q₁ : SSet.QCat.{u} := ⟨F₁, inferInstance⟩
  let QF : SSet.QCat.{u} := ⟨F, inferInstance⟩
  let Δ1Q : SSet.QCat.{u} := ⟨(Δ[1] : SSet.{u}), hQ1⟩
  -- Step 1: `internalHomPrecomp i₀ F₀ : (F ⟹ F₀) ⟶ (F₀ ⟹ F₀)` is a bicategorical equivalence,
  -- so there exists `g : F ⟶ F₀` with `i₀ ≫ g ≅ 𝟙 F₀`.
  have hpre_i₀ : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp i₀ F₀) :
        internalHomQCat F F₀ (@quasicategory_ihom F F₀ inferInstance) ⟶
          internalHomQCat F₀ F₀ (@quasicategory_ihom F₀ F₀ inferInstance)) := by
    have hIsoF : IsIso (relativeInternalHom (allEdges F) F₀).ι :=
      relativeInternalHom_allEdges_isIso_of_kanComplex_codomain F F₀
    have hIsoF₀ : IsIso (relativeInternalHom (allEdges F₀) F₀).ι :=
      relativeInternalHom_allEdges_isIso_of_kanComplex_codomain F₀ F₀
    let eF : relativeInternalHomQCat (allEdges F) F₀
          (relativeInternalHom_quasicategory_of_quasicategory _) ≅
        internalHomQCat F F₀ (@quasicategory_ihom F F₀ inferInstance) :=
      ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges F) F₀).ι)
    let eF₀ : relativeInternalHomQCat (allEdges F₀) F₀
          (relativeInternalHom_quasicategory_of_quasicategory _) ≅
        internalHomQCat F₀ F₀ (@quasicategory_ihom F₀ F₀ inferInstance) :=
      ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges F₀) F₀).ι)
    have hcomm : eF.hom ≫ (ObjectProperty.homMk (internalHomPrecomp i₀ F₀) :
        internalHomQCat F F₀ (@quasicategory_ihom F F₀ inferInstance) ⟶
          internalHomQCat F₀ F₀ (@quasicategory_ihom F₀ F₀ inferInstance)) =
        relativeInternalHomPrecompQCatOfMarking (WX := allEdges F₀) (WY := allEdges F) i₀
          (fun _ _ ↦ trivial) Q₀ ≫ eF₀.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact (relativeInternalHomPrecompOfMarking_comp_ι
        (WX := allEdges F₀) (WY := allEdges F) i₀ (fun _ _ ↦ trivial) Q₀).symm
    exact IsBicategoricalEquivalence.of_comp_left (isBicategoricalEquivalence_of_strictIso eF)
      (by rw [hcomm]; exact (hi₀ Q₀).comp (isBicategoricalEquivalence_of_strictIso eF₀))
  have : (SSet.hoFunctor.map (internalHomPrecomp i₀ F₀)).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hpre_i₀
  let idV : ((ihom F₀).obj F₀) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (𝟙 F₀))
  let gV : ((ihom F).obj F₀) _⦋0⦌ :=
    SSet.HomotopyCategory.objEquiv
      ((SSet.hoFunctor.map (internalHomPrecomp i₀ F₀)).toFunctor.objPreimage
        (SSet.HomotopyCategory.objEquiv.symm idV))
  let g : F ⟶ F₀ := MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV)
  have hi₀g_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (i₀ ≫ g) : Q₀ ⟶ Q₀) := by
    let gIso :=
      (SSet.hoFunctor.map (internalHomPrecomp i₀ F₀)).toFunctor.objObjPreimageIso
        (SSet.HomotopyCategory.objEquiv.symm idV)
    have hEqVert :
        (SSet.hoFunctor.map (internalHomPrecomp i₀ F₀)).toFunctor.obj
          (SSet.HomotopyCategory.objEquiv.symm gV) =
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (i₀ ≫ g))) := by
      change SSet.HomotopyCategory.objEquiv.symm ((internalHomPrecomp i₀ F₀).app (op ⦋0⦌) gV) = _
      congr 1
      apply (SSet.unitHomEquiv ((ihom F₀).obj F₀)).symm.injective
      rw [Equiv.symm_apply_apply]
      have h1 : (SSet.unitHomEquiv ((ihom F₀).obj F₀)).symm
          ((internalHomPrecomp i₀ F₀).app (op ⦋0⦌) gV) =
          (SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV ≫ internalHomPrecomp i₀ F₀ := by
        apply (SSet.unitHomEquiv ((ihom F₀).obj F₀)).injective
        rw [Equiv.apply_symm_apply]
        change (internalHomPrecomp i₀ F₀).app (op ⦋0⦌) gV =
          (internalHomPrecomp i₀ F₀).app (op ⦋0⦌)
            (SSet.unitHomEquiv ((ihom F).obj F₀) ((SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV))
        rw [Equiv.apply_symm_apply]
      rw [h1]
      apply MonoidalClosed.uncurry_injective
      change MonoidalClosed.uncurry
          ((SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV ≫ internalHomPrecomp i₀ F₀) =
        MonoidalClosed.uncurry (MonoidalClosed.curry' (i₀ ≫ g))
      have hpre_u : MonoidalClosed.uncurry
          ((SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV ≫ internalHomPrecomp i₀ F₀) =
          (i₀ ▷ (𝟙_ SSet.{u})) ≫
            MonoidalClosed.uncurry ((SSet.unitHomEquiv ((ihom F).obj F₀)).symm gV) := by
        dsimp only [internalHomPrecomp]
        rw [MonoidalClosed.uncurry_natural_left]
        have hpre_ev : MonoidalClosed.uncurry ((MonoidalClosed.pre i₀).app F₀) =
            (i₀ ▷ ((ihom F).obj F₀)) ≫ (ihom.ev F).app F₀ := by
          simp [MonoidalClosed.pre, MonoidalClosed.uncurry_eq]
        rw [hpre_ev, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
        rfl
      rw [hpre_u]
      dsimp only [g, MonoidalClosed.curry', MonoidalClosed.uncurry']
      rw [MonoidalClosed.uncurry_curry]
      rw [← Category.assoc ((ρ_ F₀).hom), ← MonoidalCategory.rightUnitor_naturality,
        Category.assoc, ← Category.assoc ((ρ_ F).hom), Iso.hom_inv_id, Category.id_comp]
    have hIso' :
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (i₀ ≫ g))) ≅
        SSet.HomotopyCategory.objEquiv.symm
          (SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (𝟙 F₀))) :=
      (eqToIso (by
        have hgV : SSet.HomotopyCategory.objEquiv.symm gV =
            (SSet.hoFunctor.map (internalHomPrecomp i₀ F₀)).toFunctor.objPreimage
              (SSet.HomotopyCategory.objEquiv.symm idV) := Equiv.symm_apply_apply _ _
        rw [← hEqVert, hgV])).trans gIso
    obtain ⟨eEdge, heEdge⟩ :=
      homotopyCategory_homMk_surjective_of_quasicategory hIso'.hom
    let eFull : SSet.Edge
        (SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (i₀ ≫ g)))
        (SSet.unitHomEquiv ((ihom F₀).obj F₀) (MonoidalClosed.curry' (𝟙 F₀))) :=
      { edge := eEdge.edge
        src_eq := by simp [eEdge.src_eq]
        tgt_eq := by simp [eEdge.tgt_eq] }
    have heEq : EdgeIsEquivalence eFull := by
      change IsIso (SSet.Truncated.HomotopyCategory.homMk eFull.toTruncated)
      have htr : eFull.toTruncated = eEdge := by
        apply SSet.Truncated.Edge.ext; rfl
      rw [htr, heEdge]; infer_instance
    let α := twoIsoOfInternalHomEquivalenceEdge (X := Q₀) (Y := Q₀) eFull heEq
    exact isBicategoricalEquivalence_of_twoIso α.symm (isBicategoricalEquivalence_id Q₀)
  -- Step 2: `G := lift q g : F ⟶ Δ[1] ⊗ F₀` is a morphism of `LeftFibration`s over `Δ[1]`
  -- that is a bicategorical equivalence on both fibers (`0` and `1`), hence a bicategorical equivalence.
  have : LeftFibration (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀) :=
    leftFibration_fst_of_kanComplex (Δ[1] : SSet.{u}) F₀
  have : SSet.Quasicategory ((Δ[1] : SSet.{u}) ⊗ F₀) :=
    quasicategory_of_leftFibration (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
  let G : F ⟶ (Δ[1] : SSet.{u}) ⊗ F₀ := CartesianMonoidalCategory.lift q g
  have hG_fst : G ≫ CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀ = q :=
    CartesianMonoidalCategory.lift_fst q g
  have hg_loc : IsWLocalizationEquivalence (allEdges F) (allEdges F₀) g (fun _ _ ↦ trivial) :=
    isWLocalizationEquivalence_allEdges_of_comp_left i₀ g hi₀
      (isWLocalizationEquivalence_allEdges_of_isBicategoricalEquivalence_kanComplex
        (ObjectProperty.homMk (i₀ ≫ g) : Q₀ ⟶ Q₀) hi₀g_eq)
  have hi₁_loc : IsWLocalizationEquivalence (allEdges F₁) (allEdges F) i₁ (fun _ _ ↦ trivial) := by
    have hprop := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
      q DirectRoofDescent.deltaZero_mem_rightAnodyneExtensions (𝟙 (Δ[1] : SSet.{u}))
    let eSrc : F₁ ≅ pullback (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) q :=
      { hom := pullback.lift (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q) i₁
          (by rw [Category.comp_id]; exact pullback.condition)
        inv := pullback.lift (pullback.fst _ q) (pullback.snd _ q)
          (by have h := pullback.condition (f := SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) (g := q); rw [← Category.assoc] at h; exact (Category.comp_id _).symm.trans h)
        hom_inv_id := by apply pullback.hom_ext <;> simp [i₁]
        inv_hom_id := by apply pullback.hom_ext <;> simp [i₁] }
    let eTgt : pullback (𝟙 (Δ[1] : SSet.{u})) q ≅ F :=
      { hom := pullback.snd (𝟙 (Δ[1] : SSet.{u})) q
        inv := pullback.lift q (𝟙 F) (by rw [Category.comp_id, Category.id_comp])
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            have h := pullback.condition (f := 𝟙 (Δ[1] : SSet.{u})) (g := q)
            rw [Category.comp_id] at h; exact h.symm
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := by rw [pullback.lift_snd] }
    have hcomp : i₁ = eSrc.hom ≫
        pullback.lift (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) q ≫
            SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) q)
          (by rw [Category.assoc]; exact pullback.condition) ≫ eTgt.hom := by
      dsimp only [eSrc, eTgt]
      simp only [pullback.lift_snd]
    rw [hcomp]
    exact isWLocalizationEquivalence_allEdges_comp_s45a _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eSrc)
      (isWLocalizationEquivalence_allEdges_comp_s45a _ _ hprop
        (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eTgt))
  have hi₁g_eq : IsBicategoricalEquivalence (ObjectProperty.homMk (i₁ ≫ g) : Q₁ ⟶ Q₀) :=
    isBicategoricalEquivalence_of_allEdges_isWLocalizationEquivalence_kanComplex
      (i₁ ≫ g)
      (isWLocalizationEquivalence_allEdges_comp_s45a i₁ g hi₁_loc hg_loc)
  have hG_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk G : QF ⟶ ⟨(Δ[1] : SSet.{u}) ⊗ F₀, inferInstance⟩) := by
    apply isBicategoricalEquivalence_of_leftFibration_fiberwise_sset (B := Δ1Q)
      q (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀) G hG_fst
    intro b
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := hKan0
    have : LeftFibration (pullback.snd q (endpointVertex (Δ[1] : SSet.{u}) b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q _).flip
    have : LeftFibration (pullback.snd (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
        (endpointVertex (Δ[1] : SSet.{u}) b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex (pullback q (endpointVertex (Δ[1] : SSet.{u}) b)) :=
      kanComplex_of_leftFibration (pullback.snd q _)
    have : SSet.KanComplex (pullback (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
        (endpointVertex (Δ[1] : SSet.{u}) b)) :=
      kanComplex_of_leftFibration (pullback.snd _ _)
    let eR : (⟨pullback (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
          (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩ : SSet.QCat.{u}) ≅ Q₀ :=
      { hom := ObjectProperty.homMk
          (pullback.fst (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀) _ ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₀)
        inv := ObjectProperty.homMk
          (pullback.lift
            (CartesianMonoidalCategory.lift (toDeltaZero F₀ ≫ endpointVertex (Δ[1] : SSet.{u}) b)
              (𝟙 F₀))
            (toDeltaZero F₀)
            (by rw [CartesianMonoidalCategory.lift_fst]))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change (pullback.fst (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀) _ ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₀) ≫
            pullback.lift _ _ _ = 𝟙 _
          apply pullback.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, pullback.lift_fst_assoc,
                CartesianMonoidalCategory.lift_fst, Category.id_comp]
              rw [pullback.condition, ← Category.assoc, ← Category.assoc]
              congr 1; exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp only [Category.assoc, pullback.lift_fst_assoc,
                CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.id_comp]
            exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₀ = 𝟙 F₀
          rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd] }
    by_cases hb0 : SSet.stdSimplex.asOrderHom b 0 = 0
    · have hb_eq : b = stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; exact hb0
      have hev : endpointVertex (Δ[1] : SSet.{u}) b = SSet.stdSimplex.δ (1 : Fin 2) := by
        subst hb_eq
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      let eL : Q₀ ≅ ⟨pullback q (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩ :=
        { hom := ObjectProperty.homMk
            (pullback.lift i₀ (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) q)
              (by rw [hev]; exact pullback.condition.symm))
          inv := ObjectProperty.homMk
            (pullback.lift (pullback.snd q (endpointVertex (Δ[1] : SSet.{u}) b))
              (pullback.fst q (endpointVertex (Δ[1] : SSet.{u}) b))
              (by rw [← hev]; exact pullback.condition.symm))
          hom_inv_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            apply pullback.hom_ext <;> simp [i₀]
          inv_hom_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            apply pullback.hom_ext <;> simp [i₀] }
      have hcomp : eL.hom ≫ (ObjectProperty.homMk
            (pullback.lift (pullback.fst q (endpointVertex (Δ[1] : SSet.{u}) b) ≫ G)
              (pullback.snd q (endpointVertex (Δ[1] : SSet.{u}) b))
              (by rw [Category.assoc, hG_fst, pullback.condition])) :
            (⟨pullback q (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
                (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩) ≫ eR.hom =
          ObjectProperty.homMk (i₀ ≫ g) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (pullback.lift i₀ _ _ ≫ pullback.lift _ _ _) ≫
            (pullback.fst _ _ ≫ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₀) = i₀ ≫ g
        simp only [Category.assoc, pullback.lift_fst_assoc]
        dsimp only [G]
        rw [CartesianMonoidalCategory.lift_snd]
      have hmid := IsBicategoricalEquivalence.of_comp_left
        (isBicategoricalEquivalence_of_strictIso eL)
        (by rw [hcomp]; exact hi₀g_eq)
      exact IsBicategoricalEquivalence.of_comp_right
        (isBicategoricalEquivalence_of_strictIso eR) hmid
    · have hb1 : SSet.stdSimplex.asOrderHom b 0 = 1 := Fin.eq_one_of_ne_zero _ hb0
      have hb_eq : b = stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; exact hb1
      have hev : endpointVertex (Δ[1] : SSet.{u}) b = SSet.stdSimplex.δ (0 : Fin 2) := by
        subst hb_eq
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      let eL : Q₁ ≅ ⟨pullback q (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩ :=
        { hom := ObjectProperty.homMk
            (pullback.lift i₁ (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q)
              (by rw [hev]; exact pullback.condition.symm))
          inv := ObjectProperty.homMk
            (pullback.lift (pullback.snd q (endpointVertex (Δ[1] : SSet.{u}) b))
              (pullback.fst q (endpointVertex (Δ[1] : SSet.{u}) b))
              (by rw [← hev]; exact pullback.condition.symm))
          hom_inv_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            apply pullback.hom_ext <;> simp [i₁]
          inv_hom_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            apply pullback.hom_ext <;> simp [i₁] }
      have hcomp : eL.hom ≫ (ObjectProperty.homMk
            (pullback.lift (pullback.fst q (endpointVertex (Δ[1] : SSet.{u}) b) ≫ G)
              (pullback.snd q (endpointVertex (Δ[1] : SSet.{u}) b))
              (by rw [Category.assoc, hG_fst, pullback.condition])) :
            (⟨pullback q (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
                (endpointVertex (Δ[1] : SSet.{u}) b), inferInstance⟩) ≫ eR.hom =
          ObjectProperty.homMk (i₁ ≫ g) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (pullback.lift i₁ _ _ ≫ pullback.lift _ _ _) ≫
            (pullback.fst _ _ ≫ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₀) = i₁ ≫ g
        simp only [Category.assoc, pullback.lift_fst_assoc]
        dsimp only [G]
        rw [CartesianMonoidalCategory.lift_snd]
      have hmid := IsBicategoricalEquivalence.of_comp_left
        (isBicategoricalEquivalence_of_strictIso eL)
        (by rw [hcomp]; exact hi₁g_eq)
      exact IsBicategoricalEquivalence.of_comp_right
        (isBicategoricalEquivalence_of_strictIso eR) hmid
  -- Step 3: Left-fibrant replacement `G = j ≫ v` gives a strict retract `F ⟶ F' ⟶ F` over `Δ[1]`
  -- with `v : F' ⟶ Δ[1] ⊗ F₀` a trivial fibration (`monomorphisms.rlp`).
  let F' : SSet.{u} := leftFibrantReplacement G
  let j : F ⟶ F' := toLeftFibrantReplacement G
  let v : F' ⟶ (Δ[1] : SSet.{u}) ⊗ F₀ := leftFibrantReplacementProj G
  have hj_la : leftAnodyneExtensions j := toLeftFibrantReplacement_leftAnodyne G
  have hjv : j ≫ v = G := toLeftFibrantReplacement_comp_proj G
  have : LeftFibration v := leftFibrantReplacementProj_leftFibration G
  let q' : F' ⟶ (Δ[1] : SSet.{u}) := v ≫ CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀
  have : LeftFibration q' := leftFibration_comp v (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) F₀)
  have : SSet.Quasicategory F' := quasicategory_of_leftFibration q'
  have hj_q' : j ≫ q' = q := by dsimp only [q']; rw [← Category.assoc, hjv, hG_fst]
  have : HasLiftingProperty j q := leftAnodyneExtensions_hasLiftingProperty hj_la
  have hsq_r : CommSq (𝟙 F) j q q' := ⟨by rw [Category.id_comp, hj_q']⟩
  let r : F' ⟶ F := hsq_r.lift
  have hjr : j ≫ r = 𝟙 F := hsq_r.fac_left
  have hrq : r ≫ q = q' := hsq_r.fac_right
  let F'Q : SSet.QCat.{u} := ⟨F', inferInstance⟩
  let jQ : QF ⟶ F'Q := ObjectProperty.homMk j
  let rQ : F'Q ⟶ QF := ObjectProperty.homMk r
  let vQ : F'Q ⟶ ⟨(Δ[1] : SSet.{u}) ⊗ F₀, inferInstance⟩ := ObjectProperty.homMk v
  have hj_eq : IsBicategoricalEquivalence jQ := by
    obtain ⟨H, hH0, hH1, hHp⟩ :=
      DirectRoofFiberClosure.leftFibration_verticalHomotopy_of_agree_on_leftAnodyne (p := q')
        hj_la
        (f := r ≫ j) (g := 𝟙 F')
        (by rw [Category.assoc, hj_q', hrq, Category.id_comp])
        (by rw [← Category.assoc, hjr, Category.id_comp, Category.comp_id])
    let _ : Category (QF ⟶ QF) := SSet.QCat.bicategory.homCategory QF QF
    let _ : Category (F'Q ⟶ F'Q) := SSet.QCat.bicategory.homCategory F'Q F'Q
    let hunit : 𝟙 QF ≅ jQ ≫ rQ :=
      eqToIso (by apply ObjectProperty.hom_ext SSet.Quasicategory; exact hjr.symm)
    let hcounit : rQ ≫ jQ ≅ 𝟙 F'Q :=
      DirectRoofFiberClosure.twoIso_of_verticalHomotopy_leftFibration (B := Δ1Q)
        (E := F'Q) (X := F'Q) (p := q') (f := rQ ≫ jQ) (g := 𝟙 F'Q)
        H hH0 hH1 hHp
    exact isBicategoricalEquivalence_of_twoIsos jQ rQ hunit hcounit
  have hv_eq : IsBicategoricalEquivalence vQ :=
    IsBicategoricalEquivalence.of_comp_left hj_eq (by
      have : jQ ≫ vQ = ObjectProperty.homMk G := by
        apply ObjectProperty.hom_ext SSet.Quasicategory; exact hjv
      rw [this]; exact hG_eq)
  have : LeftFibration vQ.hom := ‹LeftFibration v›
  have hv_rlp : (monomorphisms SSet.{u}).rlp v :=
    leftFibration_mem_monomorphisms_rlp_of_isBicategoricalEquivalence vQ hv_eq
  -- Step 4: Realign `v : F' ⟶ Δ[1] ⊗ F₀ ≅ pullback ι (fst : J ⊗ F₀ ⟶ J)` to a `LeftFibration`
  -- over `nerve EquivalenceInterval`, which is automatically a `RightFibration`.
  let ι : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
    equivalenceIntervalInclusion.{u}
  have : Mono ι := inferInstance
  let qJ : (CategoryTheory.nerve EquivalenceInterval.{u}) ⊗ F₀ ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} :=
    CartesianMonoidalCategory.fst _ F₀
  have : LeftFibration qJ := leftFibration_fst_of_kanComplex _ F₀
  let pbIso : (Δ[1] : SSet.{u}) ⊗ F₀ ≅ pullback ι qJ :=
    { hom := pullback.lift (CartesianMonoidalCategory.fst _ _) (ι ▷ F₀)
        (by rw [CartesianMonoidalCategory.whiskerRight_fst])
      inv := CartesianMonoidalCategory.lift (pullback.fst ι qJ)
        (pullback.snd ι qJ ≫ CartesianMonoidalCategory.snd _ F₀)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, pullback.lift_fst,
            Category.id_comp]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, pullback.lift_snd_assoc,
            CartesianMonoidalCategory.whiskerRight_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_fst,
            Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, pullback.condition]
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd] }
  let vPb : F' ⟶ pullback ι qJ := v ≫ pbIso.hom
  have hvPb_rlp : (monomorphisms SSet.{u}).rlp vPb := by
    intro A B i hi
    have : HasLiftingProperty i v := hv_rlp i hi
    have : HasLiftingProperty i pbIso.hom :=
      ⟨fun {f₁ g₁} sq ↦ ⟨⟨⟨g₁ ≫ pbIso.inv, by
        rw [← Category.assoc, ← sq.w, Category.assoc, pbIso.hom_inv_id, Category.comp_id],
        by rw [Category.assoc, pbIso.inv_hom_id, Category.comp_id]⟩⟩⟩⟩
    exact inferInstance
  have hLF_realign : LeftFibration (realignProj ι qJ vPb ≫ qJ) :=
    leftFibration_realignProj_comp ι qJ vPb hvPb_rlp
  have hRF_realign : RightFibration (realignProj ι qJ vPb ≫ qJ) :=
    rightFibration_of_leftFibration_over_equivInterval (realignProj ι qJ vPb ≫ qJ)
  have hRF_pb : RightFibration (pullback.fst ι (realignProj ι qJ vPb ≫ qJ)) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ι (realignProj ι qJ vPb ≫ qJ))
  have hinv_fst : (realignPullbackIso ι qJ vPb).inv ≫
      pullback.fst ι (realignProj ι qJ vPb ≫ qJ) = q' := by
    dsimp only [realignPullbackIso, vPb, pbIso, q']
    rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
  have hpb_q' : IsPullback q' (realignPullbackIso ι qJ vPb).inv
      (𝟙 (Δ[1] : SSet.{u})) (pullback.fst ι (realignProj ι qJ vPb ≫ qJ)) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, hinv_fst]⟩
  have hRF_q' : RightFibration q' := rightFibration_of_isPullback hpb_q'
  -- Step 5: `q` is a strict retract of `q'` over `Δ[1]`, hence `RightFibration q`.
  have hret : RetractArrow q q' :=
    { i := Arrow.homMk j (𝟙 (Δ[1] : SSet.{u})) (by simp [hj_q'])
      r := Arrow.homMk r (𝟙 (Δ[1] : SSet.{u})) (by simp [hrq])
      retract := by
        apply Arrow.hom_ext
        · exact hjr
        · exact Category.id_comp _ }
  exact ⟨rightFibrations.of_retract hret hRF_q'.mem⟩

/-- Exact dual of `rightFibration_of_leftFibration_over_deltaOne_of_fiberZero_allEdges_equiv`:
if `q : F ⟶ Δ[1]` is a `RightFibration` whose fiber inclusion `F₁ ↪ F` over `1 ∈ Δ[1]` is an
`allEdges`-localization equivalence, then `q` is also a `LeftFibration`. -/
theorem leftFibration_of_rightFibration_over_deltaOne_of_fiberOne_allEdges_equiv
    {F : SSet.{u}} (q : F ⟶ (Δ[1] : SSet.{u})) [RightFibration q]
    (hi₁ : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) q))
      (allEdges F)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q)
      (fun _ _ ↦ trivial)) :
    LeftFibration q := by
  let qOp : SSet.opFunctor.obj F ⟶ (Δ[1] : SSet.{u}) :=
    SSet.opFunctor.map q ≫ stdSimplex1OpIso.{u}.inv
  have : LeftFibration (SSet.opFunctor.map q) := leftFibration_op_of_rightFibration q
  have : LeftFibration qOp := leftFibration_comp_iso_s45 (SSet.opFunctor.map q) stdSimplex1OpIso.{u}.symm
  have hδ1_iso : SSet.stdSimplex.δ (1 : Fin 2) ≫ stdSimplex1OpIso.{u}.hom =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  have hδ1' : SSet.opFunctor.map (SSet.stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex1OpIso.{u}.inv =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.comp_id ((SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ _),
      ← Iso.hom_inv_id stdSimplex1OpIso.{u}, ← Category.assoc,
      Category.assoc (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom, hδ1_iso,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hpbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q) ≫
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
      (SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q))
      (SSet.stdSimplex.δ (1 : Fin 2)) qOp := by
    have h1 := (IsPullback.of_hasPullback (SSet.stdSimplex.δ (0 : Fin 2)) q).map SSet.opFunctor.{u}
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ h1.lift (s.fst ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv) s.snd (by
        rw [Category.assoc, ← hδ1_iso, ← Category.assoc, s.condition]
        dsimp only [qOp]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
      (fun s ↦ by rw [← Category.assoc, h1.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun s ↦ h1.lift_snd _ _ _)
      (fun s m h1m h2m ↦ by
        apply h1.hom_ext
        · rw [h1.lift_fst, ← h1m, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · rw [h1.lift_snd]; exact h2m)⟩⟩
    rw [Category.assoc, ← hδ1', ← Category.assoc, ← SSet.opFunctor.map_comp,
      pullback.condition, SSet.opFunctor.map_comp, Category.assoc]
  let ePb : SSet.opFunctor.obj (pullback (SSet.stdSimplex.δ (0 : Fin 2)) q) ≅
      pullback (SSet.stdSimplex.δ (1 : Fin 2)) qOp := hpbOp.isoPullback
  have hi₀Op : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) qOp))
      (allEdges (SSet.opFunctor.obj F))
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qOp)
      (fun _ _ ↦ trivial) := by
    have hop : IsWLocalizationEquivalence
        (allEdges (SSet.opFunctor.obj (pullback (SSet.stdSimplex.δ (0 : Fin 2)) q)))
        (allEdges (SSet.opFunctor.obj F))
        (SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q))
        (fun _ _ ↦ trivial) := by
      apply DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_op
      let e1 := (SSet.opEquivalence.{u}.unitIso.app (pullback (SSet.stdSimplex.δ (0 : Fin 2)) q)).symm
      let e2 := (SSet.opEquivalence.{u}.unitIso.app F).symm
      have hcommOp : SSet.opFunctor.map (SSet.opFunctor.map
            (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q)) ≫ e2.hom =
          e1.hom ≫ pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q :=
        SSet.opEquivalence.{u}.unitIso.inv.naturality _
      exact isWLocalizationEquivalence_allEdges_of_comp_right_s45a _ e2.hom
        (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso e2) (by
          rw [hcommOp]
          exact isWLocalizationEquivalence_allEdges_comp_s45a _ _
            (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso e1) hi₁)
    have hcomp : ePb.hom ≫ pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qOp =
        SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q) :=
      hpbOp.isoPullback_hom_snd
    exact isWLocalizationEquivalence_allEdges_of_comp_left ePb.hom _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso ePb)
      (by rw [hcomp]; exact hop)
  have hRF_qOp : RightFibration qOp :=
    rightFibration_of_leftFibration_over_deltaOne_of_fiberZero_allEdges_equiv qOp hi₀Op
  have hRF_op : RightFibration (SSet.opFunctor.map q) := by
    have heq : SSet.opFunctor.map q = qOp ≫ stdSimplex1OpIso.{u}.hom := by
      dsimp only [qOp]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [heq]
    exact rightFibration_comp_iso qOp stdSimplex1OpIso.{u}
  exact leftFibration_of_rightFibration_op_s45 q

end RightFibrationOverDeltaOne

end MergedSec45a

section MergedSec45b

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty Opposite Simplicial
open scoped SSet.modelCategoryQuillen MonoidalClosed
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts


/-! ## Section 5.2: CoCartesian/Cartesian Pushforward Homotopy over `Δ[1]` & Smooth/Proper Local Constancy -/

section PushforwardHomotopyOverDeltaOne

private lemma sset_map_comp_apply_s45b {X : SSet.{u}} {U V W : SimplexCategoryᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (x : X.obj U) :
    X.map g (X.map f x) = X.map (f ≫ g) x := by
  rw [X.map_comp]; rfl

private lemma isPushout_subcomplex_of_monic_cover_s45b
    {X Y : SSet.{u}} {A B : SSet.Subcomplex X} (hle : A ≤ B)
    (K : SSet.Subcomplex Y) (tMap : Y ⟶ X)
    (htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : Y.obj U},
      tMap.app U y₁ = tMap.app U y₂ → y₁ = y₂)
    (htMap_mem_B : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U), tMap.app U y ∈ B.obj U)
    (htMap_mem_A_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      tMap.app U y ∈ A.obj U ↔ y ∈ K.obj U)
    (hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : B.obj U),
      x.1 ∉ A.obj U → ∃ y : Y.obj U, tMap.app U y = x.1) :
    IsPushout
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } : (K : SSet.{u}) ⟶ (A : SSet.{u}))
      K.ι
      (SSet.Subcomplex.homOfLE hle)
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y } : Y ⟶ (B : SSet.{u})) := by
  classical
  let f_top : (K : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 }
  let f_bot : Y ⟶ (B : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y }
  have hsq : f_top ≫ SSet.Subcomplex.homOfLE hle = K.ι ≫ f_bot := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; rfl
  refine IsPushout.of_isColimit
    (Limits.PushoutCocone.isColimitAux'
      (Limits.PushoutCocone.mk (SSet.Subcomplex.homOfLE hle) f_bot hsq) fun sc ↦ ?_)
  let desc : (B : SSet.{u}) ⟶ sc.pt :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        if hx : x.1 ∈ A.obj U then
          sc.inl.app U ⟨x.1, hx⟩
        else
          sc.inr.app U (Classical.choose (hsurj x hx))
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : X.map φ x.1 ∈ A.obj V then sc.inl.app V ⟨X.map φ x.1, hx'⟩
          else sc.inr.app V (Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx'))) =
          sc.pt.map φ (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
            else sc.inr.app U (Classical.choose (hsurj x hx)))
        by_cases hx : x.1 ∈ A.obj U
        · have hx' : X.map φ x.1 ∈ A.obj V := A.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (sc.inl.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          let y := Classical.choose (hsurj x hx)
          have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
          have hy_map : tMap.app V (Y.map φ y) = X.map φ x.1 := by
            rw [← hy]; exact ConcreteCategory.congr_hom (tMap.naturality φ) y
          by_cases hx' : X.map φ x.1 ∈ A.obj V
          · simp only [hx', ↓reduceDIte]
            have hK : Y.map φ y ∈ K.obj V := (htMap_mem_A_iff _).1 (hy_map.symm ▸ hx')
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition V)
              ⟨Y.map φ y, hK⟩
            have hleft : sc.inl.app V ⟨X.map φ x.1, hx'⟩ =
                sc.inl.app V ⟨tMap.app V (Y.map φ y), (htMap_mem_A_iff _).2 hK⟩ :=
              congrArg (sc.inl.app V) (Subtype.ext hy_map.symm)
            rw [hleft]
            exact hcond.trans (ConcreteCategory.congr_hom (sc.inr.naturality φ) y)
          · simp only [hx', ↓reduceDIte]
            have hy' : Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx') = Y.map φ y :=
              htMap_inj ((Classical.choose_spec (hsurj ((B : SSet.{u}).map φ x) hx')).trans
                hy_map.symm)
            rw [hy']
            exact ConcreteCategory.congr_hom (sc.inr.naturality φ) y }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩ else _) = sc.inl.app U x
    simp [x.2]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    change (if hx : tMap.app U y ∈ A.obj U then sc.inl.app U ⟨tMap.app U y, hx⟩
      else sc.inr.app U (Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))) = sc.inr.app U y
    by_cases hx : tMap.app U y ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      have hK : y ∈ K.obj U := (htMap_mem_A_iff y).1 hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition U) ⟨y, hK⟩
    · simp only [hx, ↓reduceDIte]
      have hy' : Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx) = y :=
        htMap_inj (Classical.choose_spec (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))
      rw [hy']
  · intro m hm1 hm2
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
      else sc.inr.app U (Classical.choose (hsurj x hx)))
    by_cases hx : x.1 ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      let y := Classical.choose (hsurj x hx)
      have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
      have hm2y := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U) y
      have hxeq : x = ⟨tMap.app U y, htMap_mem_B y⟩ := Subtype.ext hy.symm
      exact (congrArg (m.app U) hxeq).trans hm2y

private lemma simplex_epi_factor_s45b {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ (c : ℕ) (_ : c ≤ b) (e : ⦋a⦌ ⟶ ⦋c⦌) (_ : Epi e) (m : ⦋c⦌ ⟶ ⦋b⦌),
      f = e ≫ m ∧ (¬ Epi f → c < b) := by
  classical
  let S : Finset (Fin (b + 1)) := Finset.univ.image f.toOrderHom
  have hSne : S.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  let c : ℕ := S.card - 1
  have hc : S.card = c + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hSne)).symm
  have hc_le : c ≤ b := by
    have hle : S.card ≤ b + 1 := by simpa using (Finset.card_le_univ S)
    omega
  let emb : Fin (c + 1) ↪o Fin (b + 1) := S.orderEmbOfFin hc
  have hemb_mem : ∀ i, emb i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hc i
  have hex : ∀ t : Fin (a + 1), ∃ i : Fin (c + 1), emb i = f.toOrderHom t := fun t ↦ by
    have ht : f.toOrderHom t ∈ S := Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩
    have hr : f.toOrderHom t ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S hc]; exact ht
    exact hr
  let eFun : Fin (a + 1) → Fin (c + 1) := fun t ↦ (hex t).choose
  have heFun_spec : ∀ t, emb (eFun t) = f.toOrderHom t := fun t ↦ (hex t).choose_spec
  have heFun_mono : Monotone eFun := fun t₁ t₂ ht ↦
    emb.le_iff_le.1 (by rw [heFun_spec t₁, heFun_spec t₂]; exact f.toOrderHom.monotone ht)
  let e : ⦋a⦌ ⟶ ⦋c⦌ := SimplexCategory.Hom.mk ⟨eFun, heFun_mono⟩
  have he_surj : Function.Surjective e.toOrderHom := fun i ↦ by
    rcases Finset.mem_image.1 (hemb_mem i) with ⟨t, _, ht⟩
    exact ⟨t, emb.injective (by change emb (eFun t) = emb i; rw [heFun_spec t, ht])⟩
  have he_epi : Epi e := SimplexCategory.epi_iff_surjective.2 he_surj
  let m : ⦋c⦌ ⟶ ⦋b⦌ := SimplexCategory.Hom.mk emb.toOrderHom
  refine ⟨c, hc_le, e, he_epi, m, ?_, ?_⟩
  · ext t; exact congrArg Fin.val (heFun_spec t).symm
  · intro hne
    rw [SimplexCategory.epi_iff_surjective] at hne
    unfold Function.Surjective at hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∉ S := by
      intro hmem; rcases Finset.mem_image.1 hmem with ⟨t, _, ht⟩; exact hj t ht
    have hlt : S.card < (Finset.univ : Finset (Fin (b + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq ↦
        hjS (heq ▸ Finset.mem_univ j)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega

/-- Exact dual of `DirectRoofDescent.leftAnodyneExtensions_of_strongRetraction`:
any monomorphism `ι : E₁ ⟶ E` with a retraction `r : E ⟶ E₁` (`ι ≫ r = 𝟙 E₁`) and a strong
homotopy `H : Δ[1] ⊗ E ⟶ E` from `𝟙 E` (at `{0}`) to `r ≫ ι` (at `{1}`) fixing `E₁` belongs to
`rightAnodyneExtensions`. -/
theorem rightAnodyneExtensions_of_strongRetraction
    {E₁ E : SSet.{u}} (ι : E₁ ⟶ E) [Mono ι] (r : E ⟶ E₁) (hr : ι ≫ r = 𝟙 E₁)
    (H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H = 𝟙 E)
    (h1 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ H =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι)
    (hfix : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₁ ≫ ι) :
    UnderSliceFibrantReplacement.rightAnodyneExtensions ι := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ι
  have hsq : UnderSliceFibrantReplacement.rightAnodyneExtensions sq.ι :=
    DirectRoofDescent.rightAnodyneExtensions_pushoutObjObjι' sq
      DirectRoofDescent.deltaZero_mem_rightAnodyneExtensions
  let iTop : E₁ ⟶ sq.pt :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) ≫ sq.inl
  let rTop : sq.pt ⟶ E₁ :=
    sq.isPushout.desc
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₁)
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r)
      (by
        change (SSet.stdSimplex.δ (0 : Fin 2) ▷ E₁) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₁ =
          (((Δ[0] : SSet.{u}) ◁ ι) ≫ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E) ≫ r
        rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, hr, Category.comp_id])
  let iBot : E ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E)
  let rBot : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := H
  have hret : RetractArrow ι sq.ι :=
    { i := Arrow.homMk iTop iBot (by
        dsimp only [iTop, iBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        rw [Category.assoc, sq.inl_ι]
        change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) ≫
            ((Δ[1] : SSet.{u}) ◁ ι) =
          ι ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E)
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          ext U s; rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
            CartesianMonoidalCategory.lift_snd, Category.comp_id])
      r := Arrow.homMk rTop rBot (by
        dsimp only [rTop, rBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        apply sq.isPushout.hom_ext
        · rw [sq.inl_ι_assoc, sq.isPushout.inl_desc_assoc]
          exact hfix.symm
        · rw [sq.inr_ι_assoc, sq.isPushout.inr_desc_assoc]
          change (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r) ≫ ι =
            (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ H
          rw [Category.assoc]; exact h1.symm)
      retract := by
        apply Arrow.hom_ext
        · dsimp only [iTop, rTop, Arrow.homMk_left, Arrow.comp_left, Arrow.id_left]
          rw [Category.assoc, sq.isPushout.inl_desc]
          exact CartesianMonoidalCategory.lift_snd _ _
        · dsimp only [iBot, rBot, Arrow.homMk_right, Arrow.comp_right, Arrow.id_right]
          exact h0 }
  exact MorphismProperty.of_retract hret hsq

private lemma quasicategory_stdSimplex_s45b (m : ℕ) : SSet.Quasicategory (Δ[m] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve m).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve m).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma isCoCartesianEdge_degenerate_over_stdSimplex_s45b
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (x : E' _⦋0⦌) :
    IsCoCartesianEdge q (E'.σ (0 : Fin 1) x) := by
  have : SSet.Quasicategory (Δ[m] : SSet.{u}) := quasicategory_stdSimplex_s45b m
  have : SSet.Quasicategory E' := SSet.quasicategory_of_innerFibration q
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  have heq : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge f)) := by
    have h1 : E'.δ 1 (specialLeftHornEdge f) = x := by
      rw [hedge]; exact (SSet.Edge.id x).src_eq
    have h0 : E'.δ 0 (specialLeftHornEdge f) = x := by
      rw [hedge]; exact (SSet.Edge.id x).tgt_eq
    have hcast : SSet.Edge.castEndpoints h1 h0 (SSet.Edge.id x) =
        SSet.Edge.mk' (specialLeftHornEdge f) := by
      have hcast_edge : ∀ {a b a' b' : E' _⦋0⦌} (ha : a' = a) (hb : b' = b) (e : SSet.Edge a b),
          (SSet.Edge.castEndpoints ha hb e).edge = e.edge := by
        rintro _ _ _ _ rfl rfl _; rfl
      ext; rw [hcast_edge]; exact hedge.symm
    rw [← hcast]
    exact (edgeIsEquivalence_id x).castEndpoints h1 h0
  obtain ⟨l, hl⟩ := hasAllSpecialLeftHornFillers_direct E' n f heq
  refine ⟨l, hl, ?_⟩
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro t
  let vt : (Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t)
  have hvt : vt ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj_zero]; trivial
  have hcomm_t := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) ⟨vt, hvt⟩
  have hl_t := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) ⟨vt, hvt⟩
  have h1 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (l ≫ q))).toOrderHom t =
      (SSet.stdSimplex.objEquiv ((l ≫ q).app (op ⦋0⦌) vt)).toOrderHom 0 := by
    have hnat : (l ≫ q).app (op ⦋0⦌) vt =
        (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          ((l ≫ q).app (op ⦋n + 2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) := by
      have hvt_eq : vt = (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
        apply SSet.stdSimplex.ext; intro s; rfl
      rw [hvt_eq]
      exact ConcreteCategory.congr_hom ((l ≫ q).naturality _) _
    rw [hnat]; rfl
  have h2 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom t =
      (SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌) vt)).toOrderHom 0 := by
    have hnat : g.app (op ⦋0⦌) vt =
        (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (g.app (op ⦋n + 2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) := by
      have hvt_eq : vt = (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
        apply SSet.stdSimplex.ext; intro s; rfl
      rw [hvt_eq]
      exact ConcreteCategory.congr_hom (g.naturality _) _
    rw [hnat]; rfl
  have hval : (l ≫ q).app (op ⦋0⦌) vt = g.app (op ⦋0⦌) vt := by
    change q.app (op ⦋0⦌) (l.app (op ⦋0⦌) vt) = g.app (op ⦋0⦌) vt
    have hl_t' : l.app (op ⦋0⦌) vt = f.app (op ⦋0⦌) ⟨vt, hvt⟩ := hl_t
    rw [hl_t']
    exact hcomm_t
  change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (l ≫ q))).toOrderHom t =
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom t
  rw [h1, h2, hval]

private def prismShuffleFst_s45b (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin (d + 1) :=
  if _ : x.val ≤ j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private def prismShuffleSnd_s45b (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin 2 :=
  if x.val ≤ j.val then 0 else 1

private def prismShuffle_s45b (d : ℕ) (j : Fin (d + 1)) :
    (Δ[d + 1] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let α : ⦋d + 1⦌ ⟶ ⦋d⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleFst_s45b d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleFst_s45b]
          split_ifs with ha hb hb <;> simp only [Fin.le_def] at hab ⊢ <;> omega⟩
  let β : ⦋d + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleSnd_s45b d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleSnd_s45b]
          split_ifs with ha hb hb
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso; exact ha (le_trans (Fin.le_def.1 hab) hb)
          · exact le_rfl⟩
  { app := fun U ↦ TypeCat.ofHom fun s ↦
      ((SSet.stdSimplex.map α).app U s, (SSet.stdSimplex.map β).app U s)
    naturality := fun U V φ ↦ by
      apply ConcreteCategory.hom_ext; intro s
      exact Prod.ext rfl rfl }

private def prismBaseSub_s45b (d : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1 ∈ (SSet.boundary.{u} d).obj U }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hb
    · left; intro t; exact h0 (φ.unop.toOrderHom t)
    · right; exact (SSet.boundary.{u} d).map φ hb

private def prismFilt_s45b (d r : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p ∈ (prismBaseSub_s45b.{u} d).obj U ∨
      ∃ (j : Fin (d + 1)), d + 1 ≤ j.val + r ∧
        ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle_s45b.{u} d j).app U s = p }
  map {_U _V} φ _p hp := by
    rcases hp with hb | ⟨j, hj, s, rfl⟩
    · exact Or.inl ((prismBaseSub_s45b.{u} d).map φ hb)
    · refine Or.inr ⟨j, hj, (Δ[d + 1] : SSet.{u}).map φ s, ?_⟩
      exact ConcreteCategory.congr_hom ((prismShuffle_s45b.{u} d j).naturality φ) s

private lemma prismLift_of_coCartesian_s45b
    {d : ℕ} (hd : 1 ≤ d) {E' B : SSet.{u}} (q : E' ⟶ B) [SSet.InnerFibration q]
    (u : (prismBaseSub_s45b.{u} d : SSet.{u}) ⟶ E')
    (v : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hcomm : u ≫ q = (prismBaseSub_s45b.{u} d).ι ≫ v)
    (hco : IsCoCartesianEdge q
      (u.app (op ⦋1⦌)
        ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
          Or.inr (by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨⟨1, by omega⟩, ?_⟩
            rintro ⟨t, ht⟩
            have : (0 : ℕ) = 1 := congrArg Fin.val ht
            omega)⟩)) :
    ∃ l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E',
      (prismBaseSub_s45b.{u} d).ι ≫ l = u ∧ l ≫ q = v := by
  classical
  have hshuf_inj : ∀ (j : Fin (d + 1)) {U : SimplexCategoryᵒᵖ}
      {s₁ s₂ : (Δ[d + 1] : SSet.{u}).obj U},
      (prismShuffle_s45b.{u} d j).app U s₁ = (prismShuffle_s45b.{u} d j).app U s₂ → s₁ = s₂ := by
    intro j U s₁ s₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply SSet.stdSimplex.ext; intro t
    have hf1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h1
    have hf2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h2
    change prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf1
    change prismShuffleSnd_s45b d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleSnd_s45b d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf2
    dsimp only [prismShuffleFst_s45b, prismShuffleSnd_s45b] at hf1 hf2
    change (SSet.stdSimplex.objEquiv s₁).toOrderHom t = (SSet.stdSimplex.objEquiv s₂).toOrderHom t
    apply Fin.ext
    split_ifs at hf1 hf2 with c1 c2 c2 <;> simp only [Fin.ext_iff] at hf1 hf2
    · exact hf1
    · exact absurd hf2 (by decide)
    · exact absurd hf2 (by decide)
    · omega
  have hfilt_zero : prismFilt_s45b.{u} d 0 = prismBaseSub_s45b.{u} d := by
    ext U p; constructor
    · rintro (hp | ⟨j, hj, _⟩)
      · exact hp
      · omega
    · exact Or.inl
  have hfilt_top : prismFilt_s45b.{u} d (d + 1) = ⊤ := by
    ext U p; constructor
    · intro _; trivial
    · intro _
      by_cases h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1
        · refine Or.inr ⟨0, by omega, ?_⟩
          let sFun : Fin (U.unop.len + 1) → Fin (d + 2) := fun t ↦
            ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1, by
              have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
              dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
          let s : (Δ[d + 1] : SSet.{u}).obj U :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨sFun, fun a b hab ↦ by
              simp only [sFun, Fin.le_def]
              exact Nat.add_le_add_right ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab) 1⟩)
          refine ⟨s, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
            change (prismShuffleFst_s45b d 0 (sFun t)).val =
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [prismShuffleFst_s45b, sFun]; simp
          · apply SSet.stdSimplex.ext; intro t
            change (if ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ 0 then (0 : Fin 2) else 1) =
              (SSet.stdSimplex.objEquiv p.2).toOrderHom t
            rw [h1 t]; simp
        · push Not at h0 h1
          let Z := Finset.univ.filter (fun t : Fin (U.unop.len + 1) ↦
            (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0)
          have hZne : Z.Nonempty := by
            obtain ⟨t, ht⟩ := h1
            refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            match hv : (SSet.stdSimplex.objEquiv p.2).toOrderHom t with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exact absurd hv ht
          let tMax := Z.max' hZne
          have htMax_mem : (SSet.stdSimplex.objEquiv p.2).toOrderHom tMax = 0 :=
            (Finset.mem_filter.1 (Z.max'_mem hZne)).2
          let j : Fin (d + 1) := (SSet.stdSimplex.objEquiv p.1).toOrderHom tMax
          let sFun : Fin (U.unop.len + 1) → Fin (d + 2) := fun t ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val, by
                have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
            else
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1, by
                have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
          have hsMono : Monotone sFun := fun a b hab ↦ by
            dsimp only [sFun]
            have hp1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
            have hp2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
            split_ifs with ha hb hb
            · exact Fin.mk_le_mk.2 hp1
            · exact Fin.mk_le_mk.2 (Nat.le_succ_of_le hp1)
            · exfalso; apply ha; apply Fin.ext
              have : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≤
                  ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).val := hp2
              rw [hb] at this; exact Nat.eq_zero_of_le_zero this
            · exact Fin.mk_le_mk.2 (Nat.add_le_add_right hp1 1)
          let s : (Δ[d + 1] : SSet.{u}).obj U :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨sFun, hsMono⟩)
          refine Or.inr ⟨j, by omega, s, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t
            apply Fin.ext
            change (if h : (sFun t).val ≤ j.val then
                (⟨(sFun t).val, _⟩ : Fin (d + 1))
              else ⟨(sFun t).val - 1, _⟩).val = ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [sFun]
            by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Z.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle
              simp [ht, hjle]
            · have htgt : tMax < t := by
                by_contra hle; push Not at hle
                apply ht; apply Fin.ext
                have := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
                rw [htMax_mem] at this; exact Nat.eq_zero_of_le_zero this
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt htgt)
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              simp [ht, hnot]
          · apply SSet.stdSimplex.ext; intro t
            change (if (sFun t).val ≤ j.val then (0 : Fin 2) else 1) =
              (SSet.stdSimplex.objEquiv p.2).toOrderHom t
            dsimp only [sFun]
            by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Z.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle
              simp [ht, hjle]
            · have htgt : tMax < t := by
                by_contra hle; push Not at hle
                apply ht; apply Fin.ext
                have := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
                rw [htMax_mem] at this; exact Nat.eq_zero_of_le_zero this
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt htgt)
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              simp only [ht, ↓reduceIte, hnot]
              have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
              dsimp only [SimplexCategory.len_mk] at hlt
              apply Fin.ext
              have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val ≠ 0 :=
                fun h ↦ ht (Fin.ext h)
              omega
  have hstep : ∀ (r : ℕ), r ≤ d + 1 →
      ∃ L : (prismFilt_s45b.{u} d r : SSet.{u}) ⟶ E',
        SSet.Subcomplex.homOfLE (show prismBaseSub_s45b.{u} d ≤ prismFilt_s45b.{u} d r from
          fun _ _ hp ↦ Or.inl hp) ≫ L = u ∧
        L ≫ q = (prismFilt_s45b.{u} d r).ι ≫ v := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨SSet.Subcomplex.homOfLE (le_of_eq hfilt_zero) ≫ u, ?_, ?_⟩
      · rw [← Category.assoc]; exact Category.id_comp u
      · rw [Category.assoc, hcomm, ← Category.assoc]; rfl
    | succ r ih =>
      obtain ⟨Lr, hLr_u, hLr_v⟩ := ih (by omega)
      let j : Fin (d + 1) := ⟨d - r, by omega⟩
      let j' : Fin (d + 2) := ⟨j.val, by omega⟩
      have hle : prismFilt_s45b.{u} d r ≤ prismFilt_s45b.{u} d (r + 1) := fun _ _ hp ↦ by
        rcases hp with hb | ⟨i, hi, s, hs⟩
        · exact Or.inl hb
        · exact Or.inr ⟨i, by omega, s, hs⟩
      have hmem_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle_s45b.{u} d j).app U s ∈ (prismFilt_s45b.{u} d (r + 1)).obj U := fun s ↦
        Or.inr ⟨j, by dsimp only [j]; omega, s, rfl⟩
      have hmem_prev_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle_s45b.{u} d j).app U s ∈ (prismFilt_s45b.{u} d r).obj U ↔
            s ∈ (SSet.horn.{u} (d + 1) j').obj U := by
        intro U s
        rw [SSet.mem_horn_iff_notMem_range]
        constructor
        · intro hp
          rcases hp with (h0 | hb) | ⟨i, hi, s', hs'⟩
          · refine ⟨Fin.last (d + 1), by simp [j', j, Fin.ext_iff]; omega, ?_⟩
            rintro ⟨t, ht⟩
            have h0t := h0 t
            change prismShuffleSnd_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 at h0t
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = Fin.last (d + 1) := ht
            rw [ht'] at h0t
            dsimp only [prismShuffleSnd_s45b] at h0t
            have hnot : ¬ ((Fin.last (d + 1) : Fin (d + 2)).val ≤ j.val) := by
              simp only [Fin.val_last]; omega
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)] at h0t
            exact absurd h0t (by decide)
          · rw [SSet.mem_boundary_iff_notMem_range] at hb
            obtain ⟨a, ha⟩ := hb
            by_cases haj : a.val < j.val
            · refine ⟨⟨a.val, by omega⟩, by simp [j', Fin.ext_iff]; omega, ?_⟩
              rintro ⟨t, ht⟩
              apply ha; refine ⟨t, ?_⟩
              change prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
              have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                  ⟨a.val, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
              rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_s45b]; simp [le_of_lt haj]
            · by_cases haeq : a.val = j.val
              · refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_s45b]; simp [haeq]
              · refine ⟨⟨a.val + 1, by omega⟩, by simp [j', Fin.ext_iff]; omega, ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨a.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst_s45b]
                have hnot : ¬ (a.val + 1 ≤ j.val) := by omega
                simp [hnot]
          · have hij : j.val < i.val := by dsimp only [j] at *; omega
            refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
            rintro ⟨t, ht⟩
            have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom t) hs'
            have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom t) hs'
            change prismShuffleFst_s45b d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h1
            change prismShuffleSnd_s45b d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleSnd_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h2
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
            rw [ht'] at h1 h2
            dsimp only [prismShuffleFst_s45b, prismShuffleSnd_s45b] at h1 h2
            have hnotj : ¬ (j.val + 1 ≤ j.val) := by omega
            simp only [hnotj, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
            split_ifs at h1 h2 with c
            · simp at h2
            · simp only [Fin.ext_iff] at h1; omega
        · rintro ⟨a, hane, hanot⟩
          by_cases haj : a.val < j.val
          · refine Or.inl (Or.inr ?_)
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨⟨a.val, by omega⟩, ?_⟩
            rintro ⟨t, ht⟩
            apply hanot; refine ⟨t, ?_⟩
            apply Fin.ext
            change (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then
                (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
              else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩) = ⟨a.val, _⟩ at ht
            split_ifs at ht with c <;> simp only [Fin.ext_iff] at ht <;> omega
          · by_cases haeq : a.val = j.val + 1
            · by_cases hjd : j.val = d
              · refine Or.inl (Or.inl fun t ↦ ?_)
                change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2) else 1) = 0
                have hle_j : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val := by
                  have hlt := ((SSet.stdSimplex.objEquiv s).toOrderHom t).isLt
                  dsimp only [SimplexCategory.len_mk] at hlt
                  have hne : (SSet.stdSimplex.objEquiv s).toOrderHom t ≠ a := fun h ↦ hanot ⟨t, h⟩
                  have hne' : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ a.val :=
                    fun h ↦ hne (Fin.ext h)
                  omega
                simp [hle_j]
              · let i : Fin (d + 1) := ⟨j.val + 1, by omega⟩
                refine Or.inr ⟨i, by dsimp only [i, j]; omega, s, Prod.ext ?_ ?_⟩
                · apply SSet.stdSimplex.ext; intro t
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ j.val + 1 := by
                    intro h; apply hanot
                    exact ⟨t, Fin.ext (by change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val; omega)⟩
                  apply Fin.ext
                  change (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ i.val then
                      (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
                    else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩).val =
                    (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then
                      (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
                    else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩).val
                  dsimp only [i]
                  split_ifs with c1 c2 c2 <;> omega
                · apply SSet.stdSimplex.ext; intro t
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ j.val + 1 := by
                    intro h; apply hanot
                    exact ⟨t, Fin.ext (by change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val; omega)⟩
                  change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ i.val then (0 : Fin 2) else 1) =
                    (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2) else 1)
                  dsimp only [i]
                  split_ifs with c1 c2 c2 <;> omega
            · have hagt : j.val + 1 < a.val := by
                have : a.val ≠ j.val := fun h ↦ hane (Fin.ext h)
                omega
              refine Or.inl (Or.inr ?_)
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
              rintro ⟨t, ht⟩
              apply hanot; refine ⟨t, ?_⟩
              change (SSet.stdSimplex.objEquiv s).toOrderHom t = a
              change prismShuffleFst_s45b d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = ⟨a.val - 1, by omega⟩ at ht
              dsimp only [prismShuffleFst_s45b] at ht
              apply Fin.ext
              split_ifs at ht with c <;> simp only [Fin.ext_iff] at ht <;> omega
      have hsurj : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismFilt_s45b.{u} d (r + 1)).obj U),
          p.1 ∉ (prismFilt_s45b.{u} d r).obj U →
            ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle_s45b.{u} d j).app U s = p.1 := by
        intro U p hnot
        rcases p.2 with hb | ⟨i, hi, s, hs⟩
        · exact absurd (Or.inl hb) hnot
        · by_cases hij : i = j
          · exact ⟨s, hij ▸ hs⟩
          · exfalso; apply hnot
            have : d + 1 ≤ i.val + r := by
              have : i.val ≠ d - r := fun h ↦ hij (Fin.ext h)
              omega
            exact Or.inr ⟨i, this, s, hs⟩
      have hpo := isPushout_subcomplex_of_monic_cover_s45b hle (SSet.horn.{u} (d + 1) j')
        (prismShuffle_s45b.{u} d j) (hshuf_inj j) hmem_next hmem_prev_iff hsurj
      let fHorn : (Λ[d + 1, j'] : SSet.{u}) ⟶ E' :=
        ({ app := fun U ↦ TypeCat.ofHom fun s ↦
             ⟨(prismShuffle_s45b.{u} d j).app U s.1, (hmem_prev_iff s.1).2 s.2⟩
           naturality := fun U V φ ↦ by
             apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
             exact ConcreteCategory.congr_hom ((prismShuffle_s45b.{u} d j).naturality φ) s.1 } :
          (Λ[d + 1, j'] : SSet.{u}) ⟶ (prismFilt_s45b.{u} d r : SSet.{u})) ≫ Lr
      let gSimp : (Δ[d + 1] : SSet.{u}) ⟶ B := prismShuffle_s45b.{u} d j ≫ v
      have hcomm_horn : fHorn ≫ q = (SSet.horn.{u} (d + 1) j').ι ≫ gSimp := by
        dsimp only [fHorn, gSimp]
        rw [Category.assoc, hLr_v, ← Category.assoc]
        rfl
      have hex_fill : ∃ lS : (Δ[d + 1] : SSet.{u}) ⟶ E',
          (SSet.horn.{u} (d + 1) j').ι ≫ lS = fHorn ∧ lS ≫ q = gSimp := by
        by_cases hj0 : 0 < j.val
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have h0 : (0 : Fin (d' + 3)) < j' := by
            simp only [Fin.lt_def, Fin.val_zero, j']; omega
          have hn : j' < Fin.last (d' + 2) := by
            simp only [Fin.lt_def, Fin.val_last, j', j]; omega
          have hlp : HasLiftingProperty (SSet.horn.{u} (d' + 2) j').ι q :=
            (SSet.innerFibration_iff q).mp inferInstance _
              (SSet.innerHornInclusions.intro j' h0 hn)
          have hsq : CommSq fHorn (SSet.horn.{u} (d' + 2) j').ι q gSimp := ⟨hcomm_horn⟩
          have : hsq.HasLift := hlp.sq_hasLift hsq
          exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hjval : j.val = 0 := by omega
          have hj_eq : j' = (0 : Fin (d' + 3)) := Fin.ext (by dsimp only [j']; exact hjval)
          let eHornHom : (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) ⟶ (Λ[d' + 2, j'] : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.1, by rw [hj_eq]; exact s.2⟩
              naturality := fun _ _ _ ↦ rfl }
          let eHornInv : (Λ[d' + 2, j'] : SSet.{u}) ⟶ (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.1, by rw [← hj_eq]; exact s.2⟩
              naturality := fun _ _ _ ↦ rfl }
          have hcomm0 : (eHornHom ≫ fHorn) ≫ q =
              (SSet.horn.{u} (d' + 2) (0 : Fin (d' + 3))).ι ≫ gSimp := by
            rw [Category.assoc, hcomm_horn, ← Category.assoc]
            rfl
          let inc01 : ⦋1⦌ ⟶ ⦋d' + 2⦌ :=
            SimplexCategory.Hom.mk ⟨fun t ↦ ⟨t.val, by
              have ht : t.val < 2 := t.isLt; dsimp only [SimplexCategory.len_mk]; omega⟩,
              fun _ _ h ↦ h⟩
          have hshuf0 : (prismShuffle_s45b.{u} (d' + 1) j).app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm inc01) =
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d' + 1⦌ 0),
               SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
            refine Prod.ext ?_ ?_
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleFst_s45b (d' + 1) j (inc01.toOrderHom t)).val = 0
              dsimp only [prismShuffleFst_s45b, inc01]
              fin_cases t <;> simp [hjval]
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleSnd_s45b (d' + 1) j (inc01.toOrderHom t)).val = t.val
              dsimp only [prismShuffleSnd_s45b, inc01]
              fin_cases t <;> simp [hjval]
          have hLr_base := ConcreteCategory.congr_hom (NatTrans.congr_app hLr_u (op ⦋1⦌))
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d' + 1⦌ 0),
              SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
              Or.inr (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨⟨1, by omega⟩, ?_⟩
                rintro ⟨t, ht⟩
                have : (0 : ℕ) = 1 := congrArg Fin.val ht
                omega)⟩
          obtain ⟨lS, hlS1, hlS2⟩ :=
            (isCoCartesianEdge_iff_leftHorn q _).1 hco d' (eHornHom ≫ fHorn) gSimp hcomm0 (by
              rw [← hLr_base]
              have heval : specialLeftHornEdge (eHornHom ≫ fHorn) =
                  Lr.app (op ⦋1⦌)
                    ⟨(prismShuffle_s45b.{u} (d' + 1) j).app (op ⦋1⦌)
                      (SSet.stdSimplex.objEquiv.symm inc01),
                      (hmem_prev_iff _).2 (by
                        rw [hj_eq]
                        rw [SSet.mem_horn_iff_notMem_range]
                        refine ⟨Fin.last (d' + 2), by simp [Fin.ext_iff], ?_⟩
                        rintro ⟨t, ht⟩
                        have h1 : t.val = d' + 2 := congrArg Fin.val ht
                        have h2 : t.val < 2 := t.isLt
                        omega)⟩ := by
                dsimp only [specialLeftHornEdge, eHornHom, fHorn]
                change Lr.app (op ⦋1⦌) _ = Lr.app (op ⦋1⦌) _
                rfl
              rw [heval]
              change Lr.app (op ⦋1⦌) _ = Lr.app (op ⦋1⦌) _
              congr 1; apply Subtype.ext; exact hshuf0)
          refine ⟨lS, ?_, hlS2⟩
          have hinv : eHornInv ≫ eHornHom = 𝟙 _ := rfl
          have hι' : eHornInv ≫ (SSet.horn.{u} (d' + 2) (0 : Fin (d' + 3))).ι =
              (SSet.horn.{u} (d' + 2) j').ι := rfl
          rw [← hι', Category.assoc, hlS1, ← Category.assoc, hinv, Category.id_comp]
      obtain ⟨lS, hlS_left, hlS_right⟩ := hex_fill
      let Lnext : (prismFilt_s45b.{u} d (r + 1) : SSet.{u}) ⟶ E' :=
        hpo.desc Lr lS hlS_left.symm
      refine ⟨Lnext, ?_, ?_⟩
      · have hcomp : SSet.Subcomplex.homOfLE (show prismBaseSub_s45b.{u} d ≤ prismFilt_s45b.{u} d (r + 1) from
            fun _ _ hp ↦ Or.inl hp) =
            SSet.Subcomplex.homOfLE (show prismBaseSub_s45b.{u} d ≤ prismFilt_s45b.{u} d r from
              fun _ _ hp ↦ Or.inl hp) ≫ SSet.Subcomplex.homOfLE hle := rfl
        rw [hcomp, Category.assoc, hpo.inl_desc, hLr_u]
      · apply hpo.hom_ext
        · rw [hpo.inl_desc_assoc, hLr_v]; rfl
        · rw [hpo.inr_desc_assoc, hlS_right]; rfl
  obtain ⟨Ltop, hLtop_u, hLtop_v⟩ := hstep (d + 1) (le_refl _)
  let eTop : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (prismFilt_s45b.{u} d (d + 1) : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p, by rw [hfilt_top]; trivial⟩
      naturality := fun _ _ _ ↦ rfl }
  refine ⟨eTop ≫ Ltop, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hLtop_u
  · rw [Category.assoc, hLtop_v]
    rfl

/-- Target projection `E ⊗ Δ[1] ⟶ Δ[1]` for the pushforward homotopy over `Δ[1]`:
`(x, ε) ↦ max (q x) ε` pointwise in `Fin 2`. -/
private def pushforwardProjDeltaOne {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) :
    E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun t ↦ max ((SSet.stdSimplex.objEquiv (q.app U p.1)).toOrderHom t)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom t),
         fun a b hab ↦
           max_le_max ((SSet.stdSimplex.objEquiv (q.app U p.1)).toOrderHom.monotone hab)
                      ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩)
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro t
    have hnat : q.app V (E.map φ p.1) = (Δ[1] : SSet.{u}).map φ (q.app U p.1) :=
      NatTrans.naturality_apply q φ p.1
    change max ((SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1))).toOrderHom t)
               ((SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2)).toOrderHom t) =
           max ((SSet.stdSimplex.objEquiv (q.app U p.1)).toOrderHom (φ.unop.toOrderHom t))
               ((SSet.stdSimplex.objEquiv p.2).toOrderHom (φ.unop.toOrderHom t))
    rw [hnat]; rfl

/-- Skeletal filtration `deltaOneSkE q d ⊆ E ⊗ Δ[1]`: `(x, ε)` lies in `deltaOneSkE q d` iff
`ε = 0`, or `q x = 1` (i.e. `x ∈ E₁`), or `x` factors through a simplex of dimension `< d`. -/
private def deltaOneSkE {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) (d : ℕ) :
    SSet.Subcomplex (E ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : (E ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv (q.app U p.1)).toOrderHom t = 1) ∨
      ∃ (r : ℕ) (_ : r < d) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌), p.1 = E.map f.op y }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | h1 | ⟨r, hr, f, y, hy⟩
    · exact Or.inl fun t ↦ h0 (φ.unop.toOrderHom t)
    · refine Or.inr (Or.inl fun t ↦ ?_)
      have hnat : q.app _V (E.map φ _p.1) = (Δ[1] : SSet.{u}).map φ (q.app _U _p.1) :=
        NatTrans.naturality_apply q φ _p.1
      change (SSet.stdSimplex.objEquiv (q.app _V (E.map φ _p.1))).toOrderHom t = 1
      rw [hnat]; exact h1 (φ.unop.toOrderHom t)
    · refine Or.inr (Or.inr ⟨r, hr, φ.unop ≫ f, y, ?_⟩)
      change E.map φ _p.1 = E.map (φ.unop ≫ f).op y
      rw [hy, sset_map_comp_apply_s45b]; rfl

private lemma deltaOneSkE_mono {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) (d : ℕ) :
    deltaOneSkE q d ≤ deltaOneSkE q (d + 1) := fun _ _ hp ↦
  hp.imp id (fun h ↦ h.imp id (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_succ_of_lt hr, f, y, hy⟩))

private lemma deltaOne_nondeg_lt {E : SSet.{u}} {d : ℕ} {U : SimplexCategoryᵒᵖ} (x : E.obj U)
    (hx : ∃ (r₀ : ℕ) (_ : r₀ < d) (f₀ : U.unop ⟶ ⦋r₀⦌) (y₀ : E _⦋r₀⦌), x = E.map f₀.op y₀)
    {r : ℕ} (f : U.unop ⟶ ⦋r⦌) [Epi f] (y : E.nonDegenerate r) (hy : x = E.map f.op y.1) :
    r < d := by
  obtain ⟨r₀, hr₀, f₀, y₀, hy₀⟩ := hx
  obtain ⟨r₁, g₁, hg₁_epi, z₁, hz₁⟩ := E.exists_nonDegenerate y₀
  have h1 : x = E.map (f₀ ≫ g₁).op z₁.1 := by
    rw [hy₀, hz₁, sset_map_comp_apply_s45b]; rfl
  obtain ⟨c, hc_le, e, he_epi, m_f, hfac, _⟩ := simplex_epi_factor_s45b (f₀ ≫ g₁)
  obtain ⟨r₂, g₂, hg₂_epi, z₂, hz₂⟩ := E.exists_nonDegenerate (E.map m_f.op z₁.1)
  have hx2 : x = E.map (e ≫ g₂).op z₂.1 := by
    rw [h1, hfac, op_comp, E.map_comp]
    change E.map e.op (E.map m_f.op z₁.1) = E.map (e ≫ g₂).op z₂.1
    rw [hz₂, sset_map_comp_apply_s45b]; rfl
  have heq_r : r = r₂ := E.unique_nonDegenerate_dim x f y hy (e ≫ g₂) z₂ hx2
  have hr₂_le_c : r₂ ≤ c := by simpa using SimplexCategory.le_of_epi g₂
  have hr₁_le_r₀ : r₁ ≤ r₀ := by simpa using SimplexCategory.le_of_epi g₁
  omega

private abbrev DeltaOneLiftAt {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) (d : ℕ) :=
  { L : (deltaOneSkE q d : SSet.{u}) ⟶ E //
    L ≫ q = (deltaOneSkE q d).ι ≫ pushforwardProjDeltaOne q ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      L.app U ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        Or.inl (fun _ ↦ rfl)⟩ = x) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (ε : (Δ[1] : SSet.{u}).obj U)
      (hx1 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom t = 1),
      L.app U ⟨(x, ε), Or.inr (Or.inl hx1)⟩ = x) }

private lemma exists_coCartesian_pushforward_homotopy_deltaOne
    {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[1] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u) :
    ∃ H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E,
      H ≫ q = pushforwardProjDeltaOne q ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
        H.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = x) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
        (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom t = 1) →
        H.app U (x, ε) = x) := by
  classical
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hv0_of_ne1 : ∀ (v : E _⦋0⦌),
      (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 ≠ 1 →
      (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 = 0 := by
    intro v hne
    have hlt : ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0).val < 2 :=
      ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0).isLt
    apply Fin.ext
    have hne' : ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0).val ≠ 1 :=
      fun hv ↦ hne (Fin.ext hv)
    change ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0).val = 0
    omega
  have hcoCart_src : ∀ (v : E _⦋0⦌),
      (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 ≠ 1 →
      q.app (op ⦋0⦌) v = (Δ[1] : SSet.{u}).δ 1 id1 := by
    intro v h
    apply SSet.stdSimplex.ext; intro t
    have ht : t = 0 := Fin.eq_zero t; subst ht
    exact hv0_of_ne1 v h
  let chosenCoCart (v : E _⦋0⦌) : E _⦋1⦌ :=
    if h : (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 = 1 then
      E.σ (0 : Fin 1) v
    else
      Classical.choose (hcoCart id1 v (hcoCart_src v h))
  have hchosen_q : ∀ v : E _⦋0⦌,
      q.app (op ⦋1⦌) (chosenCoCart v) =
        (pushforwardProjDeltaOne q).app (op ⦋1⦌) (E.σ (0 : Fin 1) v, id1) := by
    intro v
    have hnat : q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (q.app (op ⦋0⦌) v) :=
      NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v
    dsimp only [chosenCoCart]
    split_ifs with h
    · apply SSet.stdSimplex.ext; intro t
      change (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v))).toOrderHom t =
        max ((SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v))).toOrderHom t) t
      rw [hnat]
      have hσ0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom t = 0 := Fin.eq_zero _
      change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t) =
        max ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t)) t
      rw [hσ0, h]; exact (max_eq_left (Fin.le_last t)).symm
    · have hspec := (Classical.choose_spec (hcoCart id1 v (hcoCart_src v h))).1
      rw [hspec]
      apply SSet.stdSimplex.ext; intro t
      change t = max ((SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) v))).toOrderHom t) t
      rw [hnat]
      have hσ0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom t = 0 := Fin.eq_zero _
      change t = max ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom t)) t
      rw [hσ0, hv0_of_ne1 v h]; exact (max_eq_right (Fin.zero_le t)).symm
  have hchosen_src : ∀ v : E _⦋0⦌, E.δ 1 (chosenCoCart v) = v := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with h
    · exact (SSet.Edge.id v).src_eq
    · exact (Classical.choose_spec (hcoCart id1 v (hcoCart_src v h))).2.1
  have hchosen_deg : ∀ v : E _⦋0⦌,
      (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 = 1 →
      chosenCoCart v = E.σ (0 : Fin 1) v := by
    intro v hv; dsimp only [chosenCoCart]; simp [hv]
  have hchosen_coCart : ∀ v : E _⦋0⦌, IsCoCartesianEdge q (chosenCoCart v) := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with h
    · exact isCoCartesianEdge_degenerate_over_stdSimplex_s45b q v
    · exact (Classical.choose_spec (hcoCart id1 v (hcoCart_src v h))).2.2
  let vOf {U : SimplexCategoryᵒᵖ} (x : E.obj U) : E _⦋0⦌ :=
    E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x
  have hsk1_eq : ∀ {U : SimplexCategoryᵒᵖ} {x : E.obj U}
      {r : ℕ} (hr : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌) (hy : x = E.map f.op y),
      x = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf x) := by
    intro U x r hr f y hy
    obtain rfl : r = 0 := by omega
    have hf : f = SimplexCategory.const U.unop ⦋0⦌ 0 := by ext t; exact congrArg Fin.val (Fin.eq_zero _)
    subst hf
    have hv : vOf x = y := by
      dsimp only [vOf]; rw [hy, sset_map_comp_apply_s45b]
      have hcomp : SimplexCategory.const ⦋0⦌ U.unop 0 ≫ SimplexCategory.const U.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero t).symm)
      change E.map (SimplexCategory.const ⦋0⦌ U.unop 0 ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op y = y
      rw [hcomp]; simp
    rw [hv]; exact hy
  let L1Map : (deltaOneSkE q 1 : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if _ : (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0) ∨
               (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t = 1) then
          p.1.1
        else
          E.map (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart (vOf p.1.1))
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        have hhelper : ∀ (h01 : (∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0) ∨
            (∀ t, (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t = 1))
            (h01' : ¬ ((∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0) ∨
            (∀ t, (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t = 1))), False := by
          intro h01 h01'; apply h01'
          rcases h01 with h0 | h1
          · exact Or.inl fun t ↦ h0 (φ.unop.toOrderHom t)
          · refine Or.inr fun t ↦ ?_
            rw [NatTrans.naturality_apply q φ p.1.1]; exact h1 (φ.unop.toOrderHom t)
        change (if _ : (∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0) ∨
                (∀ t, (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t = 1) then E.map φ p.1.1 else
            E.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).op (chosenCoCart (vOf (E.map φ p.1.1)))) =
          E.map φ (if _ : (∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0) ∨
                (∀ t, (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t = 1) then p.1.1 else
            E.map (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart (vOf p.1.1)))
        by_cases hU : (∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0) ∨
            (∀ t, (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t = 1)
        · by_cases hV : (∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0) ∨
              (∀ t, (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t = 1)
          · simp only [hV, hU, ↓reduceDIte]
          · exfalso; exact hhelper hU hV
        · have hconst : p.1.1 = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1) := by
            rcases p.2 with h0 | h1 | ⟨r, hr, f, y, hy⟩
            · exact absurd (Or.inl h0) hU
            · exact absurd (Or.inr h1) hU
            · exact hsk1_eq hr f y hy
          by_cases hV : (∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0) ∨
              (∀ t, (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t = 1)
          · simp only [hV, hU, ↓reduceDIte]
            rw [sset_map_comp_apply_s45b]
            rcases hV with hV0 | hV1
            · have hfac : φ.unop ≫ SSet.stdSimplex.objEquiv p.1.2 =
                  SimplexCategory.const V.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
                ext t; exact congrArg Fin.val (hV0 t)
              change E.map φ p.1.1 = E.map (φ.unop ≫ SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart (vOf p.1.1))
              rw [hfac, op_comp, E.map_comp]
              change E.map φ p.1.1 = E.map (SimplexCategory.const V.unop ⦋0⦌ 0).op (E.δ 1 (chosenCoCart (vOf p.1.1)))
              rw [hchosen_src]
              conv_lhs => rw [hconst]
              rw [sset_map_comp_apply_s45b]
              have hc : φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0 = SimplexCategory.const V.unop ⦋0⦌ 0 := by
                ext t; exact congrArg Fin.val (Fin.eq_zero _)
              change E.map (φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1) = _
              rw [hc]
            · have hqv : (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (vOf p.1.1))).toOrderHom 0 = 1 := by
                have h0 := hV1 0
                rw [hconst, sset_map_comp_apply_s45b] at h0
                have hc : φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0 = SimplexCategory.const V.unop ⦋0⦌ 0 := by
                  ext t; exact congrArg Fin.val (Fin.eq_zero _)
                change (SSet.stdSimplex.objEquiv (q.app V (E.map (φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1)))).toOrderHom 0 = 1 at h0
                rw [hc, NatTrans.naturality_apply q (SimplexCategory.const V.unop ⦋0⦌ 0).op (vOf p.1.1)] at h0
                exact h0
              rw [hchosen_deg _ hqv]
              change E.map φ p.1.1 = E.map (φ.unop ≫ SSet.stdSimplex.objEquiv p.1.2).op (E.map (SimplexCategory.σ (0 : Fin 1)).op (vOf p.1.1))
              rw [sset_map_comp_apply_s45b]
              conv_lhs => rw [hconst]
              rw [sset_map_comp_apply_s45b]
              have hc : φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0 =
                  (φ.unop ≫ SSet.stdSimplex.objEquiv p.1.2) ≫ SimplexCategory.σ (0 : Fin 1) := by
                ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
              change E.map (φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1) =
                E.map ((φ.unop ≫ SSet.stdSimplex.objEquiv p.1.2) ≫ SimplexCategory.σ (0 : Fin 1)).op (vOf p.1.1)
              rw [hc]
          · simp only [hV, hU, ↓reduceDIte]
            have hv_eq : vOf (E.map φ p.1.1) = vOf p.1.1 := by
              dsimp only [vOf]
              conv_lhs => rw [hconst]
              rw [sset_map_comp_apply_s45b, sset_map_comp_apply_s45b]
              have hc : SimplexCategory.const ⦋0⦌ V.unop 0 ≫ φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
                ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero t).symm)
              change E.map (SimplexCategory.const ⦋0⦌ V.unop 0 ≫ φ.unop ≫ SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1) = _
              rw [hc, op_id, E.map_id]; rfl
            rw [hv_eq, sset_map_comp_apply_s45b]; rfl }
  have hL1_q : L1Map ≫ q = (deltaOneSkE q 1).ι ≫ pushforwardProjDeltaOne q := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change q.app U (if _ : _ then p.1.1 else _) = (pushforwardProjDeltaOne q).app U p.1
    split_ifs with h01
    · rcases h01 with h0 | h1
      · apply SSet.stdSimplex.ext; intro t
        change (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t =
          max ((SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t)
              ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)
        rw [h0 t]; exact (max_eq_left (Fin.zero_le _)).symm
      · apply SSet.stdSimplex.ext; intro t
        change (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t =
          max ((SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t)
              ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)
        rw [h1 t]; exact (max_eq_left (Fin.le_last _)).symm
    · have hconst : p.1.1 = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1) := by
        rcases p.2 with h0 | h1 | ⟨r, hr, f, y, hy⟩
        · exact absurd (Or.inl h0) h01
        · exact absurd (Or.inr h1) h01
        · exact hsk1_eq hr f y hy
      rw [NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart (vOf p.1.1)),
          hchosen_q]
      apply SSet.stdSimplex.ext; intro t
      have hnat1 : q.app (op ⦋1⦌) (E.σ (0 : Fin 1) (vOf p.1.1)) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (q.app (op ⦋0⦌) (vOf p.1.1)) :=
        NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op (vOf p.1.1)
      have hnatU : q.app U p.1.1 =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (q.app (op ⦋0⦌) (vOf p.1.1)) := by
        conv_lhs => rw [hconst]
        exact NatTrans.naturality_apply q (SimplexCategory.const U.unop ⦋0⦌ 0).op (vOf p.1.1)
      change max ((SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) (vOf p.1.1)))).toOrderHom
                  ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t))
                 ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t) =
             max ((SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t)
                 ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)
      rw [hnat1, hnatU]
      have hσ0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t) = 0 :=
        Fin.eq_zero _
      change max ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (vOf p.1.1))).toOrderHom
                  ((SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)))
                 ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t) =
             max ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (vOf p.1.1))).toOrderHom 0)
                 ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t)
      rw [hσ0]
  let L1 : DeltaOneLiftAt q 1 := ⟨L1Map, hL1_q,
    fun {U} x ↦ by
      change (if _ : _ then x else _) = x
      dsimp only
      have h0 : ∀ t : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.const U.unop ⦋1⦌ 0))).toOrderHom t = 0 := fun _ ↦ rfl
      rw [dite_eq_left_of_eq_true (eq_true (Or.inl h0))],
    fun {U} x ε hx1 ↦ by
      change (if _ : _ then x else _) = x
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true (Or.inr hx1))]⟩
  have hL1_coCart : ∀ v : E _⦋0⦌,
      L1.1.app (op ⦋1⦌)
        ⟨(E.σ (0 : Fin 1) v, id1),
         Or.inr (Or.inr ⟨0, Nat.zero_lt_one, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
        chosenCoCart v := by
    intro v
    dsimp only [L1, L1Map]
    change (if _ : _ then E.σ (0 : Fin 1) v else _) = chosenCoCart v
    split_ifs with h01
    · rcases h01 with h0 | h1
      · have h10 : (1 : Fin 2) = 0 := h0 1
        exact absurd h10 (by decide)
      · have hv1 : (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) v)).toOrderHom 0 = 1 := by
          have h : (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op v))).toOrderHom 0 = 1 := h1 0
          rw [NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op v] at h
          exact h
        exact (hchosen_deg v hv1).symm
    · have hv_eq : vOf (E.σ (0 : Fin 1) v) = v := by
        dsimp only [vOf]
        change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.map (SimplexCategory.σ (0 : Fin 1)).op v) = v
        rw [sset_map_comp_apply_s45b]
        have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero t).symm)
        change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1)).op v = v
        rw [hc]; simp
      rw [hv_eq]
      change E.map (𝟙 ⦋1⦌).op (chosenCoCart v) = chosenCoCart v
      simp
  have extendStep : ∀ (d : ℕ) (hd : 1 ≤ d), ∀ (ih : DeltaOneLiftAt q d),
      (∀ v : E _⦋0⦌,
        ih.1.app (op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, id1),
           Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
          chosenCoCart v) →
      ∃ ih' : DeltaOneLiftAt q (d + 1),
        ∀ {U : SimplexCategoryᵒᵖ} (p : (deltaOneSkE q d).obj U),
          ih'.1.app U ⟨p.1, deltaOneSkE_mono q d U p.2⟩ = ih.1.app U p := by
    intro d hd ih hih_co
    obtain ⟨Ld, hLd_q, hLd_0, hLd_1⟩ := ih
    let σy : E.nonDegenerate d → ((Δ[d] : SSet.{u}) ⟶ E) := fun y ↦ SSet.yonedaEquiv.symm y.1
    have hbase_mem : ∀ (y : E.nonDegenerate d) {U : SimplexCategoryᵒᵖ}
        (s : (prismBaseSub_s45b.{u} d).obj U),
        ((σy y).app U s.1.1, s.1.2) ∈ (deltaOneSkE q d).obj U := by
      intro y U s
      rcases s.2 with h0 | hb
      · exact Or.inl h0
      · refine Or.inr (Or.inr ?_)
        obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1.1).1 hb
        obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ :=
          simplex_epi_factor_s45b (SSet.stdSimplex.objEquiv s.1.1)
        have hne_epi : ¬ Epi (SSet.stdSimplex.objEquiv s.1.1) := by
          rw [SimplexCategory.epi_iff_surjective]
          intro hsurj; obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
        have hc_lt : c < d := hlt hne_epi
        refine ⟨c, hc_lt, e, E.map m_f.op y.1, ?_⟩
        change E.map (SSet.stdSimplex.objEquiv s.1.1).op y.1 = E.map e.op (E.map m_f.op y.1)
        rw [hfac, sset_map_comp_apply_s45b]; rfl
    let baseMap (y : E.nonDegenerate d) :
        (prismBaseSub_s45b.{u} d : SSet.{u}) ⟶ (deltaOneSkE q d : SSet.{u}) :=
      (deltaOneSkE q d).lift ((prismBaseSub_s45b.{u} d).ι ≫ (σy y ▷ (Δ[1] : SSet.{u}))) (by
        rintro U _ ⟨s, rfl⟩; exact hbase_mem y s)
    let liftY : ∀ y : E.nonDegenerate d,
        { l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E //
          (prismBaseSub_s45b.{u} d).ι ≫ l = baseMap y ≫ Ld ∧
          l ≫ q = (σy y ▷ (Δ[1] : SSet.{u})) ≫ pushforwardProjDeltaOne q } := fun y ↦ by
      let uY : (prismBaseSub_s45b.{u} d : SSet.{u}) ⟶ E := baseMap y ≫ Ld
      let vY : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
        (σy y ▷ (Δ[1] : SSet.{u})) ≫ pushforwardProjDeltaOne q
      have hcommY : uY ≫ q = (prismBaseSub_s45b.{u} d).ι ≫ vY := by
        dsimp only [uY, vY]; rw [Category.assoc, hLd_q, ← Category.assoc]; rfl
      have hcoY : IsCoCartesianEdge q
          (uY.app (op ⦋1⦌)
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0), id1),
              Or.inr (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨⟨1, by omega⟩, ?_⟩
                rintro ⟨t, ht⟩
                have : (0 : ℕ) = 1 := congrArg Fin.val ht
                omega)⟩) := by
        let v0 : E _⦋0⦌ := E.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
        have hσ0 : (σy y).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) =
            E.σ (0 : Fin 1) v0 := by
          change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            E.map (SimplexCategory.σ (0 : Fin 1)).op (E.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1)
          rw [sset_map_comp_apply_s45b]
          have hc : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 =
              SimplexCategory.const ⦋1⦌ ⦋d⦌ 0 := by ext t; fin_cases t <;> rfl
          change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
            E.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
          rw [hc]
        have hu_eq : uY.app (op ⦋1⦌)
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0), id1),
              Or.inr (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨⟨1, by omega⟩, ?_⟩
                rintro ⟨t, ht⟩
                have : (0 : ℕ) = 1 := congrArg Fin.val ht
                omega)⟩ = chosenCoCart v0 := by
          rw [← hih_co v0]
          dsimp only [uY]
          change Ld.app (op ⦋1⦌) _ = Ld.app (op ⦋1⦌) _
          congr 1; apply Subtype.ext; exact Prod.ext hσ0 rfl
        rw [hu_eq]
        exact hchosen_coCart v0
      have hex := prismLift_of_coCartesian_s45b hd q uY vY hcommY hcoY
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    have hmem_d_of_not_sk : ∀ {U : SimplexCategoryᵒᵖ} (p : (deltaOneSkE q (d + 1)).obj U),
        p.1 ∉ (deltaOneSkE q d).obj U →
        ∀ {r : ℕ} (f : U.unop ⟶ ⦋r⦌) [Epi f] (y : E.nonDegenerate r),
          p.1.1 = E.map f.op y.1 → r = d := by
      intro U p hnot r f hf y hy
      rcases p.2 with h0 | h1 | ⟨r0, hr0, f0, y0, hy0⟩
      · exact absurd (Or.inl h0) hnot
      · exact absurd (Or.inr (Or.inl h1)) hnot
      · have hlt_d1 : r < d + 1 := deltaOne_nondeg_lt p.1.1 ⟨r0, hr0, f0, y0, hy0⟩ f y hy
        have hge_d : d ≤ r := by
          by_contra hlt; push Not at hlt
          exact hnot (Or.inr (Or.inr ⟨r, hlt, f, y.1, hy⟩))
        omega
    let pickD {U : SimplexCategoryᵒᵖ} (p : (deltaOneSkE q (d + 1)).obj U)
        (h : p.1 ∉ (deltaOneSkE q d).obj U) :
        { pair : (U.unop ⟶ ⦋d⦌) × E.nonDegenerate d //
          Epi pair.1 ∧ p.1.1 = E.map pair.1.op pair.2.1 } := by
      have ex : ∃ (f : U.unop ⟶ ⦋d⦌) (y : E.nonDegenerate d),
          Epi f ∧ p.1.1 = E.map f.op y.1 := by
        obtain ⟨r, f, hf, y, hy⟩ := E.exists_nonDegenerate p.1.1
        obtain rfl : r = d := hmem_d_of_not_sk p h f y hy
        exact ⟨f, y, hf, hy⟩
      exact ⟨(ex.choose, ex.choose_spec.choose), ex.choose_spec.choose_spec⟩
    let Lnext : (deltaOneSkE q (d + 1) : SSet.{u}) ⟶ E :=
      { app := fun U ↦ TypeCat.ofHom fun p ↦
          if h : p.1 ∈ (deltaOneSkE q d).obj U then
            Ld.app U ⟨p.1, h⟩
          else
            let pk := pickD p h
            (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2)
        naturality := fun U V φ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          change (if h : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (deltaOneSkE q d).obj V then
              Ld.app V ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p.1, h⟩
            else
              let pk := pickD ((deltaOneSkE q (d + 1) : SSet.{u}).map φ p) h
              (liftY pk.1.2).1.app V (SSet.stdSimplex.objEquiv.symm pk.1.1, (Δ[1] : SSet.{u}).map φ p.1.2)) =
            E.map φ (if h : p.1 ∈ (deltaOneSkE q d).obj U then
              Ld.app U ⟨p.1, h⟩
            else
              let pk := pickD p h
              (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2))
          by_cases hp : p.1 ∈ (deltaOneSkE q d).obj U
          · have hp' : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (deltaOneSkE q d).obj V :=
              (deltaOneSkE q d).map φ hp
            simp only [hp', hp, ↓reduceDIte]
            exact NatTrans.naturality_apply Ld φ ⟨p.1, hp⟩
          · simp only [hp, ↓reduceDIte]
            set pk := pickD p hp
            let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
            let y' : E.nonDegenerate d := pk.1.2
            have hy' : p.1.1 = E.map f'.op y'.1 := pk.2.2
            have hnat_l : E.map φ ((liftY y').1.app U (SSet.stdSimplex.objEquiv.symm f', p.1.2)) =
                (liftY y').1.app V
                  (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2) :=
              (NatTrans.naturality_apply (liftY y').1 φ
                ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
                  ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)).symm
            rw [hnat_l]
            by_cases hp' : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (deltaOneSkE q d).obj V
            · simp only [hp', ↓reduceDIte]
              have hbase : (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'),
                  (Δ[1] : SSet.{u}).map φ p.1.2) ∈ (prismBaseSub_s45b.{u} d).obj V := by
                rcases hp' with h0 | h1 | ⟨r0, hr0, f0, y0, hy0⟩
                · exact Or.inl h0
                · by_cases hepi : Epi (φ.unop ≫ f')
                  · exfalso; apply hp; refine Or.inr (Or.inl fun s ↦ ?_)
                    have hsurj := SimplexCategory.epi_iff_surjective.1 hepi
                    obtain ⟨t, ht⟩ := hsurj (f'.toOrderHom s)
                    have h1t := h1 t
                    change (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t = 1 at h1t
                    rw [hy', sset_map_comp_apply_s45b] at h1t
                    change (SSet.stdSimplex.objEquiv (q.app V (E.map (φ.unop ≫ f').op y'.1))).toOrderHom t = 1 at h1t
                    rw [NatTrans.naturality_apply q (φ.unop ≫ f').op y'.1] at h1t
                    change (SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y'.1)).toOrderHom ((φ.unop ≫ f').toOrderHom t) = 1 at h1t
                    rw [ht] at h1t
                    rw [hy', NatTrans.naturality_apply q f'.op y'.1]
                    exact h1t
                  · refine Or.inr ?_
                    rw [SSet.mem_boundary_iff_notMem_range]
                    rw [SimplexCategory.epi_iff_surjective] at hepi
                    unfold Function.Surjective at hepi
                    push Not at hepi
                    obtain ⟨j, hj⟩ := hepi
                    exact ⟨j, fun ⟨t, ht⟩ ↦ hj t ht⟩
                · refine Or.inr ?_
                  rw [SSet.mem_boundary_iff_notMem_range]
                  by_contra hall; push Not at hall
                  have hepi : Epi (φ.unop ≫ f') := SimplexCategory.epi_iff_surjective.2 hall
                  have hlt := deltaOne_nondeg_lt (E.map φ p.1.1) ⟨r0, hr0, f0, y0, hy0⟩ (φ.unop ≫ f') y'
                    (by rw [hy', sset_map_comp_apply_s45b]; rfl)
                  omega
              have hbase_eq := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.1 V)
                ⟨(SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2), hbase⟩
              refine Eq.trans ?_ hbase_eq.symm
              change Ld.app V _ = Ld.app V _
              congr 1; apply Subtype.ext; apply Prod.ext
              · change E.map φ p.1.1 = E.map (φ.unop ≫ f').op y'.1
                rw [hy', sset_map_comp_apply_s45b]; rfl
              · rfl
            · simp only [hp', ↓reduceDIte]
              set pk2 := pickD ((deltaOneSkE q (d + 1) : SSet.{u}).map φ p) hp'
              let f2' : V.unop ⟶ ⦋d⦌ := pk2.1.1
              let y2' : E.nonDegenerate d := pk2.1.2
              have : Epi f2' := pk2.2.1
              have hy2' : E.map φ p.1.1 = E.map f2'.op y2'.1 := pk2.2.2
              have hepi_φf : Epi (φ.unop ≫ f') := by
                by_contra hne
                obtain ⟨c, hc_le, e, he_epi, m_f, hfac, hlt⟩ := simplex_epi_factor_s45b (φ.unop ≫ f')
                have hc_lt : c < d := hlt hne
                exact hp' (Or.inr (Or.inr ⟨c, hc_lt, e, E.map m_f.op y'.1, by
                  change E.map φ p.1.1 = _
                  rw [hy', sset_map_comp_apply_s45b]; change E.map (φ.unop ≫ f').op y'.1 = _
                  rw [hfac, sset_map_comp_apply_s45b]; rfl⟩))
              have hy_eq : y2' = y' :=
                E.unique_nonDegenerate_simplex (E.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                  (by rw [hy', sset_map_comp_apply_s45b]; rfl)
              have hf_eq : f2' = φ.unop ≫ f' :=
                E.unique_nonDegenerate_map (E.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                  (by rw [hy', sset_map_comp_apply_s45b]; rfl)
              change (liftY y2').1.app V (SSet.stdSimplex.objEquiv.symm f2', _) = _
              rw [hy_eq, hf_eq] }
    refine ⟨⟨Lnext, ?_, ?_, ?_⟩, ?_⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change q.app U (if h : p.1 ∈ (deltaOneSkE q d).obj U then Ld.app U ⟨p.1, h⟩ else
        let pk := pickD p h; (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2)) =
        (pushforwardProjDeltaOne q).app U p.1
      by_cases hp : p.1 ∈ (deltaOneSkE q d).obj U
      · simp only [hp, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hLd_q U) ⟨p.1, hp⟩
      · simp only [hp, ↓reduceDIte]
        set pk := pickD p hp
        let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
        let y' : E.nonDegenerate d := pk.1.2
        have hy' : p.1.1 = E.map f'.op y'.1 := pk.2.2
        have hq_y := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.2 U)
          ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
            ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
        change ((liftY y').1 ≫ q).app U (SSet.stdSimplex.objEquiv.symm f', p.1.2) = _
        rw [hq_y]
        have hσ : (σy y').app U (SSet.stdSimplex.objEquiv.symm f') = p.1.1 := by
          change E.map f'.op y'.1 = p.1.1; exact hy'.symm
        change (pushforwardProjDeltaOne q).app U ((σy y').app U (SSet.stdSimplex.objEquiv.symm f'), p.1.2) = _
        rw [hσ]; rfl
    · intro U x
      change (if h : _ then _ else _) = x
      have h0 : (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) ∈
          (deltaOneSkE q d).obj U := Or.inl (fun _ ↦ rfl)
      simp only [h0, ↓reduceDIte]
      exact hLd_0 x
    · intro U x ε hx1
      change (if h : _ then _ else _) = x
      have h1 : (x, ε) ∈ (deltaOneSkE q d).obj U := Or.inr (Or.inl hx1)
      simp only [h1, ↓reduceDIte]
      exact hLd_1 x ε hx1
    · intro U p
      change (if h : _ then _ else _) = Ld.app U p
      have hp : p.1 ∈ (deltaOneSkE q d).obj U := p.2
      simp only [hp, ↓reduceDIte]
  let tower : ∀ d : ℕ,
      { L : DeltaOneLiftAt q (d + 1) //
        ∀ (v : E _⦋0⦌),
          L.1.app (op ⦋1⦌)
            ⟨(E.σ (0 : Fin 1) v, id1),
             Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
            chosenCoCart v } :=
    Nat.rec ⟨L1, hL1_coCart⟩ fun d prev ↦
      let ex := extendStep (d + 1) (Nat.succ_pos d) prev.1 prev.2
      ⟨Classical.choose ex, fun v ↦ by
        have h := Classical.choose_spec ex (U := op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, id1),
           Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩
        exact h.trans (prev.2 v)⟩
  have htower_compat : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {U : SimplexCategoryᵒᵖ}
      (p : (deltaOneSkE q (d₁ + 1)).obj U),
      (tower d₂).1.1.app U
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id
          (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ =
        (tower d₁).1.1.app U p := by
    intro d₁ d₂ h
    induction h with
    | refl => intro _ _; rfl
    | @step k hle ih =>
      intro U p
      have h1 := Classical.choose_spec (extendStep (k + 1) (Nat.succ_pos k) (tower k).1 (tower k).2)
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_of_lt_of_le hr (Nat.add_le_add_right hle 1), f, y, hy⟩))⟩
      exact h1.trans (ih p)
  have hmem_len : ∀ {U : SimplexCategoryᵒᵖ} (p : (E ⊗ (Δ[1] : SSet.{u})).obj U),
      p ∈ (deltaOneSkE q (U.unop.len + 1)).obj U := fun {U} p ↦
    Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)
  let H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        (tower U.unop.len).1.1.app U ⟨p, hmem_len p⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let N := max U.unop.len V.unop.len
        have hU : U.unop.len ≤ N := le_max_left _ _
        have hV : V.unop.len ≤ N := le_max_right _ _
        have h1 : (tower V.unop.len).1.1.app V ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p, hmem_len _⟩ =
            (tower N).1.1.app V ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p,
              (hmem_len _).imp id (fun h' ↦ h'.imp id
                (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ :=
          (htower_compat hV ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p, hmem_len _⟩).symm
        have h2 : (tower U.unop.len).1.1.app U ⟨p, hmem_len p⟩ =
            (tower N).1.1.app U ⟨p,
              (hmem_len p).imp id (fun h' ↦ h'.imp id
                (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ :=
          (htower_compat hU ⟨p, hmem_len p⟩).symm
        change (tower V.unop.len).1.1.app V ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p, hmem_len _⟩ =
          E.map φ ((tower U.unop.len).1.1.app U ⟨p, hmem_len p⟩)
        rw [h1, h2]
        exact NatTrans.naturality_apply (tower N).1.1 φ
          ⟨p, (hmem_len p).imp id (fun h' ↦ h'.imp id
            (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ }
  refine ⟨H, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower U.unop.len).1.2.1 U) ⟨p, hmem_len p⟩
  · intro U x
    exact (tower U.unop.len).1.2.2.1 x
  · intro U x ε hx1
    exact (tower U.unop.len).1.2.2.2 x ε hx1

/-- **CoCartesian fibration over `Δ[1]`**: if `q : E ⟶ Δ[1]` is an inner fibration admitting
`q`-coCartesian lifts for all edges of `Δ[1]`, then the fiber inclusion `E₁ ↪ E` over `1 ∈ Δ[1]`
belongs to `rightAnodyneExtensions` and is therefore an `allEdges`-localization equivalence. -/
theorem coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence
    {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[1] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u) :
    IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) q))
      (allEdges E)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q)
      (fun _ _ ↦ trivial) := by
  obtain ⟨H_swap, hH_q, hH_0, hH_1⟩ := exists_coCartesian_pushforward_homotopy_deltaOne q hcoCart
  let H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := (β_ (Δ[1] : SSet.{u}) E).hom ≫ H_swap
  let E₁ := pullback (SSet.stdSimplex.δ (0 : Fin 2)) q
  let ι : E₁ ⟶ E := pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) q
  have : Mono (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := inferInstance
  have : Mono ι := pullback.snd_of_mono
  let rE : E ⟶ E := CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H
  have hrE_q : rE ≫ q =
      SSet.stdSimplex.isTerminalObj₀.from E ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    have hq := ConcreteCategory.congr_hom (NatTrans.congr_app hH_q U)
      ((x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) :
        (E ⊗ (Δ[1] : SSet.{u})).obj U)
    change (H_swap ≫ q).app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) = _
    rw [hq]
    apply SSet.stdSimplex.ext; intro t
    change max ((SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom t) (1 : Fin 2) =
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E).app U x)).toOrderHom t)
    rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E).app U x)).toOrderHom t)]
    exact max_eq_right (Fin.le_last _)
  let r : E ⟶ E₁ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E) rE hrE_q.symm
  have hι_q1 : ∀ {U : SimplexCategoryᵒᵖ} (y : E₁.obj U) (t : Fin (U.unop.len + 1)),
      (SSet.stdSimplex.objEquiv (q.app U (ι.app U y))).toOrderHom t = 1 := by
    intro U y t
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := SSet.stdSimplex.δ (0 : Fin 2)) (g := q)) U) y
    change (SSet.stdSimplex.objEquiv ((ι ≫ q).app U y)).toOrderHom t = 1
    rw [← hcond]
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv ((pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q).app U y)).toOrderHom t) = 1
    rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv ((pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) q).app U y)).toOrderHom t)]; rfl
  have hr : ι ≫ r = 𝟙 E₁ := by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
      exact hH_1 (ι.app U y) _ (hι_q1 y)
  have h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H = 𝟙 E := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact hH_0 x
  have h1 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ H =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι := by
    have hrι : r ≫ ι = rE := pullback.lift_snd _ _ _
    rw [hrι]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hp1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U p.1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1) := by
      apply SSet.stdSimplex.ext; intro t
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv p.1).toOrderHom t) = 1
      rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv p.1).toOrderHom t)]; rfl
    change H_swap.app U (p.2, (SSet.stdSimplex.δ (0 : Fin 2)).app U p.1) =
      H_swap.app U (p.2, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1))
    rw [hp1]
  have hfix : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₁ ≫ ι := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact hH_1 (ι.app U p.2) p.1 (hι_q1 p.2)
  have hRA : UnderSliceFibrantReplacement.rightAnodyneExtensions ι :=
    rightAnodyneExtensions_of_strongRetraction ι r hr H h0 h1 hfix
  exact isWLocalizationEquivalence_allEdges_of_rightAnodyne ι hRA

private lemma isCoCartesianEdge_op_comp_iso_s45b {E B B' : SSet.{u}} (q : E ⟶ B) (eIso : B.op ≅ B')
    {u : E.op _⦋1⦌} (hu : IsCartesianEdge q (SSet.opObjEquiv u)) :
    IsCoCartesianEdge (SSet.opFunctor.map q ≫ eIso.hom) u := by
  unfold IsCoCartesianEdge
  have hpb : IsPullback (SSet.opFunctor.map (SSet.opFunctor.map q ≫ eIso.hom))
      (SSet.opFunctorCompOpFunctorIso.app E).hom
      (SSet.opFunctor.map eIso.inv ≫ (SSet.opFunctorCompOpFunctorIso.app B).hom) q := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (SSet.opFunctor.map eIso.hom),
        ← Functor.map_comp, eIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality q).symm
  exact IsCartesianEdge.of_pullback hpb hu

private lemma relativeInternalHomPrecompQCatOfMarking_allEdges_comp_s45b {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (Q : SSet.QCat.{u}) :
    relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Z) (f ≫ g)
      (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges Y) (WY := allEdges Z) g
        (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Y) f
        (fun _ _ ↦ trivial) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
  change relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Z) (f ≫ g)
      (fun _ _ ↦ trivial) Q ≫ (relativeInternalHom (allEdges X) Q.obj).ι =
    (relativeInternalHomPrecompOfMarking (WX := allEdges Y) (WY := allEdges Z) g
        (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Y) f
        (fun _ _ ↦ trivial) Q) ≫ (relativeInternalHom (allEdges X) Q.obj).ι
  simp only [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
    relativeInternalHomPrecompOfMarking_comp_ι_assoc, internalHomPrecomp_comp]

private lemma isWLocalizationEquivalence_allEdges_comp_s45b {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial))
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial) := by
  intro Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp_s45b f g Q]
  exact (hg Q).comp (hf Q)

private lemma isWLocalizationEquivalence_allEdges_of_comp_left_s45b {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial))
    (hfg : IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial) := by
  intro Q
  have hcomp := hfg Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp_s45b f g Q] at hcomp
  exact IsBicategoricalEquivalence.of_comp_right (hf Q) hcomp

private lemma isWLocalizationEquivalence_allEdges_of_comp_right_s45b {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : IsWLocalizationEquivalence (allEdges Y) (allEdges Z) g (fun _ _ ↦ trivial))
    (hfg : IsWLocalizationEquivalence (allEdges X) (allEdges Z) (f ≫ g) (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial) := by
  intro Q
  have hcomp := hfg Q
  rw [relativeInternalHomPrecompQCatOfMarking_allEdges_comp_s45b f g Q] at hcomp
  exact IsBicategoricalEquivalence.of_comp_left (hg Q) hcomp

private lemma innerFibration_op_comp_iso_s45b {E B B' : SSet.{u}} (q : E ⟶ B)
    [SSet.InnerFibration q] (eIso : B.op ≅ B') :
    SSet.InnerFibration (SSet.opFunctor.map q ≫ eIso.hom) := by
  rw [SSet.innerFibration_iff]
  intro K L j hj
  cases hj with
  | intro k hk0 hkn =>
  rename_i n
  obtain ⟨k', rfl⟩ : ∃ k' : Fin (n + 3), k'.rev = k := ⟨k.rev, Fin.rev_rev k⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let eD := SSet.stdSimplex.opIso.{u} ⦋n + 2⦌
  let eH := hornOpIso.{u} (n + 2) k'
  have hkRev0 : (0 : Fin (n + 3)) < k' := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last, Fin.val_rev] at hk0 hkn ⊢; omega
  have hkRevN : k' < Fin.last (n + 2) := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last, Fin.val_rev] at hk0 hkn ⊢; omega
  have hlp : HasLiftingProperty (SSet.horn.{u} (n + 2) k').ι q :=
    (SSet.innerFibration_iff q).mp inferInstance _
      (SSet.innerHornInclusions.intro k' hkRev0 hkRevN)
  have hH_hom : eH.hom ≫ (SSet.horn.{u} (n + 2) k'.rev).ι =
      SSet.opFunctor.map (SSet.horn.{u} (n + 2) k').ι ≫ eD.hom :=
    hornOpIso_hom_comp_inclusion.{u} (n + 2) k'
  have hH_inv : (SSet.horn.{u} (n + 2) k'.rev).ι ≫ eD.inv =
      eH.inv ≫ SSet.opFunctor.map (SSet.horn.{u} (n + 2) k').ι := by
    rw [← Category.comp_id (eH.inv ≫ _), ← Iso.hom_inv_id eD, ← Category.assoc,
      Category.assoc eH.inv, ← hH_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let f' : (Λ[n + 2, k'] : SSet.{u}) ⟶ E :=
    SSet.opFunctor.preimage (eH.hom ≫ f)
  let g' : (Δ[n + 2] : SSet.{u}) ⟶ B :=
    SSet.opFunctor.preimage (eD.hom ≫ g ≫ eIso.inv)
  have hf' : SSet.opFunctor.map f' = eH.hom ≫ f := SSet.opFunctor.map_preimage _
  have hg' : SSet.opFunctor.map g' = eD.hom ≫ g ≫ eIso.inv := SSet.opFunctor.map_preimage _
  have hcomm' : f' ≫ q = (SSet.horn.{u} (n + 2) k').ι ≫ g' := by
    apply SSet.opFunctor.map_injective
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, hf', hg']
    have hsq1 : f ≫ SSet.opFunctor.map q = (SSet.horn.{u} (n + 2) k'.rev).ι ≫ g ≫ eIso.inv := by
      calc f ≫ SSet.opFunctor.map q
          = (f ≫ SSet.opFunctor.map q ≫ eIso.hom) ≫ eIso.inv := by simp
        _ = ((SSet.horn.{u} (n + 2) k'.rev).ι ≫ g) ≫ eIso.inv := by rw [sq.w]
        _ = (SSet.horn.{u} (n + 2) k'.rev).ι ≫ g ≫ eIso.inv := by rw [Category.assoc]
    rw [Category.assoc, hsq1, ← Category.assoc, hH_hom, Category.assoc]
  have hsq' : CommSq f' (SSet.horn.{u} (n + 2) k').ι q g' := ⟨hcomm'⟩
  have : hsq'.HasLift := hlp.sq_hasLift hsq'
  let l : (Δ[n + 2] : SSet.{u}) ⟶ E.op := eD.inv ≫ SSet.opFunctor.map hsq'.lift
  refine ⟨⟨{
    l := l
    fac_left := by
      dsimp only [l]
      rw [← Category.assoc, hH_inv, Category.assoc,
          ← SSet.opFunctor.map_comp, hsq'.fac_left, hf', ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
    fac_right := by
      dsimp only [l]
      rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map hsq'.lift),
          ← SSet.opFunctor.map_comp, hsq'.fac_right, hg', Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  }⟩⟩

/-- **Cartesian fibration over `Δ[1]`** (exact dual of
`coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence` via `SSet.opFunctor`):
if `q : E ⟶ Δ[1]` is an inner fibration admitting `q`-Cartesian lifts for all edges of `Δ[1]`,
then the fiber inclusion `E₀ ↪ E` over `0 ∈ Δ[1]` is an `allEdges`-localization equivalence. -/
theorem cartesianFibration_over_deltaOne_fiberZero_isWLocalizationEquivalence
    {E : SSet.{u}} (q : E ⟶ (Δ[1] : SSet.{u})) [SSet.InnerFibration q]
    (hCart : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (y : E _⦋0⦌),
      q.app (op ⦋0⦌) y = (Δ[1] : SSet.{u}).δ 0 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge q u) :
    IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) q))
      (allEdges E)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q)
      (fun _ _ ↦ trivial) := by
  let qOp : E.op ⟶ (Δ[1] : SSet.{u}) := SSet.opFunctor.map q ≫ stdSimplex1OpIso.{u}.inv
  have : SSet.InnerFibration qOp := innerFibration_op_comp_iso_s45b q stdSimplex1OpIso.{u}.symm
  have hcoCartOp : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (x : E.op _⦋0⦌),
      qOp.app (op ⦋0⦌) x = (Δ[1] : SSet.{u}).δ 1 e →
      ∃ u : E.op _⦋1⦌, qOp.app (op ⦋1⦌) u = e ∧ E.op.δ 1 u = x ∧ IsCoCartesianEdge qOp u := by
    intro e x hx
    let e' : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.opObjEquiv (stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌) e)
    let y : E _⦋0⦌ := SSet.opObjEquiv x
    have hy : q.app (op ⦋0⦌) y = (Δ[1] : SSet.{u}).δ 0 e' := by
      have h1 : stdSimplex1OpIso.{u}.hom.app (op ⦋0⦌) (qOp.app (op ⦋0⦌) x) =
          (SSet.opFunctor.map q).app (op ⦋0⦌) x := by
        dsimp only [qOp]
        change (SSet.opFunctor.map q ≫ stdSimplex1OpIso.{u}.inv ≫ stdSimplex1OpIso.{u}.hom).app (op ⦋0⦌) x = _
        rw [Iso.inv_hom_id, Category.comp_id]
      have h2 : stdSimplex1OpIso.{u}.hom.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 e) =
          (Δ[1] : SSet.{u}).op.δ 1 (stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌) e) := by
        apply SSet.opObjEquiv.injective
        apply SSet.stdSimplex.objEquiv.injective
        exact SimplexCategory.rev.map_comp (SimplexCategory.δ (1 : Fin 2)) (SSet.stdSimplex.objEquiv e)
      have h3 : (SSet.opFunctor.map q).app (op ⦋0⦌) x =
          (Δ[1] : SSet.{u}).op.δ 1 (stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌) e) := by
        rw [← h1, hx, h2]
      have hδop : SSet.opObjEquiv ((Δ[1] : SSet.{u}).op.δ 1 (stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌) e)) =
          (Δ[1] : SSet.{u}).δ 0 e' := by
        change (Δ[1] : SSet.{u}).map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op e' =
          (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e'
        have hd : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
          ext t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
        rw [hd]; rfl
      exact (congrArg SSet.opObjEquiv h3).trans hδop
    obtain ⟨uE, huE_q, huE_d0, huE_cart⟩ := hCart e' y hy
    let u : E.op _⦋1⦌ := SSet.opObjEquiv.symm uE
    have hu_cart : IsCartesianEdge q (SSet.opObjEquiv u) := by
      dsimp only [u]; rw [Equiv.apply_symm_apply]; exact huE_cart
    refine ⟨u, ?_, ?_, isCoCartesianEdge_op_comp_iso_s45b q stdSimplex1OpIso.{u}.symm hu_cart⟩
    · apply (ConcreteCategory.bijective_of_isIso (stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌))).1
      have h1 : stdSimplex1OpIso.{u}.hom.app (op ⦋1⦌) (qOp.app (op ⦋1⦌) u) =
          (SSet.opFunctor.map q).app (op ⦋1⦌) u := by
        dsimp only [qOp]
        change (SSet.opFunctor.map q ≫ stdSimplex1OpIso.{u}.inv ≫ stdSimplex1OpIso.{u}.hom).app (op ⦋1⦌) u = _
        rw [Iso.inv_hom_id, Category.comp_id]
      rw [h1]
      apply SSet.opObjEquiv.injective
      change q.app (op ⦋1⦌) uE = e'
      exact huE_q
    · apply SSet.opObjEquiv.injective
      change E.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op uE = y
      have hd : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
        ext t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
      rw [hd]; exact huE_d0
  have hi₁Op := coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence qOp hcoCartOp
  have hδ0_iso : SSet.stdSimplex.δ (0 : Fin 2) ≫ stdSimplex1OpIso.{u}.hom =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  have hδ0' : SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex1OpIso.{u}.inv =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    rw [← Category.comp_id ((SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ _),
      ← Iso.hom_inv_id stdSimplex1OpIso.{u}, ← Category.assoc,
      Category.assoc (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom, hδ0_iso,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hpbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) q) ≫
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
      (SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q))
      (SSet.stdSimplex.δ (0 : Fin 2)) qOp := by
    have h1 := (IsPullback.of_hasPullback (SSet.stdSimplex.δ (1 : Fin 2)) q).map SSet.opFunctor.{u}
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ h1.lift (s.fst ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv) s.snd (by
        rw [Category.assoc, ← hδ0_iso, ← Category.assoc, s.condition]
        dsimp only [qOp]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
      (fun s ↦ by rw [← Category.assoc, h1.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun s ↦ h1.lift_snd _ _ _)
      (fun s m h1m h2m ↦ by
        apply h1.hom_ext
        · rw [h1.lift_fst, ← h1m, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · rw [h1.lift_snd]; exact h2m)⟩⟩
    rw [Category.assoc, ← hδ0', ← Category.assoc, ← SSet.opFunctor.map_comp,
      pullback.condition, SSet.opFunctor.map_comp, Category.assoc]
  let ePb : SSet.opFunctor.obj (pullback (SSet.stdSimplex.δ (1 : Fin 2)) q) ≅
      pullback (SSet.stdSimplex.δ (0 : Fin 2)) qOp := hpbOp.isoPullback
  have hop : IsWLocalizationEquivalence
      (allEdges (SSet.opFunctor.obj (pullback (SSet.stdSimplex.δ (1 : Fin 2)) q)))
      (allEdges (SSet.opFunctor.obj E))
      (SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q))
      (fun _ _ ↦ trivial) := by
    have hcomp : ePb.hom ≫ pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qOp =
        SSet.opFunctor.map (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) q) :=
      hpbOp.isoPullback_hom_snd
    rw [← hcomp]
    exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso ePb) hi₁Op
  exact DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_op hop

end PushforwardHomotopyOverDeltaOne

section LocallyConstantFibrantReplacement

private lemma kanComplex_stdSimplex0_s45b : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma kanComplex_of_rightFibration_over_deltaZero_s45b
    {X : SSet.{u}} (p : X ⟶ (Δ[0] : SSet.{u})) [RightFibration p] :
    SSet.KanComplex X := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_s45b
  have hLF : LeftFibration (SSet.opFunctor.map p ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom) := by
    have : LeftFibration (SSet.opFunctor.map p) := leftFibration_op_of_rightFibration p
    have : LeftFibration (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom := leftFibration_of_isIso _
    exact leftFibration_comp _ _
  have hKanOp : SSet.KanComplex X.op :=
    kanComplex_of_leftFibration (SSet.opFunctor.map p ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
  apply (HomotopicalAlgebra.isFibrant_iff X).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from X)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L j hj
  rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  rcases hj with ⟨n, hj⟩
  cases hj with
  | mk i =>
  refine ⟨fun {σ g} _ ↦ ?_⟩
  let eD := SSet.stdSimplex.opIso.{u} ⦋n + 1⦌
  let eH := hornOpIso.{u} (n + 1) i
  let σOp : (Λ[n + 1, i.rev] : SSet.{u}) ⟶ X.op :=
    eH.inv ≫ SSet.opFunctor.map σ
  obtain ⟨τOp, hτOp⟩ := SSet.KanComplex.hornFilling (S := X.op) σOp
  let τ : (Δ[n + 1] : SSet.{u}) ⟶ X :=
    SSet.opFunctor.preimage (eD.hom ≫ τOp)
  refine ⟨⟨{
    l := τ
    fac_left := by
      apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_preimage]
      have hcomm : SSet.opFunctor.map (SSet.horn.{u} (n + 1) i).ι ≫ eD.hom =
          eH.hom ≫ (SSet.horn.{u} (n + 1) i.rev).ι :=
        (hornOpIso_hom_comp_inclusion.{u} (n + 1) i).symm
      rw [← Category.assoc, hcomm, Category.assoc, ← hτOp]
      dsimp only [σOp]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩

private lemma isCartesianEdge_degenerate_over_stdSimplex_s45b
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (y : E' _⦋0⦌) :
    IsCartesianEdge q (E'.σ (0 : Fin 1) y) := by
  let qOp : E'.op ⟶ (Δ[m] : SSet.{u}) :=
    SSet.opFunctor.map q ≫ (SSet.stdSimplex.opIso.{u} ⦋m⦌).hom
  have : SSet.InnerFibration qOp :=
    innerFibration_op_comp_iso_s45b q (SSet.stdSimplex.opIso.{u} ⦋m⦌)
  have hco : IsCoCartesianEdge qOp (E'.op.σ (0 : Fin 1) (SSet.opObjEquiv.symm y)) :=
    isCoCartesianEdge_degenerate_over_stdSimplex_s45b qOp (SSet.opObjEquiv.symm y)
  unfold IsCoCartesianEdge at hco
  have hpb : IsPullback q (SSet.opFunctorCompOpFunctorIso.app E').inv
      ((SSet.opFunctorCompOpFunctorIso.app (Δ[m] : SSet.{u})).inv ≫
        SSet.opFunctor.map (SSet.stdSimplex.opIso.{u} ⦋m⦌).hom)
      (SSet.opFunctor.map qOp) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    dsimp only [qOp]
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality q
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    rw [Functor.map_comp, ← Category.assoc]
    change (q ≫ SSet.opFunctorCompOpFunctorIso.inv.app (Δ[m] : SSet.{u})) ≫ _ =
      SSet.opFunctorCompOpFunctorIso.inv.app E' ≫ _
    rw [hnat, Category.assoc]
  have hedge :
      SSet.opObjEquiv.symm (E'.op.σ (0 : Fin 1) (SSet.opObjEquiv.symm y)) =
        (SSet.opFunctorCompOpFunctorIso.app E').inv.app (op ⦋1⦌) (E'.σ (0 : Fin 1) y) := by
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    change E'.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op y =
      E'.map (SimplexCategory.σ (0 : Fin 1)).op y
    have hσ : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ (0 : Fin 1) := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [hσ]; rfl
  have hco' : IsCartesianEdge (SSet.opFunctor.map qOp)
      ((SSet.opFunctorCompOpFunctorIso.app E').inv.app (op ⦋1⦌) (E'.σ (0 : Fin 1) y)) :=
    hedge ▸ hco
  exact IsCartesianEdge.of_pullback hpb hco'

private lemma isWLocalizationEquivalence_allEdges_of_mappingLoc_kanComplex_s45b
    {X Y : SSet.QCat.{u}} [SSet.KanComplex Y.obj] (f : X ⟶ Y)
    (hloc : MappingQuasicategoryLocalizationProperty (allEdgesMarking X.obj) f) :
    IsWLocalizationEquivalence (allEdges X.obj) (allEdges Y.obj) f.hom (fun _ _ ↦ trivial) := by
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have hIsoY : IsIso (relativeInternalHom (allEdges Y.obj) Q.obj).ι :=
    relativeInternalHom_allEdges_isIso_of_kanComplex Y.obj Q
  let loc := (hloc.universal Q).some
  let ιYQ : relativeInternalHomQCat (allEdges Y.obj) Q.obj
      (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y.obj)) ≅
      internalHomQCat Y.obj Q.obj loc.sourceQuasicategory :=
    ObjectProperty.isoMk SSet.Quasicategory (asIso (relativeInternalHom (allEdges Y.obj) Q.obj).ι)
  have hcomm : relativeInternalHomPrecompQCatOfMarking (WX := allEdges X.obj) (WY := allEdges Y.obj)
      f.hom (fun _ _ ↦ trivial) Q =
      ιYQ.hom ≫
        (ObjectProperty.homMk loc.comparison :
          internalHomQCat Y.obj Q.obj loc.sourceQuasicategory ⟶
            relativeInternalHomQCat (allEdges X.obj) Q.obj loc.targetQuasicategory) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges X.obj) Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking (WX := allEdges X.obj) (WY := allEdges Y.obj)
        f.hom (fun _ _ ↦ trivial) Q ≫ (relativeInternalHom (allEdges X.obj) Q.obj).ι =
      ((relativeInternalHom (allEdges Y.obj) Q.obj).ι ≫ loc.comparison) ≫
        (relativeInternalHom (allEdges X.obj) Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
    exact congrArg ((relativeInternalHom (allEdges Y.obj) Q.obj).ι ≫ ·)
      loc.comparison_comp_inclusion.symm
  rw [hcomm]
  exact (isBicategoricalEquivalence_of_qcatIso ιYQ).comp loc.isEquivalence

/-- **Smooth + marked-Cartesian criterion for local constancy of left-fibrant replacement**:
if `p : E ⟶ B.obj` is a `QCatIsofibration` over a quasicategory `B` which is:
1. fiberwise smooth at every vertex `b` (`E_b ↪ E ×_B B_{/b}` is an `allEdges`-equiv),
2. edge-smooth over every `W`-marked edge `w` (`E_{w(1)} ↪ E_w` is an `allEdges`-equiv, e.g.
   whenever `p` admits coCartesian lifts over `w`), and
3. admits `p`-Cartesian lifts over every `W`-marked edge `w`,
then `leftFibrantReplacementProj p` is `W`-locally constant (`LocallyConstantLeftFibration`). -/
theorem locallyConstantLeftFibration_leftFibrantReplacement_of_smooth_and_markedCartesian
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (p : E ⟶ B.obj) (hp : QCatIsofibration p)
    (hSmooth_fiber : ∀ (b : B.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex B.obj b) p))
        (allEdges (pullback (overSliceEdgeSourceProjection B.obj b) p))
        (pullback.lift
          (pullback.fst (endpointVertex B.obj b) p ≫ overSliceBasepointHom B.obj b)
          (pullback.snd (endpointVertex B.obj b) p)
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hSmooth_edge : ∀ (w : B.obj _⦋1⦌), W.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w) p)))
        (allEdges (pullback (SSet.yonedaEquiv.symm w) p))
        (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w) p))
        (fun _ _ ↦ trivial))
    (hCart_W : ∀ (w : B.obj _⦋1⦌), W.marked w →
      ∀ (y : E _⦋0⦌), p.app (op ⦋0⦌) y = B.obj.δ 0 w →
        ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = w ∧ E.δ 0 u = y ∧ IsCartesianEdge p u) :
    LocallyConstantLeftFibration W (leftFibrantReplacementProj p) := by
  have : SSet.Quasicategory B.obj := B.property
  let pA := leftFibrantReplacementProj p
  let j := toLeftFibrantReplacement p
  have hjp : j ≫ pA = p := toLeftFibrantReplacement_comp_proj p
  have hj_LA : leftAnodyneExtensions j := toLeftFibrantReplacement_leftAnodyne p
  have hjb_equiv : ∀ (b : B.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex B.obj b) p))
        (allEdges (pullback (endpointVertex B.obj b) pA))
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p)
          (pullback.snd (endpointVertex B.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition]))
        (fun _ _ ↦ trivial) := by
    intro b
    have hloc := leftAnodyne_fiber_allEdges_localization_of_overSlice_smooth_and_pullback
      p hp pA j hjp b (hSmooth_fiber b)
      (DirectRoofDescent.overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence
        b p pA j hjp hj_LA)
    have : LeftFibration (pullback.fst (endpointVertex B.obj b) pA) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_s45b
    have : SSet.KanComplex (pullback (endpointVertex B.obj b) pA) :=
      kanComplex_of_leftFibration (pullback.fst (endpointVertex B.obj b) pA)
    have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p) :=
      (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p hp).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) pA) :=
      quasicategory_of_leftFibration (pullback.fst (endpointVertex B.obj b) pA)
    exact isWLocalizationEquivalence_allEdges_of_mappingLoc_kanComplex_s45b
      (X := ⟨pullback (endpointVertex B.obj b) p, inferInstance⟩)
      (Y := ⟨pullback (endpointVertex B.obj b) pA, inferInstance⟩) _ hloc
  intro w hw
  let wMap : (Δ[1] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm w
  let Ew := pullback wMap p
  let pw : Ew ⟶ (Δ[1] : SSet.{u}) := pullback.fst wMap p
  let F := pullback wMap pA
  let qF : F ⟶ (Δ[1] : SSet.{u}) := pullback.fst wMap pA
  have : LeftFibration qF := leftFibration_of_isPullback (IsPullback.of_hasPullback wMap pA)
  have : SSet.InnerFibration pw := (qcatIsofibration_pullback_fst wMap p hp).innerFibration
  apply rightFibration_of_leftFibration_over_deltaOne_of_fiberZero_allEdges_equiv qF
  let jw : Ew ⟶ F :=
    pullback.lift pw (pullback.snd wMap p ≫ j) (by rw [Category.assoc, hjp, pullback.condition])
  have hjw_proj : jw ≫ qF = pw := pullback.lift_fst _ _ _
  have hpw_cart : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (y : Ew _⦋0⦌),
      pw.app (op ⦋0⦌) y = (Δ[1] : SSet.{u}).δ 0 e →
      ∃ u : Ew _⦋1⦌, pw.app (op ⦋1⦌) u = e ∧ Ew.δ 0 u = y ∧ IsCartesianEdge pw u := by
    intro e y hy
    by_cases he : e = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    · subst he
      have hw_d0 : p.app (op ⦋0⦌) ((pullback.snd wMap p).app (op ⦋0⦌) y) = B.obj.δ 0 w := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := wMap) (g := p)) (op ⦋0⦌)) y
        change wMap.app (op ⦋0⦌) (pw.app (op ⦋0⦌) y) =
          p.app (op ⦋0⦌) ((pullback.snd wMap p).app (op ⦋0⦌) y) at h1
        rw [← h1, hy]
        have hnat := NatTrans.naturality_apply wMap (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        change wMap.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = B.obj.δ 0 w
        rw [hnat]
        have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
          Equiv.apply_symm_apply SSet.yonedaEquiv w
        rw [hw1]; rfl
      obtain ⟨uE, huE_p, huE_d0, huE_cart⟩ := hCart_W w hw ((pullback.snd wMap p).app (op ⦋0⦌) y) hw_d0
      let u : Ew _⦋1⦌ := SSet.yonedaEquiv (pullback.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm uE) (by
          apply SSet.yonedaEquiv.injective
          rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact huE_p.symm))
      have hu_fst : pw.app (op ⦋1⦌) u = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        dsimp only [u, pw]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]; rfl
      have hu_snd : (pullback.snd wMap p).app (op ⦋1⦌) u = uE := by
        dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      refine ⟨u, hu_fst, ?_, IsCartesianEdge.of_pullback (IsPullback.of_hasPullback wMap p) (hu_snd ▸ huE_cart)⟩
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change pw.app (op ⦋0⦌) (Ew.δ 0 u) = pw.app (op ⦋0⦌) y
        rw [hy, ← hu_fst]
        exact NatTrans.naturality_apply pw (SimplexCategory.δ (0 : Fin 2)).op u
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change (pullback.snd wMap p).app (op ⦋0⦌) (Ew.δ 0 u) = (pullback.snd wMap p).app (op ⦋0⦌) y
        rw [← huE_d0, ← hu_snd]
        exact NatTrans.naturality_apply (pullback.snd wMap p) (SimplexCategory.δ (0 : Fin 2)).op u
    · have he_deg : e = (Δ[1] : SSet.{u}).σ (0 : Fin 1) ((Δ[1] : SSet.{u}).δ 0 e) := by
        apply SSet.stdSimplex.ext; intro t
        have hmono : (SSet.stdSimplex.objEquiv e).toOrderHom 0 ≤
            (SSet.stdSimplex.objEquiv e).toOrderHom 1 :=
          (SSet.stdSimplex.objEquiv e).toOrderHom.monotone (Fin.zero_le 1)
        have heq : (SSet.stdSimplex.objEquiv e).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv e).toOrderHom 1 := by
          by_contra hne
          have h01 : (SSet.stdSimplex.objEquiv e).toOrderHom 0 = 0 ∧
              (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 1 := by
            generalize (SSet.stdSimplex.objEquiv e).toOrderHom 0 = v0 at hmono hne ⊢
            generalize (SSet.stdSimplex.objEquiv e).toOrderHom 1 = v1 at hmono hne ⊢
            fin_cases v0 <;> fin_cases v1
            · exact absurd rfl hne
            · exact ⟨rfl, rfl⟩
            · exact absurd hmono (by decide)
            · exact absurd rfl hne
          apply he; apply SSet.stdSimplex.ext; intro s
          fin_cases s
          · exact h01.1
          · exact h01.2
        fin_cases t
        · exact heq
        · rfl
      refine ⟨Ew.σ (0 : Fin 1) y, ?_, (SSet.Edge.id y).tgt_eq,
        isCartesianEdge_degenerate_over_stdSimplex_s45b pw y⟩
      change pw.app (op ⦋1⦌) (Ew.map (SimplexCategory.σ (0 : Fin 1)).op y) = e
      rw [NatTrans.naturality_apply pw (SimplexCategory.σ (0 : Fin 1)).op y, hy]
      exact he_deg.symm
  have hi₀E : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) pw))
      (allEdges Ew)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) pw)
      (fun _ _ ↦ trivial) :=
    cartesianFibration_over_deltaOne_fiberZero_isWLocalizationEquivalence pw hpw_cart
  have hi₁E := hSmooth_edge w hw
  have hi₁F : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF))
      (allEdges F)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF)
      (fun _ _ ↦ trivial) := by
    have hprop := DirectRoofDescent.leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
      qF DirectRoofDescent.deltaZero_mem_rightAnodyneExtensions (𝟙 (Δ[1] : SSet.{u}))
    let eSrc : pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF ≅
        pullback (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF :=
      pullback.congrHom (Category.comp_id _).symm rfl
    let eTgt : pullback (𝟙 (Δ[1] : SSet.{u})) qF ≅ F :=
      { hom := pullback.snd (𝟙 (Δ[1] : SSet.{u})) qF
        inv := pullback.lift qF (𝟙 F) (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            exact pullback.condition.symm.trans (Category.comp_id _)
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := pullback.lift_snd _ _ _ }
    have hfac : pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF =
        eSrc.hom ≫
          pullback.lift
            (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF ≫
              SSet.stdSimplex.δ (0 : Fin 2))
            (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF)
            (by rw [Category.assoc, pullback.condition]) ≫
          eTgt.hom := by
      dsimp only [eSrc, eTgt]
      simp
    rw [hfac]
    exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eSrc)
      (isWLocalizationEquivalence_allEdges_comp_s45b _ _ hprop
        (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eTgt))
  let a : B.obj _⦋0⦌ := B.obj.δ 1 w
  let b : B.obj _⦋0⦌ := B.obj.δ 0 w
  have hδ1_w : SSet.stdSimplex.δ (1 : Fin 2) ≫ wMap = endpointVertex B.obj a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hy1 : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.stdSimplex.ext; intro t; rfl
    rw [hy1, NatTrans.naturality_apply wMap (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))]
    have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
      Equiv.apply_symm_apply SSet.yonedaEquiv w
    rw [hw1]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change a = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a
    rw [h0, op_id, B.obj.map_id]; rfl
  have hδ0_w : SSet.stdSimplex.δ (0 : Fin 2) ≫ wMap = endpointVertex B.obj b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hy0 : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.stdSimplex.ext; intro t; rfl
    rw [hy0, NatTrans.naturality_apply wMap (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))]
    have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
      Equiv.apply_symm_apply SSet.yonedaEquiv w
    rw [hw1]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change b = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
    rw [h0, op_id, B.obj.map_id]; rfl
  have hpb_Eb : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) pw)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) pw ≫ pullback.snd wMap p)
      (endpointVertex B.obj b) p := by
    rw [← hδ0_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (0 : Fin 2)) pw).paste_vert
      (IsPullback.of_hasPullback wMap p)
  have hpb_Fb : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) qF)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF ≫ pullback.snd wMap pA)
      (endpointVertex B.obj b) pA := by
    rw [← hδ0_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (0 : Fin 2)) qF).paste_vert
      (IsPullback.of_hasPullback wMap pA)
  have hpb_Ea : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) pw)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) pw ≫ pullback.snd wMap p)
      (endpointVertex B.obj a) p := by
    rw [← hδ1_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (1 : Fin 2)) pw).paste_vert
      (IsPullback.of_hasPullback wMap p)
  have hpb_Fa : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) qF)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF ≫ pullback.snd wMap pA)
      (endpointVertex B.obj a) pA := by
    rw [← hδ1_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (1 : Fin 2)) qF).paste_vert
      (IsPullback.of_hasPullback wMap pA)
  let j₁ : pullback (SSet.stdSimplex.δ (0 : Fin 2)) pw ⟶
      pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF :=
    pullback.lift (pullback.fst _ pw) (pullback.snd _ pw ≫ jw)
      (by rw [Category.assoc, hjw_proj, pullback.condition])
  let j₀ : pullback (SSet.stdSimplex.δ (1 : Fin 2)) pw ⟶
      pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF :=
    pullback.lift (pullback.fst _ pw) (pullback.snd _ pw ≫ jw)
      (by rw [Category.assoc, hjw_proj, pullback.condition])
  have hj₁_equiv : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) pw))
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF)) j₁ (fun _ _ ↦ trivial) := by
    have hsq : j₁ ≫ hpb_Fb.isoPullback.hom =
        hpb_Eb.isoPullback.hom ≫
          pullback.lift (pullback.fst (endpointVertex B.obj b) p)
            (pullback.snd (endpointVertex B.obj b) p ≫ j)
            (by rw [Category.assoc, hjp, pullback.condition]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hpb_Fb.isoPullback_hom_fst, pullback.lift_fst,
            pullback.lift_fst, hpb_Eb.isoPullback_hom_fst]
      · rw [Category.assoc, Category.assoc, hpb_Fb.isoPullback_hom_snd, pullback.lift_snd,
            hpb_Eb.isoPullback_hom_snd_assoc]
        dsimp only [j₁, jw]
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd, Category.assoc]
    exact isWLocalizationEquivalence_allEdges_of_comp_right_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Fb.isoPullback)
      (by
        rw [hsq]
        exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
          (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Eb.isoPullback)
          (hjb_equiv b))
  have hj₀_equiv : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) pw))
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF)) j₀ (fun _ _ ↦ trivial) := by
    have hsq : j₀ ≫ hpb_Fa.isoPullback.hom =
        hpb_Ea.isoPullback.hom ≫
          pullback.lift (pullback.fst (endpointVertex B.obj a) p)
            (pullback.snd (endpointVertex B.obj a) p ≫ j)
            (by rw [Category.assoc, hjp, pullback.condition]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hpb_Fa.isoPullback_hom_fst, pullback.lift_fst,
            pullback.lift_fst, hpb_Ea.isoPullback_hom_fst]
      · rw [Category.assoc, Category.assoc, hpb_Fa.isoPullback_hom_snd, pullback.lift_snd,
            hpb_Ea.isoPullback_hom_snd_assoc]
        dsimp only [j₀, jw]
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd, Category.assoc]
    exact isWLocalizationEquivalence_allEdges_of_comp_right_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Fa.isoPullback)
      (by
        rw [hsq]
        exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
          (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Ea.isoPullback)
          (hjb_equiv a))
  have hjw_equiv : IsWLocalizationEquivalence (allEdges Ew) (allEdges F) jw (fun _ _ ↦ trivial) := by
    have hsq1 : pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) pw ≫ jw =
        j₁ ≫ pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF := (pullback.lift_snd _ _ _).symm
    exact isWLocalizationEquivalence_allEdges_of_comp_left_s45b _ _ hi₁E
      (by rw [hsq1]; exact isWLocalizationEquivalence_allEdges_comp_s45b _ _ hj₁_equiv hi₁F)
  have hsq0 : j₀ ≫ pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF =
      pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) pw ≫ jw := pullback.lift_snd _ _ _
  exact isWLocalizationEquivalence_allEdges_of_comp_left_s45b _ _ hj₀_equiv
    (by rw [hsq0]; exact isWLocalizationEquivalence_allEdges_comp_s45b _ _ hi₀E hjw_equiv)

/-- **Proper + marked-coCartesian criterion for local constancy of right-fibrant replacement**
(exact dual of `locallyConstantLeftFibration_leftFibrantReplacement_of_smooth_and_markedCartesian`). -/
theorem locallyConstantRightFibration_rightFibrantReplacement_of_proper_and_markedCoCartesian
    {E : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (p : E ⟶ B.obj) (hp : QCatIsofibration p)
    (hProper_fiber : ∀ (b : B.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex B.obj b) p))
        (allEdges (pullback (edgeSourceFiberTarget B.obj b) p))
        (pullback.lift
          (pullback.fst (endpointVertex B.obj b) p ≫ edgeSourceFiberBasepointHom B.obj b)
          (pullback.snd (endpointVertex B.obj b) p)
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hProper_edge : ∀ (w : B.obj _⦋1⦌), W.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w) p)))
        (allEdges (pullback (SSet.yonedaEquiv.symm w) p))
        (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w) p))
        (fun _ _ ↦ trivial))
    (hcoCart_W : ∀ (w : B.obj _⦋1⦌), W.marked w →
      ∀ (x : E _⦋0⦌), p.app (op ⦋0⦌) x = B.obj.δ 1 w →
        ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = w ∧ E.δ 1 u = x ∧ IsCoCartesianEdge p u) :
    LocallyConstantRightFibration W (rightFibrantReplacementProj p) := by
  have : SSet.Quasicategory B.obj := B.property
  let pA := rightFibrantReplacementProj p
  let j := toRightFibrantReplacement p
  have hjp : j ≫ pA = p := toRightFibrantReplacement_comp_proj p
  have hj_RA : UnderSliceFibrantReplacement.rightAnodyneExtensions j := toRightFibrantReplacement_rightAnodyne p
  have hjb_equiv : ∀ (b : B.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex B.obj b) p))
        (allEdges (pullback (endpointVertex B.obj b) pA))
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p)
          (pullback.snd (endpointVertex B.obj b) p ≫ j)
          (by rw [Category.assoc, hjp, pullback.condition]))
        (fun _ _ ↦ trivial) := by
    intro b
    have hloc := rightAnodyne_fiber_allEdges_localization_of_underSlice_proper_and_pullback
      p hp pA j hjp b (hProper_fiber b)
      (DirectRoofDescent.edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence
        B b p pA j hjp hj_RA)
    have : RightFibration (pullback.fst (endpointVertex B.obj b) pA) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.KanComplex (pullback (endpointVertex B.obj b) pA) :=
      kanComplex_of_rightFibration_over_deltaZero_s45b (pullback.fst (endpointVertex B.obj b) pA)
    have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p) :=
      (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p hp).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) pA) :=
      quasicategory_of_rightFibration (pullback.fst (endpointVertex B.obj b) pA)
    exact isWLocalizationEquivalence_allEdges_of_mappingLoc_kanComplex_s45b
      (X := ⟨pullback (endpointVertex B.obj b) p, inferInstance⟩)
      (Y := ⟨pullback (endpointVertex B.obj b) pA, inferInstance⟩) _ hloc
  intro w hw
  let wMap : (Δ[1] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm w
  let Ew := pullback wMap p
  let pw : Ew ⟶ (Δ[1] : SSet.{u}) := pullback.fst wMap p
  let F := pullback wMap pA
  let qF : F ⟶ (Δ[1] : SSet.{u}) := pullback.fst wMap pA
  have : RightFibration qF := rightFibration_of_isPullback (IsPullback.of_hasPullback wMap pA)
  have : SSet.InnerFibration pw := (qcatIsofibration_pullback_fst wMap p hp).innerFibration
  apply leftFibration_of_rightFibration_over_deltaOne_of_fiberOne_allEdges_equiv qF
  let jw : Ew ⟶ F :=
    pullback.lift pw (pullback.snd wMap p ≫ j) (by rw [Category.assoc, hjp, pullback.condition])
  have hjw_proj : jw ≫ qF = pw := pullback.lift_fst _ _ _
  have hpw_coCart : ∀ (e : (Δ[1] : SSet.{u}) _⦋1⦌) (x : Ew _⦋0⦌),
      pw.app (op ⦋0⦌) x = (Δ[1] : SSet.{u}).δ 1 e →
      ∃ u : Ew _⦋1⦌, pw.app (op ⦋1⦌) u = e ∧ Ew.δ 1 u = x ∧ IsCoCartesianEdge pw u := by
    intro e x hx
    by_cases he : e = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    · subst he
      have hw_d1 : p.app (op ⦋0⦌) ((pullback.snd wMap p).app (op ⦋0⦌) x) = B.obj.δ 1 w := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := wMap) (g := p)) (op ⦋0⦌)) x
        change wMap.app (op ⦋0⦌) (pw.app (op ⦋0⦌) x) =
          p.app (op ⦋0⦌) ((pullback.snd wMap p).app (op ⦋0⦌) x) at h1
        rw [← h1, hx]
        have hnat := NatTrans.naturality_apply wMap (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        change wMap.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = B.obj.δ 1 w
        rw [hnat]
        have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
          Equiv.apply_symm_apply SSet.yonedaEquiv w
        rw [hw1]; rfl
      obtain ⟨uE, huE_p, huE_d1, huE_co⟩ := hcoCart_W w hw ((pullback.snd wMap p).app (op ⦋0⦌) x) hw_d1
      let u : Ew _⦋1⦌ := SSet.yonedaEquiv (pullback.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm uE) (by
          apply SSet.yonedaEquiv.injective
          rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact huE_p.symm))
      have hu_fst : pw.app (op ⦋1⦌) u = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        dsimp only [u, pw]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]; rfl
      have hu_snd : (pullback.snd wMap p).app (op ⦋1⦌) u = uE := by
        dsimp only [u]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      refine ⟨u, hu_fst, ?_, ?_⟩
      · apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change pw.app (op ⦋0⦌) (Ew.δ 1 u) = pw.app (op ⦋0⦌) x
          rw [hx, ← hu_fst]
          exact NatTrans.naturality_apply pw (SimplexCategory.δ (1 : Fin 2)).op u
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change (pullback.snd wMap p).app (op ⦋0⦌) (Ew.δ 1 u) = (pullback.snd wMap p).app (op ⦋0⦌) x
          rw [← huE_d1, ← hu_snd]
          exact NatTrans.naturality_apply (pullback.snd wMap p) (SimplexCategory.δ (1 : Fin 2)).op u
      · unfold IsCoCartesianEdge at huE_co ⊢
        have hpbOp := (IsPullback.of_hasPullback wMap p).map SSet.opFunctor.{u}
        have hu_snd_op : (SSet.opFunctor.map (pullback.snd wMap p)).app (op ⦋1⦌)
            (SSet.opObjEquiv.symm u) = SSet.opObjEquiv.symm uE :=
          congrArg SSet.opObjEquiv.symm hu_snd
        exact IsCartesianEdge.of_pullback hpbOp (hu_snd_op.symm ▸ huE_co)
    · have he_deg : e = (Δ[1] : SSet.{u}).σ (0 : Fin 1) ((Δ[1] : SSet.{u}).δ 1 e) := by
        apply SSet.stdSimplex.ext; intro t
        have hmono : (SSet.stdSimplex.objEquiv e).toOrderHom 0 ≤
            (SSet.stdSimplex.objEquiv e).toOrderHom 1 :=
          (SSet.stdSimplex.objEquiv e).toOrderHom.monotone (Fin.zero_le 1)
        have heq : (SSet.stdSimplex.objEquiv e).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv e).toOrderHom 1 := by
          by_contra hne
          have h01 : (SSet.stdSimplex.objEquiv e).toOrderHom 0 = 0 ∧
              (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 1 := by
            generalize (SSet.stdSimplex.objEquiv e).toOrderHom 0 = v0 at hmono hne ⊢
            generalize (SSet.stdSimplex.objEquiv e).toOrderHom 1 = v1 at hmono hne ⊢
            fin_cases v0 <;> fin_cases v1
            · exact absurd rfl hne
            · exact ⟨rfl, rfl⟩
            · exact absurd hmono (by decide)
            · exact absurd rfl hne
          apply he; apply SSet.stdSimplex.ext; intro s
          fin_cases s
          · exact h01.1
          · exact h01.2
        fin_cases t
        · rfl
        · exact heq.symm
      refine ⟨Ew.σ (0 : Fin 1) x, ?_, (SSet.Edge.id x).src_eq,
        isCoCartesianEdge_degenerate_over_stdSimplex_s45b pw x⟩
      change pw.app (op ⦋1⦌) (Ew.map (SimplexCategory.σ (0 : Fin 1)).op x) = e
      rw [NatTrans.naturality_apply pw (SimplexCategory.σ (0 : Fin 1)).op x, hx]
      exact he_deg.symm
  have hi₁E : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) pw))
      (allEdges Ew)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) pw)
      (fun _ _ ↦ trivial) :=
    coCartesianFibration_over_deltaOne_fiberOne_isWLocalizationEquivalence pw hpw_coCart
  have hi₀E := hProper_edge w hw
  have hi₀F : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF))
      (allEdges F)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF)
      (fun _ _ ↦ trivial) := by
    have hprop := DirectRoofDescent.rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
      qF deltaOne_mem_leftAnodyneExtensions (𝟙 (Δ[1] : SSet.{u}))
    let eSrc : pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF ≅
        pullback (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF :=
      pullback.congrHom (Category.comp_id _).symm rfl
    let eTgt : pullback (𝟙 (Δ[1] : SSet.{u})) qF ≅ F :=
      { hom := pullback.snd (𝟙 (Δ[1] : SSet.{u})) qF
        inv := pullback.lift qF (𝟙 F) (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            exact pullback.condition.symm.trans (Category.comp_id _)
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := pullback.lift_snd _ _ _ }
    have hfac : pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF =
        eSrc.hom ≫
          pullback.lift
            (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF ≫
              SSet.stdSimplex.δ (1 : Fin 2))
            (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) qF)
            (by rw [Category.assoc, pullback.condition]) ≫
          eTgt.hom := by
      dsimp only [eSrc, eTgt]
      simp
    rw [hfac]
    exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eSrc)
      (isWLocalizationEquivalence_allEdges_comp_s45b _ _ hprop
        (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso eTgt))
  let a : B.obj _⦋0⦌ := B.obj.δ 1 w
  let b : B.obj _⦋0⦌ := B.obj.δ 0 w
  have hδ1_w : SSet.stdSimplex.δ (1 : Fin 2) ≫ wMap = endpointVertex B.obj a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hy1 : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.stdSimplex.ext; intro t; rfl
    rw [hy1, NatTrans.naturality_apply wMap (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))]
    have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
      Equiv.apply_symm_apply SSet.yonedaEquiv w
    rw [hw1]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change a = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a
    rw [h0, op_id, B.obj.map_id]; rfl
  have hδ0_w : SSet.stdSimplex.δ (0 : Fin 2) ≫ wMap = endpointVertex B.obj b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hy0 : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.stdSimplex.ext; intro t; rfl
    rw [hy0, NatTrans.naturality_apply wMap (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))]
    have hw1 : wMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w :=
      Equiv.apply_symm_apply SSet.yonedaEquiv w
    rw [hw1]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change b = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
    rw [h0, op_id, B.obj.map_id]; rfl
  have hpb_Eb : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) pw)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) pw ≫ pullback.snd wMap p)
      (endpointVertex B.obj b) p := by
    rw [← hδ0_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (0 : Fin 2)) pw).paste_vert
      (IsPullback.of_hasPullback wMap p)
  have hpb_Fb : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (0 : Fin 2)) qF)
      (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF ≫ pullback.snd wMap pA)
      (endpointVertex B.obj b) pA := by
    rw [← hδ0_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (0 : Fin 2)) qF).paste_vert
      (IsPullback.of_hasPullback wMap pA)
  have hpb_Ea : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) pw)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) pw ≫ pullback.snd wMap p)
      (endpointVertex B.obj a) p := by
    rw [← hδ1_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (1 : Fin 2)) pw).paste_vert
      (IsPullback.of_hasPullback wMap p)
  have hpb_Fa : IsPullback
      (pullback.fst (SSet.stdSimplex.δ (1 : Fin 2)) qF)
      (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF ≫ pullback.snd wMap pA)
      (endpointVertex B.obj a) pA := by
    rw [← hδ1_w]
    exact (IsPullback.of_hasPullback (SSet.stdSimplex.δ (1 : Fin 2)) qF).paste_vert
      (IsPullback.of_hasPullback wMap pA)
  let j₁ : pullback (SSet.stdSimplex.δ (0 : Fin 2)) pw ⟶
      pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF :=
    pullback.lift (pullback.fst _ pw) (pullback.snd _ pw ≫ jw)
      (by rw [Category.assoc, hjw_proj, pullback.condition])
  let j₀ : pullback (SSet.stdSimplex.δ (1 : Fin 2)) pw ⟶
      pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF :=
    pullback.lift (pullback.fst _ pw) (pullback.snd _ pw ≫ jw)
      (by rw [Category.assoc, hjw_proj, pullback.condition])
  have hj₁_equiv : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) pw))
      (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2)) qF)) j₁ (fun _ _ ↦ trivial) := by
    have hsq : j₁ ≫ hpb_Fb.isoPullback.hom =
        hpb_Eb.isoPullback.hom ≫
          pullback.lift (pullback.fst (endpointVertex B.obj b) p)
            (pullback.snd (endpointVertex B.obj b) p ≫ j)
            (by rw [Category.assoc, hjp, pullback.condition]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hpb_Fb.isoPullback_hom_fst, pullback.lift_fst,
            pullback.lift_fst, hpb_Eb.isoPullback_hom_fst]
      · rw [Category.assoc, Category.assoc, hpb_Fb.isoPullback_hom_snd, pullback.lift_snd,
            hpb_Eb.isoPullback_hom_snd_assoc]
        dsimp only [j₁, jw]
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd, Category.assoc]
    exact isWLocalizationEquivalence_allEdges_of_comp_right_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Fb.isoPullback)
      (by
        rw [hsq]
        exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
          (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Eb.isoPullback)
          (hjb_equiv b))
  have hj₀_equiv : IsWLocalizationEquivalence
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) pw))
      (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2)) qF)) j₀ (fun _ _ ↦ trivial) := by
    have hsq : j₀ ≫ hpb_Fa.isoPullback.hom =
        hpb_Ea.isoPullback.hom ≫
          pullback.lift (pullback.fst (endpointVertex B.obj a) p)
            (pullback.snd (endpointVertex B.obj a) p ≫ j)
            (by rw [Category.assoc, hjp, pullback.condition]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hpb_Fa.isoPullback_hom_fst, pullback.lift_fst,
            pullback.lift_fst, hpb_Ea.isoPullback_hom_fst]
      · rw [Category.assoc, Category.assoc, hpb_Fa.isoPullback_hom_snd, pullback.lift_snd,
            hpb_Ea.isoPullback_hom_snd_assoc]
        dsimp only [j₀, jw]
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd, Category.assoc]
    exact isWLocalizationEquivalence_allEdges_of_comp_right_s45b _ _
      (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Fa.isoPullback)
      (by
        rw [hsq]
        exact isWLocalizationEquivalence_allEdges_comp_s45b _ _
          (DirectRoofDescent.isWLocalizationEquivalence_allEdges_of_iso hpb_Ea.isoPullback)
          (hjb_equiv a))
  have hjw_equiv : IsWLocalizationEquivalence (allEdges Ew) (allEdges F) jw (fun _ _ ↦ trivial) := by
    have hsq0 : pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) pw ≫ jw =
        j₀ ≫ pullback.snd (SSet.stdSimplex.δ (1 : Fin 2)) qF := (pullback.lift_snd _ _ _).symm
    exact isWLocalizationEquivalence_allEdges_of_comp_left_s45b _ _ hi₀E
      (by rw [hsq0]; exact isWLocalizationEquivalence_allEdges_comp_s45b _ _ hj₀_equiv hi₀F)
  have hsq1 : j₁ ≫ pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) qF =
      pullback.snd (SSet.stdSimplex.δ (0 : Fin 2)) pw ≫ jw := pullback.lift_snd _ _ _
  exact isWLocalizationEquivalence_allEdges_of_comp_left_s45b _ _ hj₁_equiv
    (by rw [hsq1]; exact isWLocalizationEquivalence_allEdges_comp_s45b _ _ hi₁E hjw_equiv)

end LocallyConstantFibrantReplacement

end MergedSec45b

section MergedSec45

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty Opposite Simplicial
open scoped SSet.modelCategoryQuillen MonoidalClosed
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.DirectRoofCoCartesianLifts
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes


/-! ## Section 5.3: Marked Cartesian & coCartesian Lifts for Saturated Roofs -/

section SaturatedRoofMarkedCartesianLifts

private lemma isPushout_subcomplex_of_monic_cover_s45
    {X Y : SSet.{u}} {A B : SSet.Subcomplex X} (hle : A ≤ B)
    (K : SSet.Subcomplex Y) (tMap : Y ⟶ X)
    (htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : Y.obj U},
      tMap.app U y₁ = tMap.app U y₂ → y₁ = y₂)
    (htMap_mem_B : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U), tMap.app U y ∈ B.obj U)
    (htMap_mem_A_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      tMap.app U y ∈ A.obj U ↔ y ∈ K.obj U)
    (hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : B.obj U),
      x.1 ∉ A.obj U → ∃ y : Y.obj U, tMap.app U y = x.1) :
    IsPushout
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } : (K : SSet.{u}) ⟶ (A : SSet.{u}))
      K.ι
      (SSet.Subcomplex.homOfLE hle)
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y } : Y ⟶ (B : SSet.{u})) := by
  classical
  let f_top : (K : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 }
  let f_bot : Y ⟶ (B : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y }
  have hsq : f_top ≫ SSet.Subcomplex.homOfLE hle = K.ι ≫ f_bot := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; rfl
  refine IsPushout.of_isColimit
    (Limits.PushoutCocone.isColimitAux'
      (Limits.PushoutCocone.mk (SSet.Subcomplex.homOfLE hle) f_bot hsq) fun sc ↦ ?_)
  let desc : (B : SSet.{u}) ⟶ sc.pt :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        if hx : x.1 ∈ A.obj U then
          sc.inl.app U ⟨x.1, hx⟩
        else
          sc.inr.app U (Classical.choose (hsurj x hx))
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : X.map φ x.1 ∈ A.obj V then sc.inl.app V ⟨X.map φ x.1, hx'⟩
          else sc.inr.app V (Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx'))) =
          sc.pt.map φ (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
            else sc.inr.app U (Classical.choose (hsurj x hx)))
        by_cases hx : x.1 ∈ A.obj U
        · have hx' : X.map φ x.1 ∈ A.obj V := A.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (sc.inl.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          let y := Classical.choose (hsurj x hx)
          have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
          have hφy : tMap.app V (Y.map φ y) = X.map φ x.1 := by
            rw [← hy]; exact ConcreteCategory.congr_hom (tMap.naturality φ) y
          by_cases hx' : X.map φ x.1 ∈ A.obj V
          · simp only [hx', ↓reduceDIte]
            have hyK : Y.map φ y ∈ K.obj V := (htMap_mem_A_iff (Y.map φ y)).1 (hφy.symm ▸ hx')
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition V) ⟨Y.map φ y, hyK⟩
            have hsub : (⟨tMap.app V (Y.map φ y), (htMap_mem_A_iff (Y.map φ y)).2 hyK⟩ : A.obj V) =
                ⟨X.map φ x.1, hx'⟩ := Subtype.ext hφy
            rw [← hsub]
            exact hcond.trans (ConcreteCategory.congr_hom (sc.inr.naturality φ) y)
          · simp only [hx', ↓reduceDIte]
            have hchoose : Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx') = Y.map φ y :=
              htMap_inj ((Classical.choose_spec (hsurj ((B : SSet.{u}).map φ x) hx')).trans hφy.symm)
            rw [hchoose]
            exact ConcreteCategory.congr_hom (sc.inr.naturality φ) y }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    change (if hx : a.1 ∈ A.obj U then sc.inl.app U ⟨a.1, hx⟩ else _) = sc.inl.app U a
    simp [a.2]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    change (if hx : tMap.app U y ∈ A.obj U then sc.inl.app U ⟨tMap.app U y, hx⟩
      else sc.inr.app U (Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))) = sc.inr.app U y
    by_cases hx : tMap.app U y ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      have hyK : y ∈ K.obj U := (htMap_mem_A_iff y).1 hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition U) ⟨y, hyK⟩
    · simp only [hx, ↓reduceDIte]
      have hchoose : Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx) = y :=
        htMap_inj (Classical.choose_spec (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))
      rw [hchoose]
  · intro m hm₁ hm₂
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
      else sc.inr.app U (Classical.choose (hsurj x hx))
    by_cases hx : x.1 ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ U) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      let y := Classical.choose (hsurj x hx)
      have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ U) y
      have hx_eq : x = ⟨tMap.app U y, htMap_mem_B y⟩ := Subtype.ext hy.symm
      exact (congrArg (m.app U) hx_eq).trans h

private def prismShufFst_s45 (m : ℕ) (k : Fin (m + 1)) (x : Fin (m + 2)) : Fin (m + 1) :=
  if _ : x.val ≤ k.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private def prismShufSnd_s45 (m : ℕ) (k : Fin (m + 1)) (x : Fin (m + 2)) : Fin 2 :=
  if x.val ≤ k.val then 0 else 1

private def prismShuf_s45 (m : ℕ) (k : Fin (m + 1)) :
    (Δ[m + 1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let α : ⦋m + 1⦌ ⟶ ⦋m⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShufFst_s45 m k t,
        fun a b hab ↦ by
          dsimp only [prismShufFst_s45]
          split_ifs with ha hb hb <;> simp only [Fin.le_def] at hab ⊢ <;> omega⟩
  let β : ⦋m + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShufSnd_s45 m k t,
        fun a b hab ↦ by
          dsimp only [prismShufSnd_s45]
          split_ifs with ha hb hb
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso; exact ha (le_trans (Fin.le_def.1 hab) hb)
          · exact le_rfl⟩
  { app := fun U ↦ TypeCat.ofHom fun s ↦
      ((SSet.stdSimplex.map α).app U s, (SSet.stdSimplex.map β).app U s)
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro _; exact Prod.ext rfl rfl }

private def prismSliceSnd_s45 (m : ℕ) (k : ℕ) (x : Fin (m + 1)) : Fin 2 :=
  if x.val < k then 0 else 1

private def prismSlice_s45 (m : ℕ) (k : ℕ) :
    (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let β : ⦋m⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismSliceSnd_s45 m k t,
        fun a b hab ↦ by
          dsimp only [prismSliceSnd_s45]
          split_ifs with ha hb hb
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso; exact ha (lt_of_le_of_lt (Fin.le_def.1 hab) hb)
          · exact le_rfl⟩
  { app := fun U ↦ TypeCat.ofHom fun s ↦ (s, (SSet.stdSimplex.map β).app U s)
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro _; exact Prod.ext rfl rfl }

private def prismRHBaseSub_s45 (m : ℕ) :
    SSet.Subcomplex ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p.1 ∈ (SSet.horn.{u} m (Fin.last m)).obj U ∨
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1) }
  map {_U _V} φ _p hp := by
    rcases hp with hh | h0 | h1
    · exact Or.inl ((SSet.horn.{u} m (Fin.last m)).map φ hh)
    · exact Or.inr (Or.inl (fun t ↦ h0 (φ.unop.toOrderHom t)))
    · exact Or.inr (Or.inr (fun t ↦ h1 (φ.unop.toOrderHom t)))

private def prismRHFilt_s45 (m c : ℕ) :
    SSet.Subcomplex ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p ∈ (prismRHBaseSub_s45.{u} m).obj U ∨
      ∃ (j : Fin (m + 1)), m ≤ j.val + c ∧
        ∃ s : (Δ[m + 1] : SSet.{u}).obj U, (prismShuf_s45.{u} m j).app U s = p }
  map {_U _V} φ _p hp := by
    rcases hp with hb | ⟨j, hj, s, rfl⟩
    · exact Or.inl ((prismRHBaseSub_s45.{u} m).map φ hb)
    · refine Or.inr ⟨j, hj, (Δ[m + 1] : SSet.{u}).map φ s, ?_⟩
      exact ConcreteCategory.congr_hom ((prismShuf_s45.{u} m j).naturality φ) s

private def prismRHMid_s45 (m c : ℕ) :
    SSet.Subcomplex ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p ∈ (prismRHFilt_s45.{u} m c).obj U ∨
      ∃ s : (Δ[m] : SSet.{u}).obj U, (prismSlice_s45.{u} m (m - 1 - c)).app U s = p }
  map {_U _V} φ _p hp := by
    rcases hp with hg | ⟨s, rfl⟩
    · exact Or.inl ((prismRHFilt_s45.{u} m c).map φ hg)
    · refine Or.inr ⟨(Δ[m] : SSet.{u}).map φ s, ?_⟩
      exact ConcreteCategory.congr_hom ((prismSlice_s45.{u} m (m - 1 - c)).naturality φ) s

private lemma prismShuf_inj_s45 (m : ℕ) (k : Fin (m + 1)) {U : SimplexCategoryᵒᵖ}
    {s₁ s₂ : (Δ[m + 1] : SSet.{u}).obj U}
    (h : (prismShuf_s45.{u} m k).app U s₁ = (prismShuf_s45.{u} m k).app U s₂) :
    s₁ = s₂ := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply SSet.stdSimplex.ext; intro t
  have hf1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h1
  have hf2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h2
  change prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
    prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf1
  change prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
    prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf2
  dsimp only [prismShufFst_s45, prismShufSnd_s45] at hf1 hf2
  change (SSet.stdSimplex.objEquiv s₁).toOrderHom t = (SSet.stdSimplex.objEquiv s₂).toOrderHom t
  apply Fin.ext
  split_ifs at hf1 hf2 with c1 c2 c2 <;> simp only [Fin.ext_iff] at hf1 hf2
  · exact hf1
  · exact absurd hf2 (by decide)
  · exact absurd hf2 (by decide)
  · omega

private lemma prismSlice_inj_s45 (m k : ℕ) {U : SimplexCategoryᵒᵖ}
    {s₁ s₂ : (Δ[m] : SSet.{u}).obj U}
    (h : (prismSlice_s45.{u} m k).app U s₁ = (prismSlice_s45.{u} m k).app U s₂) :
    s₁ = s₂ :=
  congrArg Prod.fst h

private def prismRHEdge_s45 (n : ℕ) :
    (prismRHBaseSub_s45.{u} (n + 2) : SSet.{u}).obj (op ⦋1⦌) :=
  ⟨(SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨n + 1 + t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
        fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)),
    Or.inr (Or.inr (fun _ ↦ rfl))⟩

private lemma prismRightHorn_fill_of_lastEdgeEquiv_s45
    {A : SSet.{u}} [SSet.Quasicategory A] (n : ℕ)
    (u : (prismRHBaseSub_s45.{u} (n + 2) : SSet.{u}) ⟶ A)
    (heq : EdgeIsEquivalence (SSet.Edge.mk' (u.app (op ⦋1⦌) (prismRHEdge_s45.{u} n)))) :
    ∃ H : (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A,
      (prismRHBaseSub_s45.{u} (n + 2)).ι ≫ H = u := by
  classical
  let m := n + 2
  have hm : m = n + 2 := rfl
  let jTop : Fin (m + 1) := Fin.last m
  let hornIdxTop : Fin (m + 2) := ⟨m, by omega⟩
  have hle0 : prismRHBaseSub_s45.{u} m ≤ prismRHFilt_s45.{u} m 0 := fun _ _ hp ↦ Or.inl hp
  have hmem0_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m + 1] : SSet.{u}).obj U),
      (prismShuf_s45.{u} m jTop).app U s ∈ (prismRHFilt_s45.{u} m 0).obj U := fun s ↦
    Or.inr ⟨jTop, by simp [jTop], s, rfl⟩
  have hmem0_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m + 1] : SSet.{u}).obj U),
      (prismShuf_s45.{u} m jTop).app U s ∈ (prismRHBaseSub_s45.{u} m).obj U ↔
        s ∈ (SSet.horn.{u} (m + 1) hornIdxTop).obj U := by
    intro U s
    constructor
    · intro hp
      rw [SSet.horn_obj]
      intro hcov
      rcases hp with hh | h0 | h1
      · rw [SSet.horn_obj] at hh; apply hh
        ext a; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
        by_cases ham : a = Fin.last m
        · exact Or.inr ham
        · left
          have hlt : a.val < m := by
            have := a.isLt
            have : a.val ≠ m := fun h ↦ ham (Fin.ext h)
            omega
          let a' : Fin (m + 2) := ⟨a.val, by omega⟩
          have ha' : a' ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {hornIdxTop} := by
            rw [hcov]; trivial
          rcases ha' with ⟨t, ht⟩ | heq'
          · refine ⟨t, ?_⟩
            change prismShufFst_s45 m jTop ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = a' := ht
            rw [ht']; apply Fin.ext; dsimp only [prismShufFst_s45, jTop, a']
            simp [show a.val ≤ m by omega]
          · exfalso; have : a.val = m := congrArg Fin.val heq'; omega
      · have hlast : Fin.last (m + 1) ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {hornIdxTop} := by
          rw [hcov]; trivial
        rcases hlast with ⟨t, ht⟩ | heq'
        · have h0t := h0 t
          change prismShufSnd_s45 m jTop ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 at h0t
          have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = Fin.last (m + 1) := ht
          rw [ht'] at h0t
          dsimp only [prismShufSnd_s45, jTop] at h0t
          simp at h0t
        · have : m + 1 = m := congrArg Fin.val heq'; omega
      · have hzero : (0 : Fin (m + 2)) ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {hornIdxTop} := by
          rw [hcov]; trivial
        rcases hzero with ⟨t, ht⟩ | heq'
        · have h1t := h1 t
          change prismShufSnd_s45 m jTop ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 1 at h1t
          have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = 0 := ht
          rw [ht'] at h1t
          dsimp only [prismShufSnd_s45, jTop] at h1t
          simp at h1t
        · have : (0 : ℕ) = m := congrArg Fin.val heq'; omega
    · intro hs
      rw [SSet.horn_obj] at hs
      have hex : ∃ a : Fin (m + 2), a ≠ hornIdxTop ∧
          a ∉ Set.range (SSet.stdSimplex.asOrderHom s) := by
        by_contra hall; push Not at hall; apply hs
        ext a; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
        by_cases ha : a = hornIdxTop
        · exact Or.inr ha
        · exact Or.inl (hall a ha)
      rcases hex with ⟨a, hane, hanot⟩
      by_cases halast : a.val = m + 1
      · refine Or.inr (Or.inl fun t ↦ ?_)
        change prismShufSnd_s45 m jTop ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0
        dsimp only [prismShufSnd_s45, jTop]
        have hlt : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ m := by
          have := ((SSet.stdSimplex.objEquiv s).toOrderHom t).isLt
          dsimp only [SimplexCategory.len_mk] at this
          have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ m + 1 := by
            intro heq'
            apply hanot; refine ⟨t, Fin.ext (heq'.trans halast.symm)⟩
          omega
        simp [hlt]
      · have halt : a.val < m := by
          have := a.isLt
          have : a.val ≠ m := fun h ↦ hane (Fin.ext h)
          omega
        refine Or.inl ?_
        rw [SSet.horn_obj]
        intro hcov
        have ha_in : (⟨a.val, by omega⟩ : Fin (m + 1)) ∈
            Set.range (SSet.stdSimplex.asOrderHom ((prismShuf_s45.{u} m jTop).app U s).1) ∪
              {Fin.last m} := by
          rw [hcov]; trivial
        rcases ha_in with ⟨t, ht⟩ | hlast
        · apply hanot; refine ⟨t, ?_⟩
          change prismShufFst_s45 m jTop ((SSet.stdSimplex.objEquiv s).toOrderHom t) = ⟨a.val, by omega⟩ at ht
          have ht' := congrArg Fin.val ht
          dsimp only [prismShufFst_s45, jTop] at ht'
          apply Fin.ext
          change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val
          split_ifs at ht' with c <;> simp only [Fin.val_last] at c ht' <;> omega
        · have : a.val = m := congrArg Fin.val hlast; omega
  have hsurj0 : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismRHFilt_s45.{u} m 0).obj U),
      p.1 ∉ (prismRHBaseSub_s45.{u} m).obj U →
        ∃ s : (Δ[m + 1] : SSet.{u}).obj U, (prismShuf_s45.{u} m jTop).app U s = p.1 := by
    intro U p hnot
    rcases p.2 with hb | ⟨j, hj, s, hs⟩
    · exact absurd hb hnot
    · have hj_eq : j = jTop := Fin.ext (by have := j.isLt; dsimp [jTop]; omega)
      exact ⟨s, hj_eq ▸ hs⟩
  have hpo0 := isPushout_subcomplex_of_monic_cover_s45 hle0 (SSet.horn.{u} (m + 1) hornIdxTop)
    (prismShuf_s45.{u} m jTop) (prismShuf_inj_s45 m jTop) hmem0_next hmem0_iff hsurj0
  let fHorn0 : (Λ[m + 1, hornIdxTop] : SSet.{u}) ⟶ A :=
    ({ app := fun U ↦ TypeCat.ofHom fun s ↦
         ⟨(prismShuf_s45.{u} m jTop).app U s.1, (hmem0_iff s.1).2 s.2⟩
       naturality := fun U V φ ↦ by
         apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
         exact ConcreteCategory.congr_hom ((prismShuf_s45.{u} m jTop).naturality φ) s.1 } :
      (Λ[m + 1, hornIdxTop] : SSet.{u}) ⟶ (prismRHBaseSub_s45.{u} m : SSet.{u})) ≫ u
  have h0_lt : (0 : Fin (m + 2)) < hornIdxTop := by
    simp only [Fin.lt_def, Fin.val_zero, hornIdxTop, m]; omega
  have hlt_last : hornIdxTop < Fin.last (m + 1) := by
    simp only [Fin.lt_def, Fin.val_last, hornIdxTop, m]; omega
  obtain ⟨lTop, hlTop⟩ := SSet.Quasicategory.hornFilling h0_lt hlt_last fHorn0
  let L0 : (prismRHFilt_s45.{u} m 0 : SSet.{u}) ⟶ A :=
    hpo0.desc u lTop hlTop
  have hL0_base : SSet.Subcomplex.homOfLE hle0 ≫ L0 = u := hpo0.inl_desc _ _ _
  have hstep : ∀ (c : ℕ), c ≤ m →
      ∃ L : (prismRHFilt_s45.{u} m c : SSet.{u}) ⟶ A,
        SSet.Subcomplex.homOfLE (show prismRHBaseSub_s45.{u} m ≤ prismRHFilt_s45.{u} m c from
          fun _ _ hp ↦ Or.inl hp) ≫ L = u := by
    intro c hc
    induction c with
    | zero => exact ⟨L0, hL0_base⟩
    | succ c ih =>
      obtain ⟨Lc, hLc_base⟩ := ih (by omega)
      let kVal : ℕ := m - 1 - c
      have hkVal : kVal = m - 1 - c := rfl
      let k : Fin (m + 1) := ⟨kVal, by omega⟩
      have hle_mid : prismRHFilt_s45.{u} m c ≤ prismRHMid_s45.{u} m c := fun _ _ hp ↦ Or.inl hp
      have hex_mid : ∃ Lm : (prismRHMid_s45.{u} m c : SSet.{u}) ⟶ A,
          SSet.Subcomplex.homOfLE hle_mid ≫ Lm = Lc := by
        by_cases hk0 : kVal = 0
        · have hEq : prismRHMid_s45.{u} m c = prismRHFilt_s45.{u} m c := by
            ext U p; constructor
            · rintro (hg | ⟨s, rfl⟩)
              · exact hg
              · refine Or.inl (Or.inr (Or.inr fun t ↦ ?_))
                change prismSliceSnd_s45 m (m - 1 - c) ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 1
                dsimp only [prismSliceSnd_s45]
                have : m - 1 - c = 0 := hk0
                rw [this]; simp
            · exact Or.inl
          let eMid : (prismRHMid_s45.{u} m c : SSet.{u}) ⟶ (prismRHFilt_s45.{u} m c : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p.1, hEq ▸ p.2⟩
              naturality := fun _ _ _ ↦ rfl }
          refine ⟨eMid ≫ Lc, ?_⟩
          have : SSet.Subcomplex.homOfLE hle_mid ≫ eMid = 𝟙 _ := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
          rw [← Category.assoc, this, Category.id_comp]
        · have hmem_mid_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{u}).obj U),
              (prismSlice_s45.{u} m kVal).app U s ∈ (prismRHMid_s45.{u} m c).obj U := fun s ↦
            Or.inr ⟨s, rfl⟩
          have hmem_mid_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{u}).obj U),
              (prismSlice_s45.{u} m kVal).app U s ∈ (prismRHFilt_s45.{u} m c).obj U ↔
                s ∈ (SSet.horn.{u} m (Fin.last m)).obj U := by
            intro U s; constructor
            · intro hp
              rcases hp with (hh | h0 | h1) | ⟨j, hj, s', hs'⟩
              · exact hh
              · rw [SSet.horn_obj]; intro hcov
                have hkin : k ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {Fin.last m} := by
                  rw [hcov]; trivial
                rcases hkin with ⟨t, ht⟩ | hlast
                · have h0t := h0 t
                  change prismSliceSnd_s45 m kVal ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 at h0t
                  have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = k := ht
                  rw [ht'] at h0t
                  dsimp only [prismSliceSnd_s45, k] at h0t
                  simp at h0t
                · have : kVal = m := congrArg Fin.val hlast; omega
              · rw [SSet.horn_obj]; intro hcov
                have h0in : (0 : Fin (m + 1)) ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {Fin.last m} := by
                  rw [hcov]; trivial
                rcases h0in with ⟨t, ht⟩ | hlast
                · have h1t := h1 t
                  change prismSliceSnd_s45 m kVal ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 1 at h1t
                  have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = 0 := ht
                  rw [ht'] at h1t
                  dsimp only [prismSliceSnd_s45] at h1t
                  have : (0 : ℕ) < kVal := by omega
                  simp [this] at h1t
                · have : (0 : ℕ) = m := congrArg Fin.val hlast; omega
              · rw [SSet.horn_obj]; intro hcov
                have hkin : k ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {Fin.last m} := by
                  rw [hcov]; trivial
                rcases hkin with ⟨t, ht⟩ | hlast
                · have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom t) hs'
                  have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom t) hs'
                  change prismShufFst_s45 m j ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
                    (SSet.stdSimplex.objEquiv s).toOrderHom t at h1
                  change prismShufSnd_s45 m j ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
                    prismSliceSnd_s45 m kVal ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h2
                  have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = k := ht
                  rw [ht'] at h1 h2
                  dsimp only [prismShufFst_s45, prismShufSnd_s45, prismSliceSnd_s45, k] at h1 h2
                  simp only [lt_self_iff_false, ↓reduceIte] at h2
                  split_ifs at h1 h2 with hle'
                  · exact absurd h2 (by decide)
                  · have hval : ((SSet.stdSimplex.objEquiv s').toOrderHom t).val - 1 = kVal :=
                      congrArg Fin.val h1
                    omega
                · have : kVal = m := congrArg Fin.val hlast; omega
            · intro hs; exact Or.inl (Or.inl hs)
          have hsurj_mid : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismRHMid_s45.{u} m c).obj U),
              p.1 ∉ (prismRHFilt_s45.{u} m c).obj U →
                ∃ s : (Δ[m] : SSet.{u}).obj U, (prismSlice_s45.{u} m kVal).app U s = p.1 := by
            intro U p hnot
            rcases p.2 with hg | ⟨s, hs⟩
            · exact absurd hg hnot
            · exact ⟨s, hs⟩
          have hpo_mid := isPushout_subcomplex_of_monic_cover_s45 hle_mid
            (SSet.horn.{u} m (Fin.last m)) (prismSlice_s45.{u} m kVal)
            (prismSlice_inj_s45 m kVal) hmem_mid_next hmem_mid_iff hsurj_mid
          let fHornMid : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ A :=
            ({ app := fun U ↦ TypeCat.ofHom fun s ↦
                 ⟨(prismSlice_s45.{u} m kVal).app U s.1, (hmem_mid_iff s.1).2 s.2⟩
               naturality := fun U V φ ↦ by
                 apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
                 exact ConcreteCategory.congr_hom ((prismSlice_s45.{u} m kVal).naturality φ) s.1 } :
              (Λ[m, Fin.last m] : SSet.{u}) ⟶ (prismRHFilt_s45.{u} m c : SSet.{u})) ≫ Lc
          have hfHornMid_eq : EdgeIsEquivalence (SSet.Edge.mk' (specialRightHornEdge fHornMid)) := by
            have hedge_eq : specialRightHornEdge fHornMid =
                u.app (op ⦋1⦌)
                  ⟨(SSet.stdSimplex.objEquiv.symm
                      (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨n + 1 + t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
                        fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩),
                    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)),
                    Or.inr (Or.inr (fun _ ↦ rfl))⟩ := by
              rw [← hLc_base]
              change Lc.app (op ⦋1⦌) _ = Lc.app (op ⦋1⦌) _
              congr 1; apply Subtype.ext
              apply Prod.ext
              · apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
              · apply SSet.stdSimplex.ext; intro t
                change prismSliceSnd_s45 m kVal ⟨n + 1 + t.val, _⟩ = 1
                dsimp only [prismSliceSnd_s45]
                have : ¬ (n + 1 + t.val < kVal) := by omega
                simp [this]
            rw [hedge_eq]; exact heq
          obtain ⟨lMid, hlMid⟩ := hasAllSpecialRightHornFillers_direct A n fHornMid hfHornMid_eq
          exact ⟨hpo_mid.desc Lc lMid hlMid.symm, hpo_mid.inl_desc _ _ _⟩
      obtain ⟨Lm, hLm_eq⟩ := hex_mid
      have hle_next : prismRHMid_s45.{u} m c ≤ prismRHFilt_s45.{u} m (c + 1) := by
        intro U p hp
        rcases hp with (hb | ⟨j, hj, s, rfl⟩) | ⟨s, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨j, by omega, s, rfl⟩
        · refine Or.inr ⟨k, by dsimp [k, kVal]; omega, (SSet.stdSimplex.δ k.castSucc).app U s, ?_⟩
          apply Prod.ext
          · apply SSet.stdSimplex.ext; intro t
            set x : Fin (m + 1) := (SSet.stdSimplex.objEquiv s).toOrderHom t
            change prismShufFst_s45 m k (k.castSucc.succAbove x) = x
            by_cases hx : x.val < kVal
            · have hlt : x.castSucc < k.castSucc := by simp only [Fin.lt_def, Fin.val_castSucc, k]; exact hx
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
              apply Fin.ext; dsimp only [prismShufFst_s45, k]
              have hle' : x.val ≤ kVal := by omega
              simp [hle']
            · have hle : k.castSucc ≤ x.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, k]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              apply Fin.ext; dsimp only [prismShufFst_s45, k]
              have hnot' : ¬ (x.val + 1 ≤ kVal) := by omega
              simp [hnot']
          · apply SSet.stdSimplex.ext; intro t
            set x : Fin (m + 1) := (SSet.stdSimplex.objEquiv s).toOrderHom t
            change prismShufSnd_s45 m k (k.castSucc.succAbove x) = prismSliceSnd_s45 m kVal x
            by_cases hx : x.val < kVal
            · have hlt : x.castSucc < k.castSucc := by simp only [Fin.lt_def, Fin.val_castSucc, k]; exact hx
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
              dsimp only [prismShufSnd_s45, prismSliceSnd_s45, k]
              have hle' : x.val ≤ kVal := by omega
              simp [hle', hx]
            · have hle : k.castSucc ≤ x.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, k]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              dsimp only [prismShufSnd_s45, prismSliceSnd_s45, k]
              have hnot' : ¬ (x.val + 1 ≤ kVal) := by omega
              simp [hnot', hx]
      have hmem_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m + 1] : SSet.{u}).obj U),
          (prismShuf_s45.{u} m k).app U s ∈ (prismRHFilt_s45.{u} m (c + 1)).obj U := fun s ↦
        Or.inr ⟨k, by dsimp [k, kVal]; omega, s, rfl⟩
      have hmem_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m + 1] : SSet.{u}).obj U),
          (prismShuf_s45.{u} m k).app U s ∈ (prismRHMid_s45.{u} m c).obj U ↔
            s ∈ (SSet.horn.{u} (m + 1) (Fin.last (m + 1))).obj U := by
        intro U s; constructor
        · intro hp
          rw [SSet.horn_obj]; intro hcov
          have hmem_lt : ∀ (a : Fin (m + 2)), a.val ≤ m →
              a ∈ Set.range (SSet.stdSimplex.asOrderHom s) := by
            intro a ha
            have hain : a ∈ Set.range (SSet.stdSimplex.asOrderHom s) ∪ {Fin.last (m + 1)} := by
              rw [hcov]; trivial
            rcases hain with h | hlast
            · exact h
            · exfalso; have : a.val = m + 1 := congrArg Fin.val hlast; omega
          have hk_le : kVal + 1 ≤ m := by omega
          obtain ⟨tk, htk⟩ := hmem_lt ⟨kVal, by omega⟩ (show (⟨kVal, by omega⟩ : Fin (m + 2)).val ≤ m by dsimp; omega)
          obtain ⟨tk1, htk1⟩ := hmem_lt ⟨kVal + 1, by omega⟩ (show (⟨kVal + 1, by omega⟩ : Fin (m + 2)).val ≤ m by dsimp; omega)
          rcases hp with ((hh | h0 | h1) | ⟨j, hj, s', hs'⟩) | ⟨s', hs'⟩
          · rw [SSet.horn_obj] at hh; apply hh
            ext b; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
            by_cases hbm : b = Fin.last m
            · exact Or.inr hbm
            · left
              have hblt : b.val < m := by
                have := b.isLt; have : b.val ≠ m := fun h ↦ hbm (Fin.ext h); omega
              by_cases hbk : b.val ≤ kVal
              · obtain ⟨t, ht⟩ := hmem_lt ⟨b.val, by omega⟩ (show (⟨b.val, by omega⟩ : Fin (m + 2)).val ≤ m by dsimp; omega)
                refine ⟨t, ?_⟩
                change prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t) = b
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = ⟨b.val, by dsimp [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShufFst_s45, k]; simp [hbk]
              · obtain ⟨t, ht⟩ := hmem_lt ⟨b.val + 1, by omega⟩ (show (⟨b.val + 1, by omega⟩ : Fin (m + 2)).val ≤ m by dsimp; omega)
                refine ⟨t, ?_⟩
                change prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t) = b
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = ⟨b.val + 1, by dsimp [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShufFst_s45, k]
                have : ¬ (b.val + 1 ≤ kVal) := by omega
                simp [this]
          · have h0t := h0 tk1
            change prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk1) = 0 at h0t
            have htk1' : (SSet.stdSimplex.objEquiv s).toOrderHom tk1 = ⟨kVal + 1, by dsimp [SimplexCategory.len_mk]; omega⟩ := htk1
            rw [htk1'] at h0t; dsimp only [prismShufSnd_s45, k] at h0t
            have : ¬ (kVal + 1 ≤ kVal) := by omega
            simp [this] at h0t
          · have h1t := h1 tk
            change prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk) = 1 at h1t
            have htk' : (SSet.stdSimplex.objEquiv s).toOrderHom tk = ⟨kVal, by dsimp [SimplexCategory.len_mk]; omega⟩ := htk
            rw [htk'] at h1t; dsimp only [prismShufSnd_s45, k] at h1t; simp at h1t
          · have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom tk1) hs'
            have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom tk1) hs'
            change prismShufFst_s45 m j ((SSet.stdSimplex.objEquiv s').toOrderHom tk1) =
              prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk1) at h1
            change prismShufSnd_s45 m j ((SSet.stdSimplex.objEquiv s').toOrderHom tk1) =
              prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk1) at h2
            have htk1' : (SSet.stdSimplex.objEquiv s).toOrderHom tk1 = ⟨kVal + 1, by dsimp [SimplexCategory.len_mk]; omega⟩ := htk1
            rw [htk1'] at h1 h2
            dsimp only [prismShufFst_s45, prismShufSnd_s45, k] at h1 h2
            have hnotle : ¬ (kVal + 1 ≤ kVal) := by omega
            simp only [hnotle, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
            by_cases hjle : ((SSet.stdSimplex.objEquiv s').toOrderHom tk1).val ≤ j.val
            · simp only [hjle, ↓reduceIte] at h2; exact absurd h2 (by decide)
            · simp only [hjle] at h1
              have hval : ((SSet.stdSimplex.objEquiv s').toOrderHom tk1).val - 1 = kVal :=
                congrArg Fin.val h1
              omega
          · have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom tk) hs'
            have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom tk) hs'
            change (SSet.stdSimplex.objEquiv s').toOrderHom tk =
              prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk) at h1
            change prismSliceSnd_s45 m kVal ((SSet.stdSimplex.objEquiv s').toOrderHom tk) =
              prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom tk) at h2
            have htk' : (SSet.stdSimplex.objEquiv s).toOrderHom tk = ⟨kVal, by dsimp [SimplexCategory.len_mk]; omega⟩ := htk
            rw [htk'] at h1 h2
            dsimp only [prismShufFst_s45, prismShufSnd_s45, k] at h1 h2
            simp only [le_refl, ↓reduceIte] at h1 h2
            rw [h1] at h2
            dsimp only [prismSliceSnd_s45] at h2
            simp at h2
        · intro hs
          rw [SSet.horn_obj] at hs
          have hex : ∃ a : Fin (m + 2), a ≠ Fin.last (m + 1) ∧
              a ∉ Set.range (SSet.stdSimplex.asOrderHom s) := by
            by_contra hall; push Not at hall; apply hs
            ext a; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
            by_cases ha : a = Fin.last (m + 1)
            · exact Or.inr ha
            · exact Or.inl (hall a ha)
          rcases hex with ⟨a, hane, hanot⟩
          have halt : a.val ≤ m := by
            have := a.isLt
            have : a.val ≠ m + 1 := fun h ↦ hane (Fin.ext h)
            omega
          by_cases hak : a.val < kVal
          · refine Or.inl (Or.inl (Or.inl ?_))
            rw [SSet.horn_obj]; intro hcov
            have hain : (⟨a.val, by omega⟩ : Fin (m + 1)) ∈
                Set.range (SSet.stdSimplex.asOrderHom ((prismShuf_s45.{u} m k).app U s).1) ∪
                  {Fin.last m} := by rw [hcov]; trivial
            rcases hain with ⟨t, ht⟩ | hlast
            · apply hanot; refine ⟨t, ?_⟩
              change prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t) = ⟨a.val, by omega⟩ at ht
              have ht' := congrArg Fin.val ht
              dsimp only [prismShufFst_s45, k] at ht'
              apply Fin.ext
              change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val
              split_ifs at ht' with hle' <;> dsimp only at ht' <;> omega
            · have : a.val = m := congrArg Fin.val hlast; omega
          · by_cases haeq : a.val = kVal
            · refine Or.inr ⟨((prismShuf_s45.{u} m k).app U s).1, ?_⟩
              apply Prod.ext
              · rfl
              · apply SSet.stdSimplex.ext; intro t
                change prismSliceSnd_s45 m kVal
                    (prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t)) =
                  prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t)
                have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ kVal := by
                  intro h; apply hanot; exact ⟨t, Fin.ext (h.trans haeq.symm)⟩
                dsimp only [prismSliceSnd_s45, prismShufFst_s45, prismShufSnd_s45, k]
                by_cases h1 : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal
                · have hlt : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val < kVal := by omega
                  simp [h1, hlt]
                · have hnotlt : ¬ (((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1 < kVal) := by omega
                  simp [h1, hnotlt]
            · by_cases haeq1 : a.val = kVal + 1
              · refine Or.inl (Or.inr ⟨⟨kVal + 1, by omega⟩, by dsimp; omega, s, ?_⟩)
                apply Prod.ext
                · apply SSet.stdSimplex.ext; intro t
                  change prismShufFst_s45 m ⟨kVal + 1, by omega⟩ ((SSet.stdSimplex.objEquiv s).toOrderHom t) =
                    prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t)
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ kVal + 1 := by
                    intro h; apply hanot; exact ⟨t, Fin.ext (h.trans haeq1.symm)⟩
                  dsimp only [prismShufFst_s45, k]
                  apply Fin.ext
                  by_cases h1 : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal
                  · have h2 : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal + 1 := by omega
                    simp [h1, h2]
                  · have h2 : ¬ (((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal + 1) := by omega
                    simp [h1, h2]
                · apply SSet.stdSimplex.ext; intro t
                  change prismShufSnd_s45 m ⟨kVal + 1, by omega⟩ ((SSet.stdSimplex.objEquiv s).toOrderHom t) =
                    prismShufSnd_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t)
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ kVal + 1 := by
                    intro h; apply hanot; exact ⟨t, Fin.ext (h.trans haeq1.symm)⟩
                  dsimp only [prismShufSnd_s45, k]
                  by_cases h1 : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal
                  · have h2 : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal + 1 := by omega
                    simp [h1, h2]
                  · have h2 : ¬ (((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ kVal + 1) := by omega
                    simp [h1, h2]
              · refine Or.inl (Or.inl (Or.inl ?_))
                rw [SSet.horn_obj]; intro hcov
                have hain : (⟨a.val - 1, by omega⟩ : Fin (m + 1)) ∈
                    Set.range (SSet.stdSimplex.asOrderHom ((prismShuf_s45.{u} m k).app U s).1) ∪
                      {Fin.last m} := by rw [hcov]; trivial
                rcases hain with ⟨t, ht⟩ | hlast
                · apply hanot; refine ⟨t, ?_⟩
                  change prismShufFst_s45 m k ((SSet.stdSimplex.objEquiv s).toOrderHom t) =
                    ⟨a.val - 1, by omega⟩ at ht
                  have ht' := congrArg Fin.val ht
                  dsimp only [prismShufFst_s45, k] at ht'
                  apply Fin.ext
                  change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val
                  split_ifs at ht' with hle' <;> dsimp only at ht' <;> omega
                · have : a.val - 1 = m := congrArg Fin.val hlast; omega
      have hsurj_next : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismRHFilt_s45.{u} m (c + 1)).obj U),
          p.1 ∉ (prismRHMid_s45.{u} m c).obj U →
            ∃ s : (Δ[m + 1] : SSet.{u}).obj U, (prismShuf_s45.{u} m k).app U s = p.1 := by
        intro U p hnot
        rcases p.2 with hb | ⟨j, hj, s, hs⟩
        · exact absurd (Or.inl (Or.inl hb)) hnot
        · by_cases hjk : j = k
          · exact ⟨s, hjk ▸ hs⟩
          · exfalso; apply hnot
            have : m ≤ j.val + c := by
              have : j.val ≠ kVal := fun h ↦ hjk (Fin.ext h)
              omega
            exact Or.inl (Or.inr ⟨j, this, s, hs⟩)
      have hpo_next := isPushout_subcomplex_of_monic_cover_s45 hle_next
        (SSet.horn.{u} (m + 1) (Fin.last (m + 1))) (prismShuf_s45.{u} m k)
        (prismShuf_inj_s45 m k) hmem_next hmem_iff hsurj_next
      let fHornNext : (Λ[n + 3, Fin.last (n + 3)] : SSet.{u}) ⟶ A :=
        ({ app := fun U ↦ TypeCat.ofHom fun s ↦
             ⟨(prismShuf_s45.{u} m k).app U s.1, (hmem_iff s.1).2 s.2⟩
           naturality := fun U V φ ↦ by
             apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
             exact ConcreteCategory.congr_hom ((prismShuf_s45.{u} m k).naturality φ) s.1 } :
          (Λ[m + 1, Fin.last (m + 1)] : SSet.{u}) ⟶ (prismRHMid_s45.{u} m c : SSet.{u})) ≫ Lm
      have hfHornNext_eq : EdgeIsEquivalence (SSet.Edge.mk' (specialRightHornEdge fHornNext)) := by
        have hedge_eq : specialRightHornEdge fHornNext =
            u.app (op ⦋1⦌)
              ⟨(SSet.stdSimplex.objEquiv.symm
                  (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨n + 1 + t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
                    fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩),
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)),
                Or.inr (Or.inr (fun _ ↦ rfl))⟩ := by
          rw [← hLc_base, ← hLm_eq]
          change Lm.app (op ⦋1⦌) _ = Lm.app (op ⦋1⦌) _
          congr 1; apply Subtype.ext
          apply Prod.ext
          · apply SSet.stdSimplex.ext; intro t
            change prismShufFst_s45 m k ⟨n + 2 + t.val, _⟩ = ⟨n + 1 + t.val, _⟩
            dsimp only [prismShufFst_s45, k]
            have : ¬ (n + 2 + t.val ≤ kVal) := by omega
            simp [this]
          · apply SSet.stdSimplex.ext; intro t
            change prismShufSnd_s45 m k ⟨n + 2 + t.val, _⟩ = 1
            dsimp only [prismShufSnd_s45, k]
            have : ¬ (n + 2 + t.val ≤ kVal) := by omega
            simp [this]
        rw [hedge_eq]; exact heq
      obtain ⟨lNext, hlNext⟩ := hasAllSpecialRightHornFillers_direct A (n + 1) fHornNext hfHornNext_eq
      let Lnext : (prismRHFilt_s45.{u} m (c + 1) : SSet.{u}) ⟶ A :=
        hpo_next.desc Lm lNext hlNext.symm
      refine ⟨Lnext, ?_⟩
      have hcomp : SSet.Subcomplex.homOfLE (show prismRHBaseSub_s45.{u} m ≤ prismRHFilt_s45.{u} m (c + 1) from
            fun _ _ hp ↦ Or.inl hp) =
          SSet.Subcomplex.homOfLE (show prismRHBaseSub_s45.{u} m ≤ prismRHFilt_s45.{u} m c from
            fun _ _ hp ↦ Or.inl hp) ≫
            SSet.Subcomplex.homOfLE hle_mid ≫ SSet.Subcomplex.homOfLE hle_next := rfl
      rw [hcomp, Category.assoc, Category.assoc, hpo_next.inl_desc, hLm_eq, hLc_base]
  obtain ⟨Ltop, hLtop_base⟩ := hstep m le_rfl
  have hfilt_top : prismRHFilt_s45.{u} m m = ⊤ := by
    ext U p; constructor
    · intro _; trivial
    · intro _
      by_cases h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
      · exact Or.inl (Or.inr (Or.inl h0))
      · by_cases h1 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1
        · exact Or.inl (Or.inr (Or.inr h1))
        · push Not at h0 h1
          let S0 : Finset (Fin (U.unop.len + 1)) :=
            Finset.univ.filter fun t ↦ (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
          have hS0 : S0.Nonempty := by
            rcases h1 with ⟨t, ht⟩
            refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            have := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
            have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val ≠ 1 := fun h ↦ ht (Fin.ext h)
            exact Fin.ext (by dsimp only [SimplexCategory.len_mk] at this; simp only [Fin.val_zero]; omega)
          let tMax : Fin (U.unop.len + 1) := S0.max' hS0
          have htMax0 : (SSet.stdSimplex.objEquiv p.2).toOrderHom tMax = 0 :=
            (Finset.mem_filter.1 (Finset.max'_mem S0 hS0)).2
          let j : Fin (m + 1) := (SSet.stdSimplex.objEquiv p.1).toOrderHom tMax
          refine Or.inr ⟨j, by omega, ?_⟩
          let sFun : Fin (U.unop.len + 1) → Fin (m + 2) := fun t ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val, by
                have := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at this; omega⟩
            else
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1, by
                have := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at this; omega⟩
          have hsMono : Monotone sFun := by
            intro a b hab
            dsimp only [sFun]
            have h1ab : ((SSet.stdSimplex.objEquiv p.1).toOrderHom a).val ≤
                ((SSet.stdSimplex.objEquiv p.1).toOrderHom b).val :=
              Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
            have h2ab : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≤
                ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).val :=
              Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)
            split_ifs with ha hb hb
            · exact h1ab
            · simp only [Fin.le_def]; omega
            · exfalso
              have hbv : ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).val = 0 := congrArg Fin.val hb
              have hav : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val = 0 := by omega
              exact ha (Fin.ext hav)
            · simp only [Fin.le_def]; omega
          refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨sFun, hsMono⟩), ?_⟩
          apply Prod.ext
          · apply SSet.stdSimplex.ext; intro t
            change prismShufFst_s45 m j (sFun t) = (SSet.stdSimplex.objEquiv p.1).toOrderHom t
            dsimp only [prismShufFst_s45, sFun]
            by_cases ht0 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Finset.le_max' S0 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle)
              simp [ht0, hjle]
            · have hlt : tMax < t := by
                by_contra hle; push Not at hle
                have h2le := Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle)
                have h0' : ((SSet.stdSimplex.objEquiv p.2).toOrderHom tMax).val = 0 := congrArg Fin.val htMax0
                exact ht0 (Fin.ext (by omega))
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt hlt))
              have hnotle : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              simp [ht0, hnotle]
          · apply SSet.stdSimplex.ext; intro t
            change prismShufSnd_s45 m j (sFun t) = (SSet.stdSimplex.objEquiv p.2).toOrderHom t
            dsimp only [prismShufSnd_s45, sFun]
            by_cases ht0 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Finset.le_max' S0 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle)
              simp [ht0, hjle]
            · have hlt : tMax < t := by
                by_contra hle; push Not at hle
                have h2le := Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle)
                have h0' : ((SSet.stdSimplex.objEquiv p.2).toOrderHom tMax).val = 0 := congrArg Fin.val htMax0
                exact ht0 (Fin.ext (by omega))
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                Fin.le_def.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt hlt))
              have hnotle : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              have ht1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1 := Fin.eq_one_of_ne_zero _ ht0
              simp [hnotle, ht1]
  let eTop : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (prismRHFilt_s45.{u} m m : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p, hfilt_top.symm ▸ trivial⟩
      naturality := fun _ _ _ ↦ rfl }
  refine ⟨eTop ≫ Ltop, ?_⟩
  rw [← Category.assoc]
  exact hLtop_base

private def prismLHBaseSub_s45 (m : ℕ) :
    SSet.Subcomplex ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p.1 ∈ (SSet.horn.{u} m (0 : Fin (m + 1))).obj U ∨
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1) }
  map {_U _V} φ _p hp := by
    rcases hp with hh | h0 | h1
    · exact Or.inl ((SSet.horn.{u} m (0 : Fin (m + 1))).map φ hh)
    · exact Or.inr (Or.inl (fun t ↦ h0 (φ.unop.toOrderHom t)))
    · exact Or.inr (Or.inr (fun t ↦ h1 (φ.unop.toOrderHom t)))



private lemma edgeIsEquivalence_mk'_of_eq_s45 {X : SSet.{u}} {x y : X _⦋0⦌}
    {e : SSet.Edge x y} (he : EdgeIsEquivalence e) {e' : X _⦋1⦌} (h : e.edge = e') :
    EdgeIsEquivalence (SSet.Edge.mk' e') := by
  subst h
  rcases e with ⟨edge, rfl, rfl⟩
  exact he

private lemma sset_tensor_map_eq_s45 {X Y : SSet.{u}} {U V : SimplexCategoryᵒᵖ}
    (φ : U ⟶ V) (p : (X ⊗ Y).obj U) :
    (X ⊗ Y).map φ p = (X.map φ p.1, Y.map φ p.2) := rfl

private lemma whiskerLeft_braiding_app_s45 {X Y Z W : SSet.{u}}
    (i : X ⟶ Y) (H : Y ⊗ Z ⟶ W) {U : SimplexCategoryᵒᵖ} (z : Z.obj U) (x : X.obj U) :
    ((Z ◁ i) ≫ (β_ Z Y).hom ≫ H).app U (z, x) = H.app U (i.app U x, z) := rfl

private lemma braiding_comp_app_s45 {X Y W : SSet.{u}} (H : Y ⊗ X ⟶ W)
    {U : SimplexCategoryᵒᵖ} (x : X.obj U) (y : Y.obj U) :
    ((β_ X Y).hom ≫ H).app U (x, y) = H.app U (y, x) := rfl

private lemma uncurry_const0_eq_eval₀_s45 {X A : SSet.{u}}
    (f : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (MonoidalClosed.uncurry f).app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), x) =
      (f ≫ internalHomEdgeEval₀ A).app U x := rfl

private lemma uncurry_const1_eq_eval₁_s45 {X A : SSet.{u}}
    (f : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (MonoidalClosed.uncurry f).app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), x) =
      (f ≫ internalHomEdgeEval₁ A).app U x := rfl

private lemma uncurry_const0_eq_of_comp_eval₀_s45 {n : ℕ} {i : Fin (n + 3)} {A : SSet.{u}}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (h : f ≫ internalHomEdgeEval₀ A = (SSet.horn (n + 2) i).ι ≫ g)
    {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, i] : SSet.{u}).obj U) :
    (MonoidalClosed.uncurry f).app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) =
      g.app U s.1 := by
  rw [uncurry_const0_eq_eval₀_s45, h]; rfl

private lemma uncurry_const1_eq_of_comp_eval₁_s45 {n : ℕ} {i : Fin (n + 3)} {A : SSet.{u}}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (h : f ≫ internalHomEdgeEval₁ A = (SSet.horn (n + 2) i).ι ≫ g)
    {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, i] : SSet.{u}).obj U) :
    (MonoidalClosed.uncurry f).app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) =
      g.app U s.1 := by
  rw [uncurry_const1_eq_eval₁_s45, h]; rfl

private def revFin_s45 (k : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[k] : SSet.{u}).obj U) : (Δ[k] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun t ↦ ((SSet.stdSimplex.objEquiv s).toOrderHom t.rev).rev,
        fun _ _ hab ↦ Fin.rev_le_rev.2
          ((SSet.stdSimplex.objEquiv s).toOrderHom.monotone (Fin.rev_le_rev.2 hab))⟩)

private def prismLHEdge_s45 (n : ℕ) :
    (prismLHBaseSub_s45.{u} (n + 2) : SSet.{u}).obj (op ⦋1⦌) :=
  ⟨(SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
        fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)),
    Or.inr (Or.inl (fun _ ↦ rfl))⟩

set_option maxHeartbeats 800000 in
private lemma prismLeftHorn_fill_of_firstEdgeEquiv_s45
    {A : SSet.{u}} [SSet.Quasicategory A] (n : ℕ)
    (u : (prismLHBaseSub_s45.{u} (n + 2) : SSet.{u}) ⟶ A)
    (heq : EdgeIsEquivalence (SSet.Edge.mk' (u.app (op ⦋1⦌) (prismLHEdge_s45.{u} n)))) :
    ∃ H : (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A,
      (prismLHBaseSub_s45.{u} (n + 2)).ι ≫ H = u := by
  let m := n + 2
  have hm : m = n + 2 := rfl
  let revFin := @revFin_s45.{u}
  have hrev_inv : ∀ (k : ℕ) {U : SimplexCategoryᵒᵖ} (s : (Δ[k] : SSet.{u}).obj U),
      revFin k (revFin k s) = s := by
    intro k U s; apply SSet.stdSimplex.ext; intro t
    change (((SSet.stdSimplex.objEquiv s).toOrderHom t.rev.rev).rev).rev =
      (SSet.stdSimplex.objEquiv s).toOrderHom t
    simp
  have hrev_nat : ∀ (k : ℕ) {U V : SimplexCategoryᵒᵖ} (φ : U ⟶ V) (s : (Δ[k] : SSet.{u}).obj U),
      revFin k ((Δ[k] : SSet.{u}).map φ s) =
        (Δ[k] : SSet.{u}).map (SimplexCategory.rev.map φ.unop).op (revFin k s) := by
    intro k U V φ s; apply SSet.stdSimplex.ext; intro t
    change ((SSet.stdSimplex.objEquiv s).toOrderHom (φ.unop.toOrderHom t.rev)).rev =
      ((SSet.stdSimplex.objEquiv s).toOrderHom ((SimplexCategory.rev.map φ.unop).toOrderHom t).rev).rev
    congr 2
    change φ.unop.toOrderHom t.rev = ((φ.unop.toOrderHom t.rev).rev).rev
    simp
  have hrev_horn : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[m] : SSet.{u}).obj U),
      s ∈ (SSet.horn.{u} m (Fin.last m)).obj U →
        revFin m s ∈ (SSet.horn.{u} m (0 : Fin (m + 1))).obj U := by
    intro U s hs
    rw [SSet.horn_obj] at hs ⊢
    intro hcov; apply hs
    ext a; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
    have harev : a.rev ∈ Set.range (SSet.stdSimplex.asOrderHom (revFin m s)) ∪ {0} := by
      rw [hcov]; trivial
    rcases harev with ⟨t, ht⟩ | h0
    · left; refine ⟨t.rev, ?_⟩
      have ht' : ((SSet.stdSimplex.objEquiv s).toOrderHom t.rev).rev = a.rev := ht
      exact Fin.rev_injective ht'
    · right
      have : a.rev = (Fin.last m).rev := h0.trans (by ext; simp [Fin.rev])
      exact Fin.rev_injective this
  have hrev_base : ∀ {U : SimplexCategoryᵒᵖ}
      (p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U),
      p ∈ (prismRHBaseSub_s45.{u} m).obj U →
        (revFin m p.1, revFin 1 p.2) ∈ (prismLHBaseSub_s45.{u} m).obj U := by
    intro U p hp
    rcases hp with hh | h0 | h1
    · exact Or.inl (hrev_horn p.1 hh)
    · refine Or.inr (Or.inr fun t ↦ ?_)
      change ((SSet.stdSimplex.objEquiv p.2).toOrderHom t.rev).rev = 1
      rw [h0 t.rev]; rfl
    · refine Or.inr (Or.inl fun t ↦ ?_)
      change ((SSet.stdSimplex.objEquiv p.2).toOrderHom t.rev).rev = 0
      rw [h1 t.rev]; rfl
  obtain ⟨uOp, huOp_app⟩ : ∃ uOp : (prismRHBaseSub_s45.{u} m : SSet.{u}) ⟶ A.op,
      ∀ (U : SimplexCategoryᵒᵖ) (p : (prismRHBaseSub_s45.{u} m : SSet.{u}).obj U),
        uOp.app U p = SSet.opObjEquiv.symm (u.app U ⟨(revFin m p.1.1, revFin 1 p.1.2), hrev_base p.1 p.2⟩) :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.opObjEquiv.symm (u.app U ⟨(revFin m p.1.1, revFin 1 p.1.2), hrev_base p.1 p.2⟩)
       naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply SSet.opObjEquiv.injective
        let qU : (prismLHBaseSub_s45.{u} m : SSet.{u}).obj (op (SimplexCategory.rev.obj U.unop)) :=
          ⟨(revFin m p.1.1, revFin 1 p.1.2), hrev_base p.1 p.2⟩
        have hnat := ConcreteCategory.congr_hom
          (u.naturality (SimplexCategory.rev.map φ.unop).op) qU
        have harg : (⟨(revFin m (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p.1).1,
            revFin 1 (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p.1).2),
            hrev_base _ ((prismRHBaseSub_s45.{u} m).map φ p.2)⟩ :
            (prismLHBaseSub_s45.{u} m : SSet.{u}).obj (op (SimplexCategory.rev.obj V.unop))) =
            (prismLHBaseSub_s45.{u} m : SSet.{u}).map (SimplexCategory.rev.map φ.unop).op qU := by
          apply Subtype.ext
          change (revFin m (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p.1).1,
              revFin 1 (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p.1).2) =
            ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.rev.map φ.unop).op qU.1
          rw [sset_tensor_map_eq_s45, sset_tensor_map_eq_s45]
          exact Prod.ext (hrev_nat m φ p.1.1) (hrev_nat 1 φ p.1.2)
        exact (congrArg (u.app V) harg).trans hnat }, fun _ _ ↦ rfl⟩
  have huOp_eq : EdgeIsEquivalence (SSet.Edge.mk' (uOp.app (op ⦋1⦌) (prismRHEdge_s45.{u} n))) := by
    have hEqEdge : uOp.app (op ⦋1⦌) (prismRHEdge_s45.{u} n) =
        SSet.opObjEquiv.symm (u.app (op ⦋1⦌) (prismLHEdge_s45.{u} n)) := by
      rw [huOp_app]
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      congr 1; apply Subtype.ext
      apply Prod.ext
      · apply SSet.stdSimplex.ext; intro t
        change ((⟨n + 1 + t.rev.val, _⟩ : Fin (m + 1)).rev) = (⟨t.val, _⟩ : Fin (m + 1))
        fin_cases t <;> apply Fin.ext <;> simp [Fin.rev, m]
      · apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
    rw [hEqEdge]
    exact edgeIsEquivalence_mk'_of_eq_s45 heq.op rfl
  obtain ⟨HOp, hHOp⟩ := prismRightHorn_fill_of_lastEdgeEquiv_s45 n uOp huOp_eq
  obtain ⟨H, hH_app⟩ : ∃ H : (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A,
      ∀ (U : SimplexCategoryᵒᵖ) (p : ((Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U),
        H.app U p = SSet.opObjEquiv (HOp.app U (revFin m p.1, revFin 1 p.2)) :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.opObjEquiv (HOp.app U (revFin m p.1, revFin 1 p.2))
       naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let qU : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op (SimplexCategory.rev.obj U.unop)) :=
          (revFin m p.1, revFin 1 p.2)
        have hnat := ConcreteCategory.congr_hom
          (HOp.naturality (SimplexCategory.rev.map φ.unop).op) qU
        have hrev_p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map
            (SimplexCategory.rev.map φ.unop).op qU =
            (revFin m (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p).1,
             revFin 1 (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p).2) := by
          rw [sset_tensor_map_eq_s45, sset_tensor_map_eq_s45]
          exact Prod.ext (hrev_nat m φ p.1).symm (hrev_nat 1 φ p.2).symm
        have hnat' : SSet.opObjEquiv (HOp.app V
            (revFin m (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p).1,
             revFin 1 (((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ p).2)) =
            SSet.opObjEquiv (A.op.map (SimplexCategory.rev.map φ.unop).op (HOp.app U qU)) := by
          rw [← hrev_p]; exact congrArg SSet.opObjEquiv hnat
        refine hnat'.trans ?_
        change A.map (SimplexCategory.rev.map (SimplexCategory.rev.map φ.unop)).op _ = A.map φ _
        have hrev2 : SimplexCategory.rev.map (SimplexCategory.rev.map φ.unop) = φ.unop := by
          ext t
          change (((φ.unop.toOrderHom t.rev.rev).rev).rev).val = (φ.unop.toOrderHom t).val
          simp
        rw [hrev2]; rfl }, fun _ _ ↦ rfl⟩
  refine ⟨H, ?_⟩
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
  have hmemRH : (revFin m p.1.1, revFin 1 p.1.2) ∈ (prismRHBaseSub_s45.{u} m).obj U := by
    rcases p.2 with hh | h0 | h1
    · left
      rw [SSet.horn_obj] at hh ⊢; intro hcov; apply hh
      ext a; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff]
      have harev : a.rev ∈ Set.range (SSet.stdSimplex.asOrderHom (revFin m p.1.1)) ∪ {Fin.last m} := by
        rw [hcov]; trivial
      rcases harev with ⟨t, ht⟩ | hlast
      · left; refine ⟨t.rev, ?_⟩
        exact Fin.rev_injective ht
      · right
        have : a.rev = (0 : Fin (m + 1)).rev := hlast.trans (by ext; simp [Fin.rev])
        exact Fin.rev_injective this
    · refine Or.inr (Or.inr fun t ↦ ?_)
      change ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t.rev).rev = 1
      rw [h0 t.rev]; rfl
    · refine Or.inr (Or.inl fun t ↦ ?_)
      change ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom t.rev).rev = 0
      rw [h1 t.rev]; rfl
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hHOp U)
    ⟨(revFin m p.1.1, revFin 1 p.1.2), hmemRH⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    show (prismLHBaseSub_s45.{u} (n + 2)).ι.app U p = p.1 from rfl, hH_app]
  rw [show HOp.app U (revFin m p.1.1, revFin 1 p.1.2) =
      uOp.app U ⟨(revFin m p.1.1, revFin 1 p.1.2), hmemRH⟩ from h1, huOp_app, Equiv.apply_symm_apply]
  congr 1; apply Subtype.ext
  exact Prod.ext (hrev_inv m p.1.1) (hrev_inv 1 p.1.2)


private lemma curry_comp_internalHomEdgeEval₀_s45 {X A : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ X ⟶ A) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (MonoidalClosed.curry f ≫ internalHomEdgeEval₀ A).app U x =
      f.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), x) := by
  have h : MonoidalClosed.curry f ≫ internalHomEdgeEval₀ A =
      (λ_ X).inv ≫ (((SSet.unitHomEquiv _).symm stdSimplex1Vertex0.{u}) ▷ X) ≫ f := by
    unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
    have hnat : MonoidalClosed.curry f ≫ (λ_ ((ihom (Δ[1] : SSet.{u})).obj A)).inv =
        (λ_ X).inv ≫ ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry f) := by
      exact (CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality (MonoidalClosed.curry f)).symm
    rw [← Category.assoc, hnat, Category.assoc]
    congr 1
    rw [CategoryTheory.MonoidalCategory.tensorHom_id, ← Category.assoc,
      CategoryTheory.MonoidalCategory.whisker_exchange, Category.assoc]
    have hunc : ((Δ[1] : SSet.{u}) ◁ MonoidalClosed.curry f) ≫ (ihom.ev (Δ[1] : SSet.{u})).app A = f := by
      simp
    rw [hunc]
  rw [h]; rfl

private lemma curry_comp_internalHomEdgeEval₁_s45 {X A : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ X ⟶ A) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (MonoidalClosed.curry f ≫ internalHomEdgeEval₁ A).app U x =
      f.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), x) := by
  have h : MonoidalClosed.curry f ≫ internalHomEdgeEval₁ A =
      (λ_ X).inv ≫ (((SSet.unitHomEquiv _).symm stdSimplex1Vertex1.{u}) ▷ X) ≫ f := by
    unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex
    have hnat : MonoidalClosed.curry f ≫ (λ_ ((ihom (Δ[1] : SSet.{u})).obj A)).inv =
        (λ_ X).inv ≫ ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry f) := by
      exact (CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality (MonoidalClosed.curry f)).symm
    rw [← Category.assoc, hnat, Category.assoc]
    congr 1
    rw [CategoryTheory.MonoidalCategory.tensorHom_id, ← Category.assoc,
      CategoryTheory.MonoidalCategory.whisker_exchange, Category.assoc]
    have hunc : ((Δ[1] : SSet.{u}) ◁ MonoidalClosed.curry f) ≫ (ihom.ev (Δ[1] : SSet.{u})).app A = f := by
      simp
    rw [hunc]
  rw [h]; rfl

private lemma internalHomEvaluationAtVertex_delta0_isIso_s45 (A : SSet.{u}) :
    IsIso (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
  let inv : A ⟶ (ihom (Δ[0] : SSet.{u})).obj A :=
    MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) A)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, a⟩
    have hs : s = (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      apply SSet.stdSimplex.ext; intro j; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hs]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    change (MonoidalClosed.uncurry inv).app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), a) = a
    rw [MonoidalClosed.uncurry_curry]; rfl

private lemma pre_delta0_comp_eval_s45 (A : SSet.{u}) :
    ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = internalHomEdgeEval₁ A := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro h; rfl

private lemma pullbackCornerHom_isPullback_s45 (A : SSet.{u}) :
    IsPullback
      ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A)
      ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) :=
  ((MonoidalClosed.internalHom.flip.obj A).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip

private lemma yonedaEquiv_stdSimplex_δ_comp_s45 {X : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  have hnat := NatTrans.naturality_apply f (SimplexCategory.δ i).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  rw [SSet.yonedaEquiv_comp]
  exact hnat.symm

private lemma yonedaEquiv_stdSimplex_σ_comp_s45 {X : SSet.{u}} {n : ℕ}
    (i : Fin (n + 1)) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    X.σ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.σ i ≫ f) := by
  have hnat := NatTrans.naturality_apply f (SimplexCategory.σ i).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  rw [SSet.yonedaEquiv_comp]
  exact hnat.symm

open Classical in
private noncomputable def prismRHGlue_s45 {A : SSet.{u}} (n : ℕ)
    (fR_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ A)
    (g g₁ : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfR_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g.app U s.1)
    (hfR_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g₁.app U s.1) :
    (prismRHBaseSub_s45.{u} (n + 2) : SSet.{u}) ⟶ A where
  app U := TypeCat.ofHom fun p ↦
    if hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U then
      fR_unc.app U (p.1.2, ⟨p.1.1, hh⟩)
    else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
      g.app U p.1.1
    else
      g₁.app U p.1.1
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro p
    have hconst0 : ∀ {W : SimplexCategoryᵒᵖ} (q : (Δ[1] : SSet.{u}).obj W),
        (∀ t, (SSet.stdSimplex.objEquiv q).toOrderHom t = 0) →
          q = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const W.unop ⦋1⦌ 0) := by
      intro W q hq; apply SSet.stdSimplex.ext; intro t; exact hq t
    have hconst1 : ∀ {W : SimplexCategoryᵒᵖ} (q : (Δ[1] : SSet.{u}).obj W),
        (∀ t, (SSet.stdSimplex.objEquiv q).toOrderHom t = 1) →
          q = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const W.unop ⦋1⦌ 1) := by
      intro W q hq; apply SSet.stdSimplex.ext; intro t; exact hq t
    change (if hh' : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj V then
        fR_unc.app V ((Δ[1] : SSet.{u}).map φ p.1.2, ⟨(Δ[n + 2] : SSet.{u}).map φ p.1.1, hh'⟩)
      else if ∀ t : Fin (V.unop.len + 1), (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 then
        g.app V ((Δ[n + 2] : SSet.{u}).map φ p.1.1)
      else
        g₁.app V ((Δ[n + 2] : SSet.{u}).map φ p.1.1)) =
      A.map φ (if hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U then
        fR_unc.app U (p.1.2, ⟨p.1.1, hh⟩)
      else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
        g.app U p.1.1
      else
        g₁.app U p.1.1)
    by_cases hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U
    · have hh' : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj V :=
        (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).map φ hh
      simp only [hh, hh', ↓reduceDIte]
      let qU : ((Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u})).obj U := (p.1.2, ⟨p.1.1, hh⟩)
      exact ConcreteCategory.congr_hom (fR_unc.naturality φ) qU
    · simp only [hh, ↓reduceDIte]
      rcases p.2 with hh_abs | h0 | h1
      · exact absurd hh_abs hh
      · have h0' : ∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 :=
          fun t ↦ h0 (φ.unop.toOrderHom t)
        simp only [h0, forall_const, ↓reduceIte]
        by_cases hh' : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj V
        · simp only [hh', ↓reduceDIte]
          rw [hconst0 _ h0', hfR_0 ⟨_, hh'⟩]
          exact ConcreteCategory.congr_hom (g.naturality φ) p.1.1
        · simp only [hh', ↓reduceDIte, h0', forall_const, ↓reduceIte]
          exact ConcreteCategory.congr_hom (g.naturality φ) p.1.1
      · have h1' : ∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 1 :=
          fun t ↦ h1 (φ.unop.toOrderHom t)
        have hnot0 : ¬ ∀ t, (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 := by
          intro h0; have := (h0 0).symm.trans (h1 0); exact absurd this (by decide)
        have hnot0' : ¬ ∀ t, (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 := by
          intro h0; have := (h0 0).symm.trans (h1' 0); exact absurd this (by decide)
        simp only [hnot0, ↓reduceIte]
        by_cases hh' : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj V
        · simp only [hh', ↓reduceDIte]
          rw [hconst1 _ h1', hfR_1 ⟨_, hh'⟩]
          exact ConcreteCategory.congr_hom (g₁.naturality φ) p.1.1
        · simp only [hh', hnot0', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (g₁.naturality φ) p.1.1

open Classical in
private lemma prismRHGlue_app_s45 {A : SSet.{u}} (n : ℕ)
    (fR_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ A)
    (g g₁ : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfR_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g.app U s.1)
    (hfR_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g₁.app U s.1)
    (U : SimplexCategoryᵒᵖ) (p : (prismRHBaseSub_s45.{u} (n + 2) : SSet.{u}).obj U) :
    (prismRHGlue_s45 n fR_unc g g₁ hfR_0 hfR_1).app U p =
      if hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U then
        fR_unc.app U (p.1.2, ⟨p.1.1, hh⟩)
      else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
        g.app U p.1.1
      else
        g₁.app U p.1.1 := rfl

open Classical in
private noncomputable def prismLHGlue_s45 {A : SSet.{u}} (n : ℕ)
    (fL_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ A)
    (g₀ g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfL_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g₀.app U s.1)
    (hfL_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g.app U s.1) :
    (prismLHBaseSub_s45.{u} (n + 2) : SSet.{u}) ⟶ A where
  app U := TypeCat.ofHom fun p ↦
    if hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U then
      fL_unc.app U (p.1.2, ⟨p.1.1, hh⟩)
    else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
      g₀.app U p.1.1
    else
      g.app U p.1.1
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro p
    change (if hhV : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj V then
        fL_unc.app V ((Δ[1] : SSet.{u}).map φ p.1.2, ⟨(Δ[n + 2] : SSet.{u}).map φ p.1.1, hhV⟩)
      else if ∀ t : Fin (V.unop.len + 1), (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 then
        g₀.app V ((Δ[n + 2] : SSet.{u}).map φ p.1.1)
      else
        g.app V ((Δ[n + 2] : SSet.{u}).map φ p.1.1)) =
      A.map φ (if hhU : p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U then
        fL_unc.app U (p.1.2, ⟨p.1.1, hhU⟩)
      else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
        g₀.app U p.1.1
      else
        g.app U p.1.1)
    by_cases hhU : p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U
    · have hhV : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj V :=
        (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).map φ hhU
      simp only [hhU, hhV, ↓reduceDIte]
      let qU : ((Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u})).obj U := (p.1.2, ⟨p.1.1, hhU⟩)
      exact ConcreteCategory.congr_hom (fL_unc.naturality φ) qU
    · simp only [hhU, ↓reduceDIte]
      rcases p.2 with hhU' | h0U | h1U
      · exact absurd hhU' hhU
      · have h0V : ∀ t : Fin (V.unop.len + 1),
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 :=
          fun t ↦ h0U (φ.unop.toOrderHom t)
        simp only [h0U, forall_const, ↓reduceIte]
        by_cases hhV : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj V
        · simp only [hhV, ↓reduceDIte]
          have hconst : (Δ[1] : SSet.{u}).map φ p.1.2 =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 0) := by
            apply SSet.stdSimplex.ext; intro t; exact h0V t
          rw [hconst, hfL_0 ⟨(Δ[n + 2] : SSet.{u}).map φ p.1.1, hhV⟩]
          exact ConcreteCategory.congr_hom (g₀.naturality φ) p.1.1
        · simp only [hhV, ↓reduceDIte, h0V, forall_const, ↓reduceIte]
          exact ConcreteCategory.congr_hom (g₀.naturality φ) p.1.1
      · have hnot0U : ¬ ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 := by
          intro h0; have := (h0 0).symm.trans (h1U 0); exact absurd this (by decide)
        have h1V : ∀ t : Fin (V.unop.len + 1),
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 1 :=
          fun t ↦ h1U (φ.unop.toOrderHom t)
        have hnot0V : ¬ ∀ t : Fin (V.unop.len + 1),
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).toOrderHom t = 0 := by
          intro h0; have := (h0 0).symm.trans (h1V 0); exact absurd this (by decide)
        simp only [hnot0U, ↓reduceIte]
        by_cases hhV : (Δ[n + 2] : SSet.{u}).map φ p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj V
        · simp only [hhV, ↓reduceDIte]
          have hconst : (Δ[1] : SSet.{u}).map φ p.1.2 =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 1) := by
            apply SSet.stdSimplex.ext; intro t; exact h1V t
          rw [hconst, hfL_1 ⟨(Δ[n + 2] : SSet.{u}).map φ p.1.1, hhV⟩]
          exact ConcreteCategory.congr_hom (g.naturality φ) p.1.1
        · simp only [hhV, ↓reduceDIte, hnot0V, ↓reduceIte]
          exact ConcreteCategory.congr_hom (g.naturality φ) p.1.1

open Classical in
private lemma prismLHGlue_app_s45 {A : SSet.{u}} (n : ℕ)
    (fL_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ A)
    (g₀ g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfL_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g₀.app U s.1)
    (hfL_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g.app U s.1)
    (U : SimplexCategoryᵒᵖ) (p : (prismLHBaseSub_s45.{u} (n + 2) : SSet.{u}).obj U) :
    (prismLHGlue_s45 n fL_unc g₀ g hfL_0 hfL_1).app U p =
      if hh : p.1.1 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U then
        fL_unc.app U (p.1.2, ⟨p.1.1, hh⟩)
      else if ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.1.2).toOrderHom t = 0 then
        g₀.app U p.1.1
      else
        g.app U p.1.1 := rfl

private lemma prismRightHorn_arrowLift_s45
    {A : SSet.{u}} [SSet.Quasicategory A] (n : ℕ)
    (fR : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
    (g g₁ : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfR_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      (MonoidalClosed.uncurry fR).app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g.app U s.1)
    (hfR_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      (MonoidalClosed.uncurry fR).app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g₁.app U s.1)
    (heq : EdgeIsEquivalence (SSet.Edge.mk'
      ((prismRHGlue_s45 n (MonoidalClosed.uncurry fR) g g₁ hfR_0 hfR_1).app (op ⦋1⦌)
        (prismRHEdge_s45.{u} n)))) :
    ∃ lR : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A,
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lR = fR ∧
      lR ≫ internalHomEdgeEval₀ A = g ∧
      lR ≫ internalHomEdgeEval₁ A = g₁ := by
  let fR_unc := MonoidalClosed.uncurry fR
  let uPrism := prismRHGlue_s45 n fR_unc g g₁ hfR_0 hfR_1
  have huPrism_app := prismRHGlue_app_s45 n fR_unc g g₁ hfR_0 hfR_1
  obtain ⟨H, hH⟩ := prismRightHorn_fill_of_lastEdgeEquiv_s45 n uPrism heq
  let lR : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H)
  refine ⟨lR, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s2⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH U) ⟨(s2.1, s1), Or.inl s2.2⟩
    rw [whiskerLeft_braiding_app_s45]
    exact (h.trans (huPrism_app U ⟨(s2.1, s1), Or.inl s2.2⟩)).trans (by simp only [s2.2, ↓reduceDIte]; rfl)
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    have h : H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) =
        uPrism.app U ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
          Or.inr (Or.inl fun _ ↦ rfl)⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH U)
        ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
          Or.inr (Or.inl fun _ ↦ rfl)⟩
    have h' : (lR ≫ internalHomEdgeEval₀ A).app U s =
        H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) :=
      (curry_comp_internalHomEdgeEval₀_s45 ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H) s).trans
        (braiding_comp_app_s45 H _ _)
    rw [h', h, huPrism_app]
    by_cases hh : s ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U
    · simp only [hh, ↓reduceDIte]; exact hfR_0 ⟨s, hh⟩
    · simp only [hh, ↓reduceDIte]
      have h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const U.unop ⦋1⦌ 0))).toOrderHom t = 0 :=
        fun _ ↦ rfl
      simp only [h0, forall_const, ↓reduceIte]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    have h : H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) =
        uPrism.app U ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
          Or.inr (Or.inr fun _ ↦ rfl)⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH U)
        ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
          Or.inr (Or.inr fun _ ↦ rfl)⟩
    have h' : (lR ≫ internalHomEdgeEval₁ A).app U s =
        H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) :=
      (curry_comp_internalHomEdgeEval₁_s45 ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H) s).trans
        (braiding_comp_app_s45 H _ _)
    rw [h', h, huPrism_app]
    by_cases hh : s ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U
    · simp only [hh, ↓reduceDIte]; exact hfR_1 ⟨s, hh⟩
    · simp only [hh, ↓reduceDIte]
      have hnot0 : ¬ ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const U.unop ⦋1⦌ 1))).toOrderHom t = 0 := by
        intro h0
        have h1 : (1 : Fin 2) = 0 := h0 0
        exact absurd h1 (by decide)
      simp only [hnot0, ↓reduceIte]

private lemma prismLeftHorn_arrowLift_s45
    {A : SSet.{u}} [SSet.Quasicategory A] (n : ℕ)
    (fL : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
    (g₀ g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (hfL_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      (MonoidalClosed.uncurry fL).app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) = g₀.app U s.1)
    (hfL_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      (MonoidalClosed.uncurry fL).app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) = g.app U s.1)
    (heq : EdgeIsEquivalence (SSet.Edge.mk'
      ((prismLHGlue_s45 n (MonoidalClosed.uncurry fL) g₀ g hfL_0 hfL_1).app (op ⦋1⦌)
        (prismLHEdge_s45.{u} n)))) :
    ∃ lL : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A,
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lL = fL ∧
      lL ≫ internalHomEdgeEval₀ A = g₀ ∧
      lL ≫ internalHomEdgeEval₁ A = g := by
  let fL_unc := MonoidalClosed.uncurry fL
  let uPrism := prismLHGlue_s45 n fL_unc g₀ g hfL_0 hfL_1
  have huPrism_app := prismLHGlue_app_s45 n fL_unc g₀ g hfL_0 hfL_1
  obtain ⟨H, hH⟩ := prismLeftHorn_fill_of_firstEdgeEquiv_s45 n uPrism heq
  let lL : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H)
  refine ⟨lL, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s2⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH U) ⟨(s2.1, s1), Or.inl s2.2⟩
    rw [whiskerLeft_braiding_app_s45]
    exact (h.trans (huPrism_app U ⟨(s2.1, s1), Or.inl s2.2⟩)).trans (by simp only [s2.2, ↓reduceDIte]; rfl)
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    have h : H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) =
        uPrism.app U ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
          Or.inr (Or.inl fun _ ↦ rfl)⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH U)
        ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
          Or.inr (Or.inl fun _ ↦ rfl)⟩
    have h' : (lL ≫ internalHomEdgeEval₀ A).app U s =
        H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) :=
      (curry_comp_internalHomEdgeEval₀_s45 ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H) s).trans
        (braiding_comp_app_s45 H _ _)
    rw [h', h, huPrism_app]
    by_cases hh : s ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U
    · simp only [hh, ↓reduceDIte]; exact hfL_0 ⟨s, hh⟩
    · simp only [hh, ↓reduceDIte]
      have h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const U.unop ⦋1⦌ 0))).toOrderHom t = 0 :=
        fun _ ↦ rfl
      simp only [h0, forall_const, ↓reduceIte]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    have h : H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) =
        uPrism.app U ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
          Or.inr (Or.inr fun _ ↦ rfl)⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH U)
        ⟨(s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
          Or.inr (Or.inr fun _ ↦ rfl)⟩
    have h' : (lL ≫ internalHomEdgeEval₁ A).app U s =
        H.app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) :=
      (curry_comp_internalHomEdgeEval₁_s45 ((β_ (Δ[1] : SSet.{u}) (Δ[n + 2] : SSet.{u})).hom ≫ H) s).trans
        (braiding_comp_app_s45 H _ _)
    rw [h', h, huPrism_app]
    by_cases hh : s ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U
    · simp only [hh, ↓reduceDIte]; exact hfL_1 ⟨s, hh⟩
    · simp only [hh, ↓reduceDIte]
      have hnot0 : ¬ ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const U.unop ⦋1⦌ 1))).toOrderHom t = 0 := by
        intro h0
        have h1 : (1 : Fin 2) = 0 := h0 0
        exact absurd h1 (by decide)
      simp only [hnot0, ↓reduceIte]

set_option maxHeartbeats 800000 in
theorem underSliceLeftRoofRightEval_isCartesian_of_leftLeg_isEquiv
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (u : (underSliceLeftRoof A W x) _⦋1⦌)
    (huL : EdgeIsEquivalence (SSet.Edge.mk'
      ((underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) u))) :
    IsCartesianEdge (underSliceLeftRoofRightEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory (edgeSourceFiber A.obj x) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x)
  intro n f g hcomm hedge
  let fL : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ edgeSourceFiber A.obj x :=
    f ≫ underSliceLeftRoofLeftLeg A W x
  have hfL_eq : EdgeIsEquivalence (SSet.Edge.mk' (specialRightHornEdge fL)) := by
    have h1 : specialRightHornEdge fL = (underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) u := by
      change (underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) (specialRightHornEdge f) = _
      rw [hedge]
    rw [h1]; exact huL
  obtain ⟨lL, hlL_horn⟩ := hasAllSpecialRightHornFillers_direct (edgeSourceFiber A.obj x) n fL hfL_eq
  let g₁ : (Δ[n + 2] : SSet.{u}) ⟶ A.obj := lL ≫ edgeSourceFiberTarget A.obj x
  let fR : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    f ≫ underSliceLeftRoofRightLeg A W x
  let fR_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ A.obj :=
    MonoidalClosed.uncurry fR
  have hcomm0 : fR ≫ internalHomEdgeEval₀ A.obj =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g := by
    dsimp only [fR]
    rw [Category.assoc, underSliceLeftRoofRightLeg_comp_eval₀, hcomm]
  have hcomm1 : fR ≫ internalHomEdgeEval₁ A.obj =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g₁ := by
    dsimp only [fR, g₁]
    rw [Category.assoc, ← underSliceLeftRoofLeftLeg_comp_target, ← Category.assoc,
      ← Category.assoc, hlL_horn]
  have hfR_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) =
        g.app U s.1 :=
    fun s ↦ uncurry_const0_eq_of_comp_eval₀_s45 fR g hcomm0 s
  have hfR_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).obj U),
      fR_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) =
        g₁.app U s.1 :=
    fun s ↦ uncurry_const1_eq_of_comp_eval₁_s45 fR g₁ hcomm1 s
  let uPrism := prismRHGlue_s45 n fR_unc g g₁ hfR_0 hfR_1
  have huPrism_app := prismRHGlue_app_s45 n fR_unc g g₁ hfR_0 hfR_1

  have huPrism_eq : EdgeIsEquivalence (SSet.Edge.mk' (uPrism.app (op ⦋1⦌) (prismRHEdge_s45.{u} n))) := by
    have hEqEdge : uPrism.app (op ⦋1⦌) (prismRHEdge_s45.{u} n) =
        (edgeSourceFiberTarget A.obj x).app (op ⦋1⦌)
          ((underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) u) := by
      let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun t : Fin 2 ↦ ⟨n + 1 + t.val, by dsimp only [SimplexCategory.len_mk]; omega⟩,
          fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩)
      have hmem : e ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj (op ⦋1⦌) := by
        rw [SSet.horn_obj]; intro hcov
        have h0in : (0 : Fin (n + 3)) ∈
            Set.range (SSet.stdSimplex.asOrderHom e) ∪ {Fin.last (n + 2)} := by rw [hcov]; trivial
        rcases h0in with ⟨t, ht⟩ | hlast
        · have : n + 1 + t.val = 0 := congrArg Fin.val ht; omega
        · have : (0 : ℕ) = n + 2 := congrArg Fin.val hlast; omega
      rw [huPrism_app]
      dsimp only [prismRHEdge_s45]
      classical
      change (if hh : e ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj (op ⦋1⦌) then
          fR_unc.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1), ⟨e, hh⟩)
        else _) = _
      simp only [hmem, ↓reduceDIte]
      rw [hfR_1 ⟨e, hmem⟩]
      have h1 : g₁.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨n + 1 + t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
              fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩)) =
          (edgeSourceFiberTarget A.obj x).app (op ⦋1⦌) (specialRightHornEdge fL) := by
        dsimp only [g₁]
        change (edgeSourceFiberTarget A.obj x).app (op ⦋1⦌) (lL.app (op ⦋1⦌) _) =
          (edgeSourceFiberTarget A.obj x).app (op ⦋1⦌) (fL.app (op ⦋1⦌) _)
        rw [← hlL_horn]; congr 1
      rw [h1]
      change (edgeSourceFiberTarget A.obj x).app (op ⦋1⦌)
          ((underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) (specialRightHornEdge f)) = _
      rw [hedge]
    rw [hEqEdge]
    exact edgeIsEquivalence_mk'_of_eq_s45 (huL.map (edgeSourceFiberTarget A.obj x)) rfl
  obtain ⟨lR, hlR_horn, hlR_eval₀, hlR_eval₁⟩ := prismRightHorn_arrowLift_s45 n fR g g₁ hfR_0 hfR_1 huPrism_eq
  have hpb := pullbackCornerHom_isPullback_s45 A.obj
  have hEval0Iso := internalHomEvaluationAtVertex_delta0_isIso_s45 A.obj
  have hPreDelta0 := pre_delta0_comp_eval_s45 A.obj
  have hcompat : (lL ≫ edgeSourceFiberToHom A.obj x) ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      lR ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, hPreDelta0, Category.assoc, hPreDelta0, hlR_eval₁]
    rfl
  let lCorner : (Δ[n + 2] : SSet.{u}) ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    hpb.lift (lL ≫ edgeSourceFiberToHom A.obj x) lR hcompat
  have hlCorner_horn : (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lCorner =
      f ≫ pullback.snd (endpointVertex A.obj x)
        ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
        (rightRoofQCatIncl A W).hom := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, ← Category.assoc, hlL_horn]
      dsimp only [fL, underSliceLeftRoofLeftLeg, edgeSourceFiberToHom]
      rw [Category.assoc, pullback.lift_snd]; rfl
    · rw [Category.assoc, hpb.lift_snd, hlR_horn]; rfl
  have hlCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[n + 2] : SSet.{u}).obj U),
      lCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PullbackCornerShape.{u}).obj A.obj)
        (isRightRoofVertex A W)).obj U := by
    intro U s i
    let v : Fin (n + 3) := SSet.stdSimplex.objEquiv s i
    let j : Fin (n + 3) := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjlast : j ≠ Fin.last (n + 2) := by
      dsimp only [j]; split_ifs <;> intro h <;> have h' := congrArg Fin.val h <;> simp at h'
    have hv_mem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v) ∈
        (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj]; intro hsub
      have hj_in : j ∈ Set.range (SSet.stdSimplex.asOrderHom
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v))) ∪
            {Fin.last (n + 2)} := by rw [hsub]; trivial
      rcases hj_in with ⟨t, ht⟩ | hlast
      · have htv : v.val = j.val := congrArg Fin.val ht
        by_cases hv0 : v.val = 0
        · simp only [j, hv0, ↓reduceIte] at htv; omega
        · simp only [j, hv0, ↓reduceIte] at htv
      · exact hjlast hlast
    let vH : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌ := ⟨_, hv_mem⟩
    have hv_eq : ((ihom PullbackCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (lCorner.app U s) =
        ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lCorner).app (op ⦋0⦌) vH := by
      rw [← NatTrans.naturality_apply lCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hv_eq, hlCorner_horn]
    exact ((f ≫ pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) vH).2 0
  let lRR : (Δ[n + 2] : SSet.{u}) ⟶ (rightRoofQCat A W).obj :=
    SSet.Subcomplex.lift lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hlRR_incl : lRR ≫ (rightRoofQCatIncl A W).hom = lCorner :=
    SSet.Subcomplex.lift_ι lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hcond_pb : (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) ≫
      endpointVertex A.obj x = lRR ≫ ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hL : (lRR ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
        lL ≫ edgeSourceFiberToHom A.obj x :=
      (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) hlRR_incl).trans
        (hpb.lift_fst (lL ≫ edgeSourceFiberToHom A.obj x) lR hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hL).symm
  let l : (Δ[n + 2] : SSet.{u}) ⟶ underSliceLeftRoof A W x :=
    pullback.lift
      (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))
      lRR hcond_pb
  refine ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hlL_horn]
      dsimp only [fL, underSliceLeftRoofLeftLeg]
      rw [Category.assoc, pullback.lift_fst]
    · have : Mono (rightRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (rightRoofQCatIncl A W).hom).1
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = lRR :=
        pullback.lift_snd _ _ _
      have h1 : (l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫
          (rightRoofQCatIncl A W).hom = lCorner :=
        (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans hlRR_incl
      exact ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ ·)
            ((Category.assoc _ _ _).symm.trans h1)))).trans hlCorner_horn
  · change l ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom ≫
        internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
        internalHomEdgeEval₀ A.obj = g
    have hR : ((l ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj = lR := by
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = lRR :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans hlRR_incl)).trans
        (hpb.lift_snd (lL ≫ edgeSourceFiberToHom A.obj x) lR hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hR).trans hlR_eval₀

set_option maxHeartbeats 600000 in
theorem underSliceLeftRoofRightEval_exists_cartesian_lift_of_saturated
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (e : A.obj _⦋1⦌) (he : (saturatedEdgeMarking ell).marked e)
    (v : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
    (hv : (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v =
      A.obj.δ (0 : Fin 2) e) :
    ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
      (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ (0 : Fin 2) u = v ∧
      IsCartesianEdge (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) u := by
  have : SSet.Quasicategory A.obj := A.property
  let W := saturatedEdgeMarking ell
  let vL : (edgeSourceFiber A.obj x) _⦋0⦌ := (underSliceLeftRoofLeftLeg A W x).app (op ⦋0⦌) v
  let vR : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (underSliceLeftRoofRightLeg A W x).app (op ⦋0⦌) v
  let w : A.obj _⦋1⦌ := SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm vR))
  have hvR : arrowVertexOfEdge w = vR := by simp [arrowVertexOfEdge, w]
  have hw_marked : W.marked w := by
    let vRR := (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) v
    have hmem : isRightRoofVertex A W vRR.1 := vRR.2 0
    unfold isRightRoofVertex at hmem
    have hEq : (internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w := by
      have h1 : pullbackCornerRightInclusion.{u} ≫
          internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1 =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj vR := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w
      rw [h2, ← hvR]
      unfold internalHomVertexMap arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv w
    rwa [hEq] at hmem
  have hcomp_src : A.obj.δ (0 : Fin 2) e = A.obj.δ (1 : Fin 2) w := by
    rw [← hv]
    change (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) vR = A.obj.δ (1 : Fin 2) w
    rw [← hvR]
    unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex arrowVertexOfEdge
    have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w)
      (SimplexCategory.δ (1 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex0.{u} := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
    change (SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex0.{u}) = _
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
    rw [hid, op_id, (Δ[1] : SSet.{u}).map_id, types_id_apply, ← hstd, hnat]
    change A.obj.δ (1 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w)) = _
    rw [Equiv.apply_symm_apply]
  let wEdge : SSet.Edge (A.obj.δ 0 e) (A.obj.δ 0 w) :=
    { edge := w, src_eq := hcomp_src.symm, tgt_eq := rfl }
  obtain ⟨σ, hσ2, hσ0⟩ : ∃ σ : A.obj _⦋2⦌,
      A.obj.δ (2 : Fin 3) σ = e ∧ A.obj.δ (0 : Fin 3) σ = w := by
    let f₀₁ : (Δ[1] : SSet.{u}) ⟶ A.obj := SSet.yonedaEquiv.symm e
    let f₁₂ : (Δ[1] : SSet.{u}) ⟶ A.obj := SSet.yonedaEquiv.symm w
    have hcompat01 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂ := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, f₀₁, f₁₂]
      exact hcomp_src
    let h2 : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ A.obj := SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat01
    obtain ⟨σMap, hσMap⟩ := SSet.Quasicategory.hornFilling
      (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < Fin.last 2 by decide) h2
    refine ⟨SSet.yonedaEquiv σMap, ?_, ?_⟩
    · have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσMap
      have hmap : f₀₁ = SSet.stdSimplex.δ (2 : Fin 3) ≫ σMap := by
        simpa [h2, ← Category.assoc] using hface
      rw [yonedaEquiv_stdSimplex_δ_comp_s45, ← hmap]; exact Equiv.apply_symm_apply _ _
    · have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσMap
      have hmap : f₁₂ = SSet.stdSimplex.δ (0 : Fin 3) ≫ σMap := by
        simpa [h2, ← Category.assoc] using hface
      rw [yonedaEquiv_stdSimplex_δ_comp_s45, ← hmap]; exact Equiv.apply_symm_apply _ _
  have hw'_marked : W.marked (A.obj.δ (1 : Fin 3) σ) :=
    (saturatedEdgeMarking_twoOfThree ell σ).1 (hσ2.symm ▸ he) (hσ0.symm ▸ hw_marked)
  let sqToDelta2 : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk
            ⟨fun t ↦ if (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 1 then (2 : Fin 3)
                else ⟨((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val, by
                  have := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
                  dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
              fun a b hab ↦ by
                have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
                have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
                dsimp only
                split_ifs with ha hb hb
                · exact le_rfl
                · exfalso
                  have h1' : (1 : Fin 2) ≤ (SSet.stdSimplex.objEquiv p.1).toOrderHom b := ha ▸ h1
                  exact hb (le_antisymm (Fin.le_last _) h1')
                · exact Fin.le_last _
                · exact Fin.le_def.1 h2⟩)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro _; rfl }
  let βMap : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    MonoidalClosed.curry (sqToDelta2 ≫ SSet.yonedaEquiv.symm σ)
  let β : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := SSet.yonedaEquiv βMap
  have hβ_eval₀ : βMap ≫ internalHomEdgeEval₀ A.obj = SSet.yonedaEquiv.symm e := by
    rw [← hσ2]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    rw [curry_comp_internalHomEdgeEval₀_s45 (sqToDelta2 ≫ SSet.yonedaEquiv.symm σ) s]
    have hδ : SSet.yonedaEquiv.symm (A.obj.δ (2 : Fin 3) σ) =
        SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
    rw [hδ]
    change (SSet.yonedaEquiv.symm σ).app U
        (sqToDelta2.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s)) =
      (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (2 : Fin 3)).app U s)
    congr 1; apply SSet.stdSimplex.ext; intro t
    apply Fin.ext
    change (if (0 : Fin 2) = 1 then (2 : Fin 3) else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩).val =
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom t)).val
    by_cases h : (SSet.stdSimplex.objEquiv s).toOrderHom t = 0
    · simp only [h]; rfl
    · have h1 := Fin.eq_one_of_ne_zero _ h; simp only [h1]; rfl
  have hβ_eval₁ : βMap ≫ internalHomEdgeEval₁ A.obj =
      SSet.yonedaEquiv.symm (A.obj.σ (0 : Fin 1) ((edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) vL)) := by
    have hvt : (edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) vL = A.obj.δ (0 : Fin 2) w := by
      have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) v) (underSliceLeftRoofLeftLeg_comp_target A W x)
      change ((underSliceLeftRoofLeftLeg A W x ≫ edgeSourceFiberTarget A.obj x).app (op ⦋0⦌)) v = _
      rw [h1]
      change (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) vR = A.obj.δ (0 : Fin 2) w
      rw [← hvR]
      unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex arrowVertexOfEdge
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w)
        (SimplexCategory.δ (0 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex1.{u} := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
      change (SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex1.{u}) = _
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
      rw [hid, op_id, (Δ[1] : SSet.{u}).map_id, types_id_apply, ← hstd, hnat]
      change A.obj.δ (0 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w)) = _
      rw [Equiv.apply_symm_apply]
    rw [hvt, ← hσ0]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    rw [curry_comp_internalHomEdgeEval₁_s45 (sqToDelta2 ≫ SSet.yonedaEquiv.symm σ) s]
    have hmap : SSet.yonedaEquiv.symm (A.obj.σ (0 : Fin 1) (A.obj.δ (0 : Fin 2) (A.obj.δ (0 : Fin 3) σ))) =
        (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3)) ≫
          SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc,
        ← yonedaEquiv_stdSimplex_σ_comp_s45, ← yonedaEquiv_stdSimplex_δ_comp_s45,
        ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
    rw [hmap]
    change (SSet.yonedaEquiv.symm σ).app U
        (sqToDelta2.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s)) =
      (SSet.yonedaEquiv.symm σ).app U
        ((SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3)).app U s)
    congr 1; apply SSet.stdSimplex.ext; intro t
    apply Fin.ext
    change (2 : Fin 3).val =
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
          ((SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom t)))).val
    rw [Fin.eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom _)]; rfl
  have hβ_d0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β = vR := by
    rw [← hvR]
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hd : SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ βMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45]
    rw [hd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s0⟩
    have hRHS : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge w))).app U (s1, s0) =
        (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (0 : Fin 3)).app U s1) := by
      have hmap : SSet.yonedaEquiv.symm w = SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
        rw [← hσ0]; apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
      have hV : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge w)) =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm w := by
        have hcomp : SSet.yonedaEquiv.symm (arrowVertexOfEdge w) =
            (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)).hom ≫
              (SSet.unitHomEquiv _).symm (arrowVertexOfEdge w) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        unfold arrowVertexOfEdge
        rw [Equiv.symm_apply_apply]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
      rw [hV, hmap]; rfl
    rw [hRHS]
    change (SSet.yonedaEquiv.symm σ).app U (sqToDelta2.app U (s1, (SSet.stdSimplex.δ (0 : Fin 2)).app U s0)) = _
    congr 1; apply SSet.stdSimplex.ext; intro t
    have hs0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U s0)).toOrderHom t = 1 := by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv s0).toOrderHom t) = 1
      rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv s0).toOrderHom t)]; rfl
    apply Fin.ext
    change (if (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1 then (2 : Fin 3)
      else ⟨((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U s0)).toOrderHom t).val, _⟩).val =
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s1).toOrderHom t)).val
    by_cases h : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1
    · simp only [h, ↓reduceIte]; rfl
    · have h0 : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0 := by
        have := ((SSet.stdSimplex.objEquiv s1).toOrderHom t).isLt
        have hne : ((SSet.stdSimplex.objEquiv s1).toOrderHom t).val ≠ 1 := fun hv ↦ h (Fin.ext hv)
        exact Fin.ext (by dsimp only [SimplexCategory.len_mk] at this; simp only [Fin.val_zero]; omega)
      simp only [hs0, h0]; rfl
  have hβ_d1 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β =
      arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hd : SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ βMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45]
    rw [hd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s0⟩
    have hRHS : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)))).app U (s1, s0) =
        (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (1 : Fin 3)).app U s1) := by
      have hmap : SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 3) σ) =
          SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
      have hV : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ))) =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 3) σ) := by
        have hcomp : SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)) =
            (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)).hom ≫
              (SSet.unitHomEquiv _).symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        unfold arrowVertexOfEdge
        rw [Equiv.symm_apply_apply]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
      rw [hV, hmap]; rfl
    rw [hRHS]
    change (SSet.yonedaEquiv.symm σ).app U (sqToDelta2.app U (s1, (SSet.stdSimplex.δ (1 : Fin 2)).app U s0)) = _
    congr 1; apply SSet.stdSimplex.ext; intro t
    have hs0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U s0)).toOrderHom t = 0 := by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv s0).toOrderHom t) = 0
      rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv s0).toOrderHom t)]; rfl
    apply Fin.ext
    change (if (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1 then (2 : Fin 3)
      else ⟨((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U s0)).toOrderHom t).val, _⟩).val =
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s1).toOrderHom t)).val
    by_cases h : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1
    · simp only [h, ↓reduceIte]; rfl
    · have h0 : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0 := by
        have := ((SSet.stdSimplex.objEquiv s1).toOrderHom t).isLt
        have hne : ((SSet.stdSimplex.objEquiv s1).toOrderHom t).val ≠ 1 := fun hv ↦ h (Fin.ext hv)
        exact Fin.ext (by dsimp only [SimplexCategory.len_mk] at this; simp only [Fin.val_zero]; omega)
      simp only [hs0, h0]; rfl
  let lL : (Δ[1] : SSet.{u}) ⟶ edgeSourceFiber A.obj x :=
    SSet.yonedaEquiv.symm ((edgeSourceFiber A.obj x).σ (0 : Fin 1) vL)
  have hpb := pullbackCornerHom_isPullback_s45 A.obj
  have hEval0Iso := internalHomEvaluationAtVertex_delta0_isIso_s45 A.obj
  have hPreDelta0 := pre_delta0_comp_eval_s45 A.obj
  have hcompat : (lL ≫ edgeSourceFiberToHom A.obj x) ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      βMap ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, Category.assoc, hPreDelta0, hβ_eval₁]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact NatTrans.naturality_apply (edgeSourceFiberTarget A.obj x)
      (SimplexCategory.σ (0 : Fin 1)).op vL
  let uCorner : (Δ[1] : SSet.{u}) ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    hpb.lift (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat
  have huCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj U),
      uCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PullbackCornerShape.{u}).obj A.obj)
        (isRightRoofVertex A W)).obj U := by
    intro U s i
    set k : Fin 2 := (SSet.stdSimplex.objEquiv s).toOrderHom i with hk
    have hnat := NatTrans.naturality_apply uCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s
    rw [← hnat]
    have hproj : ∀ (z : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌),
        isRightRoofVertex A W z ↔
          W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj).app (op ⦋0⦌) z)))) := by
      intro z; unfold isRightRoofVertex
      have h1 : pullbackCornerRightInclusion.{u} ≫ internalHomVertexMap PullbackCornerShape.{u} A.obj z =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj).app (op ⦋0⦌) z) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro q; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change W.marked ((pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj z).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ↔ _
      rw [h2]; rfl
    rw [hproj]
    have hright : ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj).app (op ⦋0⦌)
        (uCorner.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s)) =
        βMap.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hpb.lift_snd (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat) (op ⦋0⦌)) _
    rw [hright]
    by_cases hk0 : k = 0
    · have hpt : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; exact hk.symm.trans hk0
      rw [hpt]
      have h1 : βMap.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β := by
        simpa only [β, SSet.yonedaEquiv_comp] using (yonedaEquiv_stdSimplex_δ_comp_s45 (1 : Fin 2) βMap).symm
      rw [h1, hβ_d1]
      unfold arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
      exact hw'_marked
    · have hpt : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; exact hk.symm.trans (Fin.eq_one_of_ne_zero k hk0)
      rw [hpt]
      have h0 : βMap.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β := by
        simpa only [β, SSet.yonedaEquiv_comp] using (yonedaEquiv_stdSimplex_δ_comp_s45 (0 : Fin 2) βMap).symm
      rw [h0, hβ_d0, ← hvR]
      unfold arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
      exact hw_marked
  let uRR : (Δ[1] : SSet.{u}) ⟶ (rightRoofQCat A W).obj :=
    SSet.Subcomplex.lift uCorner (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have huRR_incl : uRR ≫ (rightRoofQCatIncl A W).hom = uCorner :=
    SSet.Subcomplex.lift_ι uCorner (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have hcond_pb : (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) ≫
      endpointVertex A.obj x = uRR ≫ ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hL : (uRR ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
        lL ≫ edgeSourceFiberToHom A.obj x :=
      (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) huRR_incl).trans
        (hpb.lift_fst (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hL).symm
  let uMap : (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoof A W x :=
    pullback.lift
      (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))
      uRR hcond_pb
  let u : (underSliceLeftRoof A W x) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_leftLeg : (underSliceLeftRoofLeftLeg A W x).app (op ⦋1⦌) u =
      (edgeSourceFiber A.obj x).σ (0 : Fin 1) vL := by
    have h : uMap ≫ underSliceLeftRoofLeftLeg A W x = lL := by
      apply pullback.hom_ext
      · dsimp only [uMap, underSliceLeftRoofLeftLeg]; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [uMap, underSliceLeftRoofLeftLeg]; rw [Category.assoc, pullback.lift_snd]
        have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRR :=
          pullback.lift_snd _ _ _
        have h1 : (uMap ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom = uCorner :=
          (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans huRR_incl
        exact (Category.assoc _ _ _).symm.trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) h1).trans
              (hpb.lift_fst (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat)))
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  have hu_rightLeg : (underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u = β := by
    have h : uMap ≫ underSliceLeftRoofRightLeg A W x = βMap := by
      have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRR :=
        pullback.lift_snd _ _ _
      have h1 : (uMap ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom = uCorner :=
        (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans huRR_incl
      exact (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj) h1).trans
            (hpb.lift_snd (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat)))
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp] at h'
    exact h'
  refine ⟨u, ?_, ?_, ?_⟩
  · change (underSliceLeftRoofRightLeg A W x ≫ internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) u = e
    change (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) ((underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u) = e
    rw [hu_rightLeg]
    have h' := congrArg SSet.yonedaEquiv hβ_eval₀
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  · have hd0_eq : SSet.stdSimplex.δ (0 : Fin 2) ≫ uMap = SSet.yonedaEquiv.symm v := by
      apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.stdSimplex.ext; intro t
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · have : Mono (rightRoofQCatIncl A W).hom := by
          change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
        apply (cancel_mono (rightRoofQCatIncl A W).hom).1
        apply hpb.hom_ext
        · have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRR :=
            pullback.lift_snd _ _ _
          have hL0 : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
              (rightRoofQCatIncl A W).hom ≫
              (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
              lL ≫ edgeSourceFiberToHom A.obj x := by
            have h1 : (uMap ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom = uCorner :=
              (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans huRR_incl
            exact (Category.assoc _ _ _).symm.trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) h1).trans
                  (hpb.lift_fst (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat)))
          have hL2 : SSet.stdSimplex.δ (0 : Fin 2) ≫ lL = SSet.yonedaEquiv.symm vL := by
            apply SSet.yonedaEquiv.injective
            rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            simpa using ConcreteCategory.congr_hom ((edgeSourceFiber A.obj x).δ_comp_σ_self (i := 0)) vL
          have hvL_hom : SSet.yonedaEquiv.symm vL ≫ edgeSourceFiberToHom A.obj x =
              SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom ≫
                (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj := by
            have hvL_map : SSet.yonedaEquiv.symm vL = SSet.yonedaEquiv.symm v ≫ underSliceLeftRoofLeftLeg A W x := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rw [hvL_map, Category.assoc]
            dsimp only [underSliceLeftRoofLeftLeg, edgeSourceFiberToHom]
            rw [pullback.lift_snd]; rfl
          calc
            ((SSet.stdSimplex.δ (0 : Fin 2) ≫ uMap) ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom) ≫
                (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj
                = SSet.stdSimplex.δ (0 : Fin 2) ≫ (uMap ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom ≫
                    (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) := by
                  simp only [Category.assoc]
            _ = (SSet.stdSimplex.δ (0 : Fin 2) ≫ lL) ≫ edgeSourceFiberToHom A.obj x := by
                  rw [hL0, Category.assoc]
            _ = SSet.yonedaEquiv.symm vL ≫ edgeSourceFiberToHom A.obj x := by rw [hL2]
            _ = (SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom) ≫
                  (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj := by
                  rw [hvL_hom]; simp only [Category.assoc]
        · have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRR :=
            pullback.lift_snd _ _ _
          have hR0 : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
              (rightRoofQCatIncl A W).hom ≫
              (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj = βMap := by
            have h1 : (uMap ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom = uCorner :=
              (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans huRR_incl
            exact (Category.assoc _ _ _).symm.trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj) h1).trans
                  (hpb.lift_snd (lL ≫ edgeSourceFiberToHom A.obj x) βMap hcompat)))
          calc
            ((SSet.stdSimplex.δ (0 : Fin 2) ≫ uMap) ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom) ≫
                (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj
                = SSet.stdSimplex.δ (0 : Fin 2) ≫ βMap := by
                  simp only [Category.assoc, hR0]
            _ = SSet.yonedaEquiv.symm vR := by
                  apply SSet.yonedaEquiv.injective
                  rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
                  exact hβ_d0
            _ = (SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom) ≫
                  (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj := by
                  apply SSet.yonedaEquiv.injective
                  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                  rfl
    have h := congrArg SSet.yonedaEquiv hd0_eq
    rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply] at h
    exact h
  · refine underSliceLeftRoofRightEval_isCartesian_of_leftLeg_isEquiv A W x u ?_
    rw [hu_leftLeg]
    exact edgeIsEquivalence_mk'_of_eq_s45 (edgeIsEquivalence_id vL) rfl

private lemma pre_delta1_comp_eval_s45 (A : SSet.{u}) :
    ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = internalHomEdgeEval₀ A := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro h; rfl

private lemma pushoutCornerHom_isPullback_s45 (A : SSet.{u}) :
    IsPullback
      ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A)
      ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) :=
  ((MonoidalClosed.internalHom.flip.obj A).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip

set_option maxHeartbeats 800000 in
theorem overSliceRightRoofLeftEval_isCoCartesian_of_rightLeg_isEquiv
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (u : (overSliceRightRoof A W x) _⦋1⦌)
    (huR : EdgeIsEquivalence (SSet.Edge.mk'
      ((overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) u))) :
    IsCoCartesianEdge (overSliceRightRoofLeftEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  have : RightFibration (edgeTargetFiberSource A.obj x) :=
    edgeTargetFiberSource_rightFibration A.obj x
  have : SSet.Quasicategory (edgeTargetFiber A.obj x) :=
    quasicategory_of_rightFibration (edgeTargetFiberSource A.obj x)
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  let fR : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ edgeTargetFiber A.obj x :=
    f ≫ overSliceRightRoofRightLeg A W x
  have hfR_eq : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge fR)) := by
    have h1 : specialLeftHornEdge fR = (overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) u := by
      change (overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) (specialLeftHornEdge f) = _
      rw [hedge]
    rw [h1]; exact huR
  obtain ⟨lR, hlR_horn⟩ := hasAllSpecialLeftHornFillers_direct (edgeTargetFiber A.obj x) n fR hfR_eq
  let g₀ : (Δ[n + 2] : SSet.{u}) ⟶ A.obj := lR ≫ edgeTargetFiberSource A.obj x
  let fL : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    f ≫ overSliceRightRoofLeftLeg A W x
  let fL_unc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ A.obj :=
    MonoidalClosed.uncurry fL
  have hcomm1 : fL ≫ internalHomEdgeEval₁ A.obj =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g := by
    dsimp only [fL]
    rw [Category.assoc, overSliceRightRoofLeftLeg_comp_eval₁, hcomm]
  have hcomm0 : fL ≫ internalHomEdgeEval₀ A.obj =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g₀ := by
    dsimp only [fL, g₀]
    rw [Category.assoc, ← overSliceRightRoofRightLeg_comp_source, ← Category.assoc,
      ← Category.assoc, hlR_horn]
  have hfL_1 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s) =
        g.app U s.1 :=
    fun s ↦ uncurry_const1_eq_of_comp_eval₁_s45 fL g hcomm1 s
  have hfL_0 : ∀ {U : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U),
      fL_unc.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s) =
        g₀.app U s.1 :=
    fun s ↦ uncurry_const0_eq_of_comp_eval₀_s45 fL g₀ hcomm0 s
  let uPrism := prismLHGlue_s45 n fL_unc g₀ g hfL_0 hfL_1
  have huPrism_app := prismLHGlue_app_s45 n fL_unc g₀ g hfL_0 hfL_1
  have huPrism_eq : EdgeIsEquivalence (SSet.Edge.mk' (uPrism.app (op ⦋1⦌) (prismLHEdge_s45.{u} n))) := by
    have hEqEdge : uPrism.app (op ⦋1⦌) (prismLHEdge_s45.{u} n) =
        (edgeTargetFiberSource A.obj x).app (op ⦋1⦌)
          ((overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) u) := by
      let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun t : Fin 2 ↦ ⟨t.val, by dsimp only [SimplexCategory.len_mk]; omega⟩,
          fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩)
      have hmem : e ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋1⦌) := by
        rw [SSet.horn_obj]; intro hcov
        have hlast : Fin.last (n + 2) ∈ Set.range (SSet.stdSimplex.asOrderHom e) ∪ {0} := by
          rw [hcov]; trivial
        rcases hlast with ⟨t, ht⟩ | h0
        · have ht' : t.val = n + 2 := congrArg Fin.val ht
          have htlt := t.isLt
          dsimp only [SimplexCategory.len_mk] at htlt
          omega
        · have h0' : n + 2 = 0 := congrArg Fin.val h0
          omega
      rw [huPrism_app]
      dsimp only [prismLHEdge_s45]
      classical
      change (if hh : e ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋1⦌) then
          fL_unc.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0), ⟨e, hh⟩)
        else _) = _
      simp only [hmem, ↓reduceDIte]
      rw [hfL_0 ⟨e, hmem⟩]
      have h1 : g₀.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun t ↦ ⟨t.val, by have := t.isLt; dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
              fun a b hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩)) =
          (edgeTargetFiberSource A.obj x).app (op ⦋1⦌) (specialLeftHornEdge fR) := by
        dsimp only [g₀]
        change (edgeTargetFiberSource A.obj x).app (op ⦋1⦌) (lR.app (op ⦋1⦌) _) =
          (edgeTargetFiberSource A.obj x).app (op ⦋1⦌) (fR.app (op ⦋1⦌) _)
        rw [← hlR_horn]; congr 1
      rw [h1]
      change (edgeTargetFiberSource A.obj x).app (op ⦋1⦌)
          ((overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) (specialLeftHornEdge f)) = _
      rw [hedge]
    rw [hEqEdge]
    exact edgeIsEquivalence_mk'_of_eq_s45 (huR.map (edgeTargetFiberSource A.obj x)) rfl
  obtain ⟨lL, hlL_horn, hlL_eval₀, hlL_eval₁⟩ := prismLeftHorn_arrowLift_s45 n fL g₀ g hfL_0 hfL_1 huPrism_eq
  have hpb := pushoutCornerHom_isPullback_s45 A.obj
  have hEval0Iso := internalHomEvaluationAtVertex_delta0_isIso_s45 A.obj
  have hPreDelta1 := pre_delta1_comp_eval_s45 A.obj
  have hcompat : lL ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      (lR ≫ edgeTargetFiberToHom A.obj x) ≫
        ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
          (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, hPreDelta1, hlL_eval₀]
    rfl
  let lCorner : (Δ[n + 2] : SSet.{u}) ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    hpb.lift lL (lR ≫ edgeTargetFiberToHom A.obj x) hcompat
  have hlCorner_horn : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lCorner =
      f ≫ pullback.snd (endpointVertex A.obj x)
        ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
        (leftRoofQCatIncl A W).hom := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, hlL_horn]; rfl
    · rw [Category.assoc, hpb.lift_snd, ← Category.assoc, hlR_horn]
      dsimp only [fR, overSliceRightRoofRightLeg, edgeTargetFiberToHom]
      rw [Category.assoc, pullback.lift_snd]; rfl
  have hlCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[n + 2] : SSet.{u}).obj U),
      lCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PushoutCornerShape.{u}).obj A.obj)
        (isLeftRoofVertex A W)).obj U := by
    intro U s i
    let v : Fin (n + 3) := SSet.stdSimplex.objEquiv s i
    let j : Fin (n + 3) := if v.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hj0 : j ≠ (0 : Fin (n + 3)) := by
      dsimp only [j]; split_ifs <;> intro h <;> have h' := congrArg Fin.val h <;> simp at h'
    have hv_mem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v) ∈
        (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj]; intro hsub
      have hj_in : j ∈ Set.range (SSet.stdSimplex.asOrderHom
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v))) ∪
            {(0 : Fin (n + 3))} := by rw [hsub]; trivial
      rcases hj_in with ⟨t, ht⟩ | h0
      · have htv : v.val = j.val := congrArg Fin.val ht
        dsimp only [j] at htv
        split_ifs at htv with hv1
        · dsimp at htv; omega
        · exact hv1 htv
      · exact hj0 h0
    let vH : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) _⦋0⦌ := ⟨_, hv_mem⟩
    have hv_eq : ((ihom PushoutCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (lCorner.app U s) =
        ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lCorner).app (op ⦋0⦌) vH := by
      rw [← NatTrans.naturality_apply lCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hv_eq, hlCorner_horn]
    exact ((f ≫ pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)).app (op ⦋0⦌) vH).2 0
  let lLR : (Δ[n + 2] : SSet.{u}) ⟶ (leftRoofQCat A W).obj :=
    SSet.Subcomplex.lift lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hlLR_incl : lLR ≫ (leftRoofQCatIncl A W).hom = lCorner :=
    SSet.Subcomplex.lift_ι lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hcond_pb : (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) ≫
      endpointVertex A.obj x = lLR ≫ ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hR : (lLR ≫ (leftRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
        lR ≫ edgeTargetFiberToHom A.obj x :=
      (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj) hlLR_incl).trans
        (hpb.lift_snd lL (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₁ A.obj) hR).symm
  let l : (Δ[n + 2] : SSet.{u}) ⟶ overSliceRightRoof A W x :=
    pullback.lift
      (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))
      lLR hcond_pb
  refine ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hlR_horn]
      dsimp only [fR, overSliceRightRoofRightLeg]
      rw [Category.assoc, pullback.lift_fst]
    · have : Mono (leftRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (leftRoofQCatIncl A W).hom).1
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = lLR :=
        pullback.lift_snd _ _ _
      have h1 : (l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫
          (leftRoofQCatIncl A W).hom = lCorner :=
        (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans hlLR_incl
      exact ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ ·)
            ((Category.assoc _ _ _).symm.trans h1)))).trans hlCorner_horn
  · change l ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom ≫
        internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
        internalHomEdgeEval₁ A.obj = g
    have hL : ((l ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj = lL := by
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = lLR :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans hlLR_incl)).trans
        (hpb.lift_fst lL (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₁ A.obj) hL).trans hlL_eval₁

set_option maxHeartbeats 600000 in
theorem overSliceRightRoofLeftEval_exists_coCartesian_lift_of_saturated
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (e : A.obj _⦋1⦌) (he : (saturatedEdgeMarking ell).marked e)
    (v : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
    (hv : (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v =
      A.obj.δ (1 : Fin 2) e) :
    ∃ u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
      (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ (1 : Fin 2) u = v ∧
      IsCoCartesianEdge (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) u := by
  have : SSet.Quasicategory A.obj := A.property
  let W := saturatedEdgeMarking ell
  let vR : (edgeTargetFiber A.obj x) _⦋0⦌ := (overSliceRightRoofRightLeg A W x).app (op ⦋0⦌) v
  let vL : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (overSliceRightRoofLeftLeg A W x).app (op ⦋0⦌) v
  let w : A.obj _⦋1⦌ := SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm vL))
  have hvL : arrowVertexOfEdge w = vL := by simp [arrowVertexOfEdge, w]
  have hw_marked : W.marked w := by
    let vLR := (pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)).app (op ⦋0⦌) v
    have hmem : isLeftRoofVertex A W vLR.1 := vLR.2 0
    unfold isLeftRoofVertex at hmem
    have hEq : (internalHomVertexMap PushoutCornerShape.{u} A.obj vLR.1).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w := by
      have h1 : pushoutCornerLeftInclusion.{u} ≫
          internalHomVertexMap PushoutCornerShape.{u} A.obj vLR.1 =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj vL := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change (pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} A.obj vLR.1).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w
      rw [h2, ← hvL]
      unfold internalHomVertexMap arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv w
    rwa [hEq] at hmem
  have hcomp_tgt : A.obj.δ (0 : Fin 2) w = A.obj.δ (1 : Fin 2) e := by
    rw [← hv]
    change A.obj.δ (0 : Fin 2) w = (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) vL
    rw [← hvL]
    unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex arrowVertexOfEdge
    have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w)
      (SimplexCategory.δ (0 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex1.{u} := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
    change _ = (SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex1.{u})
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
    rw [hid, op_id, (Δ[1] : SSet.{u}).map_id, types_id_apply, ← hstd, hnat]
    change _ = A.obj.δ (0 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w))
    rw [Equiv.apply_symm_apply]
  obtain ⟨σ, hσ2, hσ0⟩ : ∃ σ : A.obj _⦋2⦌,
      A.obj.δ (2 : Fin 3) σ = w ∧ A.obj.δ (0 : Fin 3) σ = e := by
    let f₀₁ : (Δ[1] : SSet.{u}) ⟶ A.obj := SSet.yonedaEquiv.symm w
    let f₁₂ : (Δ[1] : SSet.{u}) ⟶ A.obj := SSet.yonedaEquiv.symm e
    have hcompat01 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂ := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, f₀₁, f₁₂]
      exact hcomp_tgt
    let h2 : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ A.obj := SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat01
    obtain ⟨σMap, hσMap⟩ := SSet.Quasicategory.hornFilling
      (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < Fin.last 2 by decide) h2
    refine ⟨SSet.yonedaEquiv σMap, ?_, ?_⟩
    · have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσMap
      have hmap : f₀₁ = SSet.stdSimplex.δ (2 : Fin 3) ≫ σMap := by
        simpa [h2, ← Category.assoc] using hface
      rw [yonedaEquiv_stdSimplex_δ_comp_s45, ← hmap]; exact Equiv.apply_symm_apply _ _
    · have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσMap
      have hmap : f₁₂ = SSet.stdSimplex.δ (0 : Fin 3) ≫ σMap := by
        simpa [h2, ← Category.assoc] using hface
      rw [yonedaEquiv_stdSimplex_δ_comp_s45, ← hmap]; exact Equiv.apply_symm_apply _ _
  have hw'_marked : W.marked (A.obj.δ (1 : Fin 3) σ) :=
    (saturatedEdgeMarking_twoOfThree ell σ).1 (hσ2.symm ▸ hw_marked) (hσ0.symm ▸ he)
  let sqToDelta2 : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk
            ⟨fun t ↦ if (SSet.stdSimplex.objEquiv p.1).toOrderHom t = 0 then (0 : Fin 3)
                else ⟨((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val + 1, by
                  have := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
                  dsimp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
              fun a b hab ↦ by
                have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
                have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
                dsimp only
                split_ifs with ha hb hb
                · exact le_rfl
                · exact Fin.zero_le _
                · exfalso; apply ha
                  have : ((SSet.stdSimplex.objEquiv p.1).toOrderHom a).val ≤ 0 := by
                    simpa [hb] using Fin.le_def.1 h1
                  exact Fin.ext (by simp; omega)
                · simp only [Fin.le_def] at h2 ⊢; omega⟩)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t; rfl }
  let βMap : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    MonoidalClosed.curry (sqToDelta2 ≫ SSet.yonedaEquiv.symm σ)
  let β : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := SSet.yonedaEquiv βMap
  have hβ_eval₁ : βMap ≫ internalHomEdgeEval₁ A.obj = SSet.yonedaEquiv.symm e := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    rw [curry_comp_internalHomEdgeEval₁_s45]
    have hmap : SSet.yonedaEquiv.symm e = SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply, hσ0]
    rw [hmap]
    change (SSet.yonedaEquiv.symm σ).app U
        (sqToDelta2.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), s)) =
      (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (0 : Fin 3)).app U s)
    congr 1
  have hβ_eval₀ : βMap ≫ internalHomEdgeEval₀ A.obj =
      SSet.yonedaEquiv.symm (A.obj.σ (0 : Fin 1) ((edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR)) := by
    have hsrc : (edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR = A.obj.δ (1 : Fin 2) w := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (overSliceRightRoofRightLeg_comp_source A W x) (op ⦋0⦌)) v
      change (edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR =
        (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) vL at h1
      rw [h1, ← hvL]
      unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex arrowVertexOfEdge
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w)
        (SimplexCategory.δ (1 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex0.{u} := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
      change (SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex0.{u}) = _
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
      rw [hid, op_id, (Δ[1] : SSet.{u}).map_id, types_id_apply, ← hstd, hnat]
      change A.obj.δ (1 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w)) = _
      rw [Equiv.apply_symm_apply]
    have hmap : SSet.yonedaEquiv.symm (A.obj.σ (0 : Fin 1) ((edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR)) =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
          SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, hsrc, ← hσ2]
      rw [← yonedaEquiv_stdSimplex_σ_comp_s45, ← yonedaEquiv_stdSimplex_δ_comp_s45,
        ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
    rw [hmap]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    rw [curry_comp_internalHomEdgeEval₀_s45]
    change (SSet.yonedaEquiv.symm σ).app U
        (sqToDelta2.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), s)) =
      (SSet.yonedaEquiv.symm σ).app U
        ((SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3)).app U s)
    congr 1; apply SSet.stdSimplex.ext; intro t
    change (0 : Fin 3) =
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom t)))
    have h0 : (SimplexCategory.σ (0 : Fin 1)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 :=
      Fin.eq_zero _
    rw [h0]; rfl
  have hβ_d1 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β = vL := by
    rw [← hvL]
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hd : SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ βMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45]
    rw [hd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s0⟩
    have hRHS : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge w))).app U (s1, s0) =
        (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (2 : Fin 3)).app U s1) := by
      have hmap : SSet.yonedaEquiv.symm w = SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply, hσ2]
      have hV : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge w)) =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm w := by
        have hcomp : SSet.yonedaEquiv.symm (arrowVertexOfEdge w) =
            (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)).hom ≫
              (SSet.unitHomEquiv _).symm (arrowVertexOfEdge w) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        unfold arrowVertexOfEdge
        rw [Equiv.symm_apply_apply]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
      rw [hV, hmap]; rfl
    rw [hRHS]
    change (SSet.yonedaEquiv.symm σ).app U (sqToDelta2.app U (s1, (SSet.stdSimplex.δ (1 : Fin 2)).app U s0)) = _
    congr 1; apply SSet.stdSimplex.ext; intro t
    have hs0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U s0)).toOrderHom t = 0 := by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv s0).toOrderHom t) = 0
      rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv s0).toOrderHom t)]; rfl
    apply Fin.ext
    change (if (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0 then (0 : Fin 3)
      else ⟨((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U s0)).toOrderHom t).val + 1, _⟩).val =
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s1).toOrderHom t)).val
    by_cases h : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0
    · simp only [h, ↓reduceIte]; rfl
    · have h1 : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1 := by
        have := ((SSet.stdSimplex.objEquiv s1).toOrderHom t).isLt
        have hne : ((SSet.stdSimplex.objEquiv s1).toOrderHom t).val ≠ 0 := fun hv ↦ h (Fin.ext hv)
        exact Fin.ext (by dsimp only [SimplexCategory.len_mk] at this; simp only [Fin.val_one]; omega)
      simp only [hs0, h1]; rfl
  have hβ_d0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β =
      arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hd : SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ βMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45]
    rw [hd, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, s0⟩
    have hRHS : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)))).app U (s1, s0) =
        (SSet.yonedaEquiv.symm σ).app U ((SSet.stdSimplex.δ (1 : Fin 3)).app U s1) := by
      have hmap : SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 3) σ) =
          SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
      have hV : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ))) =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 3) σ) := by
        have hcomp : SSet.yonedaEquiv.symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)) =
            (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)).hom ≫
              (SSet.unitHomEquiv _).symm (arrowVertexOfEdge (A.obj.δ (1 : Fin 3) σ)) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        unfold arrowVertexOfEdge
        rw [Equiv.symm_apply_apply]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
      rw [hV, hmap]; rfl
    rw [hRHS]
    change (SSet.yonedaEquiv.symm σ).app U (sqToDelta2.app U (s1, (SSet.stdSimplex.δ (0 : Fin 2)).app U s0)) = _
    congr 1; apply SSet.stdSimplex.ext; intro t
    have hs0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U s0)).toOrderHom t = 1 := by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv s0).toOrderHom t) = 1
      rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv s0).toOrderHom t)]; rfl
    apply Fin.ext
    change (if (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0 then (0 : Fin 3)
      else ⟨((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U s0)).toOrderHom t).val + 1, _⟩).val =
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s1).toOrderHom t)).val
    by_cases h : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 0
    · simp only [h, ↓reduceIte]; rfl
    · have h1 : (SSet.stdSimplex.objEquiv s1).toOrderHom t = 1 := by
        have := ((SSet.stdSimplex.objEquiv s1).toOrderHom t).isLt
        have hne : ((SSet.stdSimplex.objEquiv s1).toOrderHom t).val ≠ 0 := fun hv ↦ h (Fin.ext hv)
        exact Fin.ext (by dsimp only [SimplexCategory.len_mk] at this; simp only [Fin.val_one]; omega)
      simp only [hs0, h1]; rfl
  let lR : (Δ[1] : SSet.{u}) ⟶ edgeTargetFiber A.obj x :=
    SSet.yonedaEquiv.symm ((edgeTargetFiber A.obj x).σ (0 : Fin 1) vR)
  have hpb := pushoutCornerHom_isPullback_s45 A.obj
  have hEval0Iso := internalHomEvaluationAtVertex_delta0_isIso_s45 A.obj
  have hPreDelta1 := pre_delta1_comp_eval_s45 A.obj
  have hcompat : βMap ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      (lR ≫ edgeTargetFiberToHom A.obj x) ≫
        ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
          (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, Category.assoc, hPreDelta1, hβ_eval₀]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply (edgeTargetFiberSource A.obj x)
      (SimplexCategory.σ (0 : Fin 1)).op vR).symm
  let uCorner : (Δ[1] : SSet.{u}) ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    hpb.lift βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat
  have huCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj U),
      uCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PushoutCornerShape.{u}).obj A.obj)
        (isLeftRoofVertex A W)).obj U := by
    intro U s i
    set k : Fin 2 := (SSet.stdSimplex.objEquiv s).toOrderHom i with hk
    have hnat := NatTrans.naturality_apply uCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s
    rw [← hnat]
    have hproj : ∀ (z : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋0⦌),
        isLeftRoofVertex A W z ↔
          W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj).app (op ⦋0⦌) z)))) := by
      intro z; unfold isLeftRoofVertex
      have h1 : pushoutCornerLeftInclusion.{u} ≫ internalHomVertexMap PushoutCornerShape.{u} A.obj z =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj).app (op ⦋0⦌) z) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro q; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change W.marked ((pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} A.obj z).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ↔ _
      rw [h2]; rfl
    rw [hproj]
    have hleft : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj).app (op ⦋0⦌)
        (uCorner.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s)) =
        βMap.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (hpb.lift_fst βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat) (op ⦋0⦌)) _
    rw [hleft]
    by_cases hk0 : k = 0
    · have hpt : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; exact hk.symm.trans hk0
      rw [hpt]
      have h1 : βMap.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) β := by
        simpa only [β, SSet.yonedaEquiv_comp] using (yonedaEquiv_stdSimplex_δ_comp_s45 (1 : Fin 2) βMap).symm
      rw [h1, hβ_d1, ← hvL]
      unfold arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
      exact hw_marked
    · have hpt : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op s =
          SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
        apply SSet.stdSimplex.ext; intro t; fin_cases t; exact hk.symm.trans (Fin.eq_one_of_ne_zero k hk0)
      rw [hpt]
      have h0 : βMap.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) β := by
        simpa only [β, SSet.yonedaEquiv_comp] using (yonedaEquiv_stdSimplex_δ_comp_s45 (0 : Fin 2) βMap).symm
      rw [h0, hβ_d0]
      unfold arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
      exact hw'_marked
  let uLR : (Δ[1] : SSet.{u}) ⟶ (leftRoofQCat A W).obj :=
    SSet.Subcomplex.lift uCorner (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have huLR_incl : uLR ≫ (leftRoofQCatIncl A W).hom = uCorner :=
    SSet.Subcomplex.lift_ι uCorner (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have hcond_pb : (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) ≫
      endpointVertex A.obj x = uLR ≫ ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hR : (uLR ≫ (leftRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
        lR ≫ edgeTargetFiberToHom A.obj x :=
      (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj) huLR_incl).trans
        (hpb.lift_snd βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₁ A.obj) hR).symm
  let uMap : (Δ[1] : SSet.{u}) ⟶ overSliceRightRoof A W x :=
    pullback.lift
      (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))
      uLR hcond_pb
  let u : (overSliceRightRoof A W x) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_rightLeg : (overSliceRightRoofRightLeg A W x).app (op ⦋1⦌) u =
      (edgeTargetFiber A.obj x).σ (0 : Fin 1) vR := by
    have h : uMap ≫ overSliceRightRoofRightLeg A W x = lR := by
      apply pullback.hom_ext
      · dsimp only [overSliceRightRoofRightLeg]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · dsimp only [overSliceRightRoofRightLeg]
        rw [Category.assoc, pullback.lift_snd]
        have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLR :=
          pullback.lift_snd _ _ _
        have h1 : (uMap ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom = uCorner :=
          (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans huLR_incl
        exact (Category.assoc _ _ _).symm.trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj) h1).trans
              (hpb.lift_snd βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)))
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  have hu_leftLeg : (overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u = β := by
    have h : uMap ≫ overSliceRightRoofLeftLeg A W x = βMap := by
      have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLR :=
        pullback.lift_snd _ _ _
      have h1 : (uMap ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom = uCorner :=
        (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans huLR_incl
      exact (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj) h1).trans
            (hpb.lift_fst βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)))
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp] at h'
    exact h'
  refine ⟨u, ?_, ?_, ?_⟩
  · change (overSliceRightRoofLeftLeg A W x ≫ internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) u = e
    change (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) ((overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u) = e
    rw [hu_leftLeg]
    have h' := congrArg SSet.yonedaEquiv hβ_eval₁
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  · have hd1_eq : SSet.stdSimplex.δ (1 : Fin 2) ≫ uMap = SSet.yonedaEquiv.symm v := by
      apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.stdSimplex.ext; intro t
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · have : Mono (leftRoofQCatIncl A W).hom := by
          change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
        apply (cancel_mono (leftRoofQCatIncl A W).hom).1
        apply hpb.hom_ext
        · have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLR :=
            pullback.lift_snd _ _ _
          have hL0 : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
              (leftRoofQCatIncl A W).hom ≫
              (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj = βMap := by
            have h1 : (uMap ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom = uCorner :=
              (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans huLR_incl
            exact (Category.assoc _ _ _).symm.trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj) h1).trans
                  (hpb.lift_fst βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)))
          calc
            ((SSet.stdSimplex.δ (1 : Fin 2) ≫ uMap) ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom) ≫
                (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj
                = SSet.stdSimplex.δ (1 : Fin 2) ≫ βMap := by
                  simp only [Category.assoc, hL0]
            _ = SSet.yonedaEquiv.symm vL := by
                  apply SSet.yonedaEquiv.injective
                  rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply]
                  exact hβ_d1
            _ = (SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom) ≫
                  (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj := by
                  apply SSet.yonedaEquiv.injective
                  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                  rfl
        · have hsnd : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLR :=
            pullback.lift_snd _ _ _
          have hR0 : uMap ≫ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
              (leftRoofQCatIncl A W).hom ≫
              (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
              lR ≫ edgeTargetFiberToHom A.obj x := by
            have h1 : (uMap ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom = uCorner :=
              (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hsnd).trans huLR_incl
            exact (Category.assoc _ _ _).symm.trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj) h1).trans
                  (hpb.lift_snd βMap (lR ≫ edgeTargetFiberToHom A.obj x) hcompat)))
          have hR2 : SSet.stdSimplex.δ (1 : Fin 2) ≫ lR = SSet.yonedaEquiv.symm vR := by
            apply SSet.yonedaEquiv.injective
            rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            simpa using ConcreteCategory.congr_hom ((edgeTargetFiber A.obj x).δ_comp_σ_succ (i := 0)) vR
          have hvR_hom : SSet.yonedaEquiv.symm vR ≫ edgeTargetFiberToHom A.obj x =
              SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom ≫
                (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj := by
            have hvR_map : SSet.yonedaEquiv.symm vR = SSet.yonedaEquiv.symm v ≫ overSliceRightRoofRightLeg A W x := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rw [hvR_map, Category.assoc]
            dsimp only [overSliceRightRoofRightLeg, edgeTargetFiberToHom]
            rw [pullback.lift_snd]; rfl
          calc
            ((SSet.stdSimplex.δ (1 : Fin 2) ≫ uMap) ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom) ≫
                (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj
                = SSet.stdSimplex.δ (1 : Fin 2) ≫ (uMap ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom ≫
                    (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj) := by
                  simp only [Category.assoc]
            _ = (SSet.stdSimplex.δ (1 : Fin 2) ≫ lR) ≫ edgeTargetFiberToHom A.obj x := by
                  rw [hR0, Category.assoc]
            _ = SSet.yonedaEquiv.symm vR ≫ edgeTargetFiberToHom A.obj x := by rw [hR2]
            _ = (SSet.yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom) ≫
                  (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj := by
                  rw [hvR_hom]; simp only [Category.assoc]
    have h := congrArg SSet.yonedaEquiv hd1_eq
    rw [← yonedaEquiv_stdSimplex_δ_comp_s45, Equiv.apply_symm_apply] at h
    exact h
  · refine overSliceRightRoofLeftEval_isCoCartesian_of_rightLeg_isEquiv A W x u ?_
    rw [hu_rightLeg]
    exact edgeIsEquivalence_mk'_of_eq_s45 (edgeIsEquivalence_id vR) rfl

end SaturatedRoofMarkedCartesianLifts

/-! ### Section 5.4: Over-`A` Descent Closure & `hfib` Leaf Export -/

section OverADescentClosureAndHFibLeaves

/-- **Over-`A` descent closure for `underSliceLeftRoof`**:
for any mapping localization `ell : A ⟶ L` at `W` and any vertex `x : A`, if
`underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x` satisfies over-slice smoothness
and edge smoothness over `W`-marked edges, then the over-`A` to over-`L` comparison
`underSliceLeftRoofOverAToOverLPullback ell x` is a bicategorical equivalence. -/
theorem underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    (x : A.obj _⦋0⦌)
    (hSmooth_fiber : ∀ (b : A.obj _⦋0⦌),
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
    (hSmooth_edge : ∀ (w : A.obj _⦋1⦌), W.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))))
        (allEdges (pullback (SSet.yonedaEquiv.symm w)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (fun _ _ ↦ trivial)) :
    have : SSet.Quasicategory (underSliceLeftRoofOverAReplacement ell x) :=
      quasicategory_of_leftFibration (underSliceLeftRoofOverAReplacementProj ell x)
    have : LeftFibration
        (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
      quasicategory_of_leftFibration
        (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceLeftRoofOverAToOverLPullback ell x) :
        (⟨underSliceLeftRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x), inferInstance⟩) := by
  have hf_lc : LocallyConstantLeftFibration W
      (leftFibrantReplacementProj (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
    locallyConstantLeftFibration_leftFibrantReplacement_of_smooth_and_markedCartesian W
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)
      hSmooth_fiber hSmooth_edge
      (fun w hw y hy ↦
        underSliceLeftRoofRightEval_exists_cartesian_lift_of_saturated ell x w
          (hloc.inverts w hw) y hy)
  exact locallyConstantLeftFibration_overAToOverLPullback_isBicategoricalEquivalence
    hloc (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) hf_lc

/-- **Over-`A` descent closure for `overSliceRightRoof`**:
exact dual of `underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth`. -/
theorem overSliceRightRoofOverAToOverLPullback_isBicategoricalEquivalence_of_proper
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell : A ⟶ L} (hloc : MappingQuasicategoryLocalizationProperty W ell)
    (x : A.obj _⦋0⦌)
    (hProper_fiber : ∀ (b : A.obj _⦋0⦌),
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
    (hProper_edge : ∀ (w : A.obj _⦋1⦌), W.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))))
        (allEdges (pullback (SSet.yonedaEquiv.symm w)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (fun _ _ ↦ trivial)) :
    have : SSet.Quasicategory (overSliceRightRoofOverAReplacement ell x) :=
      quasicategory_of_rightFibration (overSliceRightRoofOverAReplacementProj ell x)
    have : RightFibration
        (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory
        (pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
      quasicategory_of_rightFibration
        (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (overSliceRightRoofOverAToOverLPullback ell x) :
        (⟨overSliceRightRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x), inferInstance⟩) := by
  have hf_lc : LocallyConstantRightFibration W
      (rightFibrantReplacementProj (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
    locallyConstantRightFibration_rightFibrantReplacement_of_proper_and_markedCoCartesian W
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)
      hProper_fiber hProper_edge
      (fun w hw y hy ↦
        overSliceRightRoofLeftEval_exists_coCartesian_lift_of_saturated ell x w
          (hloc.inverts w hw) y hy)
  exact locallyConstantRightFibration_overAToOverLPullback_isBicategoricalEquivalence
    hloc (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) hf_lc

/-- **Direct-DG Level 0 Group 1 (`underSliceLeftRoof`) `hfib` purely from smoothness**:
discharges `hdA` unconditionally via `underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth`
and `directDGEquivalenceForcingMappingLocalizationProperty_direct`. -/
abbrev hfib_under0_of_smooth
    (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hSmooth_fiber : ∀ (b' : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj b')
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.lift
          (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) ≫
            overSliceBasepointHom directDGHomotopyCoherentNerveQCat.obj b')
          (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hSmooth_edge : ∀ (w : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      directDGCoherentNerveEdgeMarking.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))))
        (allEdges (pullback (SSet.yonedaEquiv.symm w)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (fun _ _ ↦ trivial)) :=
  directDG_underSliceLeftRoof_hfib_of_smooth_and_overADescent x b (hSmooth_fiber b)
    (underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth
      directDGEquivalenceForcingMappingLocalizationProperty_direct x hSmooth_fiber hSmooth_edge)

/-- **Direct-DG Level 0 Group 2 (`overSliceRightRoof`) `hfib` purely from properness**:
discharges `hdA` unconditionally via `overSliceRightRoofOverAToOverLPullback_isBicategoricalEquivalence_of_proper`
and `directDGEquivalenceForcingMappingLocalizationProperty_direct`. -/
abbrev hfib_over0_of_proper
    (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hProper_fiber : ∀ (b' : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (allEdges (pullback (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj b')
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.lift
          (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) ≫
            edgeSourceFiberBasepointHom directDGHomotopyCoherentNerveQCat.obj b')
          (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b')
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hProper_edge : ∀ (w : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      directDGCoherentNerveEdgeMarking.marked w →
      IsWLocalizationEquivalence
        (allEdges (pullback (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))))
        (allEdges (pullback (SSet.yonedaEquiv.symm w)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.snd (SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst (SSet.yonedaEquiv.symm w)
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (fun _ _ ↦ trivial)) :=
  directDG_overSliceRightRoof_hfib_of_proper_and_overADescent x b (hProper_fiber b)
    (overSliceRightRoofOverAToOverLPullback_isBicategoricalEquivalence_of_proper
      directDGEquivalenceForcingMappingLocalizationProperty_direct x hProper_fiber hProper_edge)

/-- **Direct-DG Level 1 under-slice (`underSliceLeftRoof` on `A_{x₀/}`) `hfib` purely from smoothness**:
discharges `hdA` unconditionally via `underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth`
applied to the induced under-slice localization `A_{x₀/} ⟶ L_{ell x₀ /}`. -/
abbrev hfib_under1_of_smooth
    (x₀ : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    {W_under : EdgeMarking (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x₀)}
    (hloc_under : MappingQuasicategoryLocalizationProperty W_under
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x₀) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x₀,
            quasicategory_of_leftFibration
              (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x₀)⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀),
            quasicategory_of_leftFibration
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀))⟩))
    (x b : (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x₀) _⦋0⦌)
    (hSmooth_fiber :
      let A₁ : SSet.QCat.{1} :=
        ⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x₀,
          quasicategory_of_leftFibration
            (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x₀)⟩
      let L₁ : SSet.QCat.{1} :=
        ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀),
          quasicategory_of_leftFibration
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀))⟩
      let ell₁ : A₁ ⟶ L₁ :=
        ObjectProperty.homMk (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x₀)
      ∀ (b' : A₁.obj _⦋0⦌),
        IsWLocalizationEquivalence
          (allEdges (pullback (endpointVertex A₁.obj b')
            (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x)))
          (allEdges (pullback (overSliceEdgeSourceProjection A₁.obj b')
            (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x)))
          (pullback.lift
            (pullback.fst (endpointVertex A₁.obj b')
              (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x) ≫
              overSliceBasepointHom A₁.obj b')
            (pullback.snd (endpointVertex A₁.obj b')
              (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x))
            (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
          (fun _ _ ↦ trivial))
    (hSmooth_edge :
      let A₁ : SSet.QCat.{1} :=
        ⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x₀,
          quasicategory_of_leftFibration
            (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x₀)⟩
      let L₁ : SSet.QCat.{1} :=
        ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀),
          quasicategory_of_leftFibration
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x₀))⟩
      let ell₁ : A₁ ⟶ L₁ :=
        ObjectProperty.homMk (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x₀)
      ∀ (w : A₁.obj _⦋1⦌), W_under.marked w →
        IsWLocalizationEquivalence
          (allEdges (pullback (SSet.stdSimplex.δ (0 : Fin 2))
            (pullback.fst (SSet.yonedaEquiv.symm w)
              (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x))))
          (allEdges (pullback (SSet.yonedaEquiv.symm w)
            (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x)))
          (pullback.snd (SSet.stdSimplex.δ (0 : Fin 2))
            (pullback.fst (SSet.yonedaEquiv.symm w)
              (underSliceLeftRoofRightEval A₁ (saturatedEdgeMarking ell₁) x)))
          (fun _ _ ↦ trivial)) :=
  directDG_underSlice_underSliceLeftRoof_hfib_of_smooth_and_overADescent x₀ x b (hSmooth_fiber b)
    (underSliceLeftRoofOverAToOverLPullback_isBicategoricalEquivalence_of_smooth
      hloc_under x hSmooth_fiber hSmooth_edge)

end OverADescentClosureAndHFibLeaves

end MergedSec45

end LocallyConstantFibrationDescent
end Infinity
end LeanLCAExactChallenge
