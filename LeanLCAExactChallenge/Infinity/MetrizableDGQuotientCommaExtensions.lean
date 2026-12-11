/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientStableCalculus
import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparisonBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientMappingComparison

/-!
# Universal-arrow comma/cocomma sub-quasicategories and enriched-to-endpoint-fiber lifting

This file advances Stage 4 Obligation B toward `StableCornerExtensionData correctedQuotientDGQCat`
and `StableSquareRecognition`:

1. **Full sub-quasicategories and endpoint-fiber invariance**: proves that for any quasicategory
   `Q` and vertex predicate `P`, the full subcomplex `fullSubQCat Q P` is a quasicategory whose
   inclusion induces a strict simplicial isomorphism (hence bicategorical equivalence) on every
   `endpointFiber`.
2. **Universal-arrow comma and cocomma sub-quasicategories**: defines `qcatCommaUniversal L` and
   `qcatCocommaUniversal R` as the full sub-quasicategories of universal arrows in `qcatComma L`
   and `qcatCocomma R`, proves unconditionally that their projections to `B` induce bicategorical
   equivalences on all `endpointFiber`s, derives their bicategorical equivalence from pointwise
   existence of universal arrows via `endpointFiberRecognition`, and packages the reflection /
   coreflection criteria `isLeftAdjoint_of_commaUniversalReflection` and
   `isRightAdjoint_of_cocommaUniversalCoreflection`.
3. **Corrected Drinfeld quotient specializations**: constructs the pullback and pushout
   universal-arrow sub-quasicategories for `correctedQuotientDGQCat`, proves their unconditional
   endpoint-fiber equivalences, and packages
   `correctedQuotientDG_stableCornerExtensionData_of_universalReflections`.
4. **Enriched-to-endpoint-fiber universal-property lifting**: transports the enriched-Hom shift
   adjunction, mapping-cone / mapping-cocone path-fiber pullbacks, simultaneous fiber/cofiber
   representation, and general span-pushout / cospan-pullback universal properties of
   `MetrizableDGQuotientSquareUniversal.lean` across the unconditional comparison
   `correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence` to `endpointFiber`s
   in `correctedQuotientDGQCat`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

universe u

/-! ### Part 1: Full sub-quasicategories and endpoint-fiber invariance -/

section FullSubQCat

/-- The full sub-quasicategory of a quasicategory `Q` spanned by vertices satisfying `P`. -/
def fullSubQCat (Q : SSet.QCat.{u}) (P : Q.obj _⦋0⦌ → Prop) : SSet.QCat.{u} :=
  letI : SSet.Quasicategory Q.obj := Q.property
  ⟨(fullSubcomplexOnVertices Q.obj P : SSet.{u}),
    fullSubcomplexOnVertices_quasicategory Q.obj P⟩

/-- The canonical inclusion `fullSubQCat Q P ⟶ Q` in `SSet.QCat`. -/
def fullSubQCatIncl (Q : SSet.QCat.{u}) (P : Q.obj _⦋0⦌ → Prop) :
    fullSubQCat Q P ⟶ Q :=
  ObjectProperty.homMk (fullSubcomplexOnVertices Q.obj P).ι

/-- Essential surjectivity on `hoFunctor` from essential-image membership of every vertex. -/
theorem hoFunctorMap_essSurj_of_inEssentialImage
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (h : ∀ y : Y.obj _⦋0⦌, InEssentialImage F y) :
    (SSet.hoFunctor.map F.hom).toFunctor.EssSurj where
  mem_essImage Y0 := by
    obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Y0
    obtain ⟨x, e, he⟩ := h y
    refine ⟨SSet.Truncated.HomotopyCategory.mk x, ?_⟩
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := he
    exact ⟨asIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)⟩

private lemma sset_map_app_eq {X Y : SSet.{u}} (f : X ⟶ Y) {V W : SimplexCategoryᵒᵖ}
    (α : V ⟶ W) (p : X.obj V) :
    Y.map α (f.app V p) = f.app W (X.map α p) :=
  (ConcreteCategory.congr_hom (f.naturality α) p).symm

private lemma endpointFiber_simplex_mem_fullSubcomplex
    (Q : SSet.QCat.{u}) (P : Q.obj _⦋0⦌ → Prop)
    (x y : (fullSubQCat Q P).obj _⦋0⦌)
    {U : SimplexCategoryᵒᵖ}
    (z : (endpointFiber Q.obj x.val y.val).obj U) :
    SSet.Subcomplex.range
      (MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm
          ((Limits.pullback.snd (endpointPoint Q.obj x.val y.val)
            (endpointEvaluation Q.obj)).app U z))) ≤
      fullSubcomplexOnVertices Q.obj P := by
  rintro V _ ⟨p, rfl⟩ j
  let s : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).obj U :=
    (Limits.pullback.snd (endpointPoint Q.obj x.val y.val)
      (endpointEvaluation Q.obj)).app U z
  let σ : (Δ[1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm s)
  change P (Q.obj.map (SimplexCategory.const ⦋0⦌ V.unop j).op (σ.app V p))
  have hcond := congrArg (fun φ ↦ φ.app U z)
    (Limits.pullback.condition (f := endpointPoint Q.obj x.val y.val)
      (g := endpointEvaluation Q.obj))
  have hfst := congrArg Prod.fst hcond
  have hsnd := congrArg Prod.snd hcond
  let α : op V.unop ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ V.unop j).op
  let q : ((Δ[1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u})).obj (op ⦋0⦌) :=
    ((Δ[1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u})).map α p
  let a : (Δ[1] : SSet.{u}).obj (op ⦋0⦌) := q.1
  let b : (Δ[U.unop.len] : SSet.{u}).obj (op ⦋0⦌) := q.2
  rw [sset_map_app_eq σ α p]
  change P (σ.app (op ⦋0⦌) (a, b))
  have ha_cases : (SSet.stdSimplex.objEquiv a).toOrderHom 0 = (0 : Fin 2) ∨
      (SSet.stdSimplex.objEquiv a).toOrderHom 0 = (1 : Fin 2) := by
    generalize (SSet.stdSimplex.objEquiv a).toOrderHom 0 = k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha_cases with ha0 | ha1
  · have ha_eq : a = (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      exact ha0
    have hval : σ.app (op ⦋0⦌) (a, b) = x.val := by
      rw [ha_eq]
      have hpre := congrArg (fun φ ↦ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm φ)).app
          (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b)) hfst
      have hlhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (((endpointPoint Q.obj x.val y.val).app U
            ((Limits.pullback.fst (endpointPoint Q.obj x.val y.val)
              (endpointEvaluation Q.obj)).app U z)).1))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b) = x.val := by
        have hpt : ((endpointPoint Q.obj x.val y.val).app U
            ((Limits.pullback.fst (endpointPoint Q.obj x.val y.val)
              (endpointEvaluation Q.obj)).app U z)).1 =
            (MonoidalClosed.curry' (endpointVertex Q.obj x.val)).app U PUnit.unit := rfl
        rw [hpt]
        have hcomp : SSet.yonedaEquiv.symm
            ((MonoidalClosed.curry' (endpointVertex Q.obj x.val)).app U PUnit.unit) =
            CartesianMonoidalCategory.toUnit (Δ[U.unop.len] : SSet.{u}) ≫
              MonoidalClosed.curry' (endpointVertex Q.obj x.val) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        change (endpointVertex Q.obj x.val).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x.val
        simp [endpointVertex, SSet.const]
      have hrhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (((endpointEvaluation Q.obj).app U s).1))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b) =
          σ.app (op ⦋0⦌)
            ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), b) := by
        have hcomp : SSet.yonedaEquiv.symm (((endpointEvaluation Q.obj).app U s).1) =
            SSet.yonedaEquiv.symm s ≫
              (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q.obj := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq]
        rfl
      exact hrhs.symm.trans (hpre.symm.trans hlhs)
    rw [hval]
    exact (mem_fullSubcomplexOnVertices_zero_iff Q.obj P x.val).1 x.property
  · have ha_eq : a = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      exact ha1
    have hval : σ.app (op ⦋0⦌) (a, b) = y.val := by
      rw [ha_eq]
      have hpre := congrArg (fun φ ↦ (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm φ)).app
          (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b)) hsnd
      have hlhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (((endpointPoint Q.obj x.val y.val).app U
            ((Limits.pullback.fst (endpointPoint Q.obj x.val y.val)
              (endpointEvaluation Q.obj)).app U z)).2))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b) = y.val := by
        have hpt : ((endpointPoint Q.obj x.val y.val).app U
            ((Limits.pullback.fst (endpointPoint Q.obj x.val y.val)
              (endpointEvaluation Q.obj)).app U z)).2 =
            (MonoidalClosed.curry' (endpointVertex Q.obj y.val)).app U PUnit.unit := rfl
        rw [hpt]
        have hcomp : SSet.yonedaEquiv.symm
            ((MonoidalClosed.curry' (endpointVertex Q.obj y.val)).app U PUnit.unit) =
            CartesianMonoidalCategory.toUnit (Δ[U.unop.len] : SSet.{u}) ≫
              MonoidalClosed.curry' (endpointVertex Q.obj y.val) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left]
        change (endpointVertex Q.obj y.val).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = y.val
        simp [endpointVertex, SSet.const]
      have hrhs : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (((endpointEvaluation Q.obj).app U s).2))).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), b) =
          σ.app (op ⦋0⦌)
            ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), b) := by
        have hcomp : SSet.yonedaEquiv.symm (((endpointEvaluation Q.obj).app U s).2) =
            SSet.yonedaEquiv.symm s ≫
              (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q.obj := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        rw [hcomp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq]
        rfl
      exact hrhs.symm.trans (hpre.symm.trans hlhs)
    rw [hval]
    exact (mem_fullSubcomplexOnVertices_zero_iff Q.obj P y.val).1 y.property

/-- The inclusion of a full sub-quasicategory induces an isomorphism on every `endpointFiber`. -/
def fullSubQCat_endpointFiberIso
    (Q : SSet.QCat.{u}) (P : Q.obj _⦋0⦌ → Prop)
    (x y : (fullSubQCat Q P).obj _⦋0⦌) :
    endpointFiber (fullSubQCat Q P).obj x y ≅
      endpointFiber Q.obj ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
        ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y) := by
  have hmono_ι : Mono (fullSubQCatIncl Q P).hom := by
    change Mono (fullSubcomplexOnVertices Q.obj P).ι
    infer_instance
  have hmono_ihom : ∀ K : SSet.{u}, Mono ((ihom K).map (fullSubQCatIncl Q P).hom) := by
    intro K
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply MonoidalClosed.uncurry_injective
    have h := congrArg MonoidalClosed.uncurry hfg
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right] at h
    exact (cancel_mono (fullSubQCatIncl Q P).hom).1 h
  have hmono_ep : Mono (endpointFiberMap (fullSubQCatIncl Q P).hom x y) := by
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply Limits.pullback.hom_ext
    · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _
    · have hsnd := congrArg (· ≫ Limits.pullback.snd _ _) hfg
      simp only [Category.assoc, endpointFiberMap, Limits.pullback.lift_snd] at hsnd
      have := hmono_ihom (Δ[1] : SSet.{u})
      exact (cancel_mono ((ihom (Δ[1] : SSet.{u})).map (fullSubQCatIncl Q P).hom)).1 hsnd
  have hepi_ep : Epi (endpointFiberMap (fullSubQCatIncl Q P).hom x y) := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    rw [CategoryTheory.epi_iff_surjective]
    intro z
    let σ : (Δ[1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm
          ((Limits.pullback.snd (endpointPoint Q.obj x.val y.val)
            (endpointEvaluation Q.obj)).app U z))
    let σ' : (Δ[1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u}) ⟶ (fullSubQCat Q P).obj :=
      SSet.Subcomplex.lift σ (endpointFiber_simplex_mem_fullSubcomplex Q P x y z)
    let s' : ((ihom (Δ[1] : SSet.{u})).obj (fullSubQCat Q P).obj).obj U :=
      SSet.yonedaEquiv (MonoidalClosed.curry σ')
    have hs'_map : ((ihom (Δ[1] : SSet.{u})).map (fullSubQCatIncl Q P).hom).app U s' =
        (Limits.pullback.snd (endpointPoint Q.obj x.val y.val)
          (endpointEvaluation Q.obj)).app U z := by
      apply SSet.yonedaEquiv.symm.injective
      apply MonoidalClosed.uncurry_injective
      have h1 : SSet.yonedaEquiv.symm
          (((ihom (Δ[1] : SSet.{u})).map (fullSubQCatIncl Q P).hom).app U s') =
          MonoidalClosed.curry σ' ≫ (ihom (Δ[1] : SSet.{u})).map (fullSubQCatIncl Q P).hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [h1, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
      exact SSet.Subcomplex.lift_ι σ _
    have hcond' : (endpointPoint (fullSubQCat Q P).obj x y).app U PUnit.unit =
        (endpointEvaluation (fullSubQCat Q P).obj).app U s' := by
      have hinj_ihom0 : Function.Injective
          (((ihom (Δ[0] : SSet.{u})).map (fullSubQCatIncl Q P).hom).app U) := by
        intro a b hab
        apply SSet.yonedaEquiv.symm.injective
        have := hmono_ihom (Δ[0] : SSet.{u})
        apply (cancel_mono ((ihom (Δ[0] : SSet.{u})).map (fullSubQCatIncl Q P).hom)).1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab
      have hinj : Function.Injective
          ((endpointObjectMap (fullSubQCatIncl Q P).hom).app U) := by
        intro p q hpq
        exact Prod.ext (hinj_ihom0 (congrArg Prod.fst hpq)) (hinj_ihom0 (congrArg Prod.snd hpq))
      apply hinj
      have hpt := congrArg (fun φ ↦ φ.app U PUnit.unit)
        (endpointPoint_naturality (fullSubQCatIncl Q P).hom x y)
      have hev := congrArg (fun φ ↦ φ.app U s')
        (endpointEvaluation_naturality (fullSubQCatIncl Q P).hom)
      change ((endpointPoint (fullSubQCat Q P).obj x y ≫
          endpointObjectMap (fullSubQCatIncl Q P).hom).app U PUnit.unit) =
        ((endpointEvaluation (fullSubQCat Q P).obj ≫
          endpointObjectMap (fullSubQCatIncl Q P).hom).app U s')
      rw [hpt, hev]
      change (endpointPoint Q.obj x.val y.val).app U PUnit.unit =
        (endpointEvaluation Q.obj).app U
          (((ihom (Δ[1] : SSet.{u})).map (fullSubQCatIncl Q P).hom).app U s')
      rw [hs'_map]
      exact congrArg (fun φ ↦ φ.app U z)
        (Limits.pullback.condition (f := endpointPoint Q.obj x.val y.val)
          (g := endpointEvaluation Q.obj))
    let z' : (endpointFiber (fullSubQCat Q P).obj x y).obj U :=
      (Limits.pullback.lift
        (CartesianMonoidalCategory.toUnit (Δ[U.unop.len] : SSet.{u}))
        (SSet.yonedaEquiv.symm s')
        (by
          apply SSet.yonedaEquiv.injective
          change (endpointPoint (fullSubQCat Q P).obj x y).app U PUnit.unit =
            (endpointEvaluation (fullSubQCat Q P).obj).app U s'
          exact hcond')).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
    refine ⟨z', ?_⟩
    have hmap_eq : (endpointFiberMap (fullSubQCatIncl Q P).hom x y).app U z' = z := by
      apply SSet.yonedaEquiv.symm.injective
      apply Limits.pullback.hom_ext
      · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _
      · apply SSet.yonedaEquiv.injective
        have hz'_symm : SSet.yonedaEquiv.symm z' =
            Limits.pullback.lift
              (CartesianMonoidalCategory.toUnit (Δ[U.unop.len] : SSet.{u}))
              (SSet.yonedaEquiv.symm s')
              (by
                apply SSet.yonedaEquiv.injective
                change (endpointPoint (fullSubQCat Q P).obj x y).app U PUnit.unit =
                  (endpointEvaluation (fullSubQCat Q P).obj).app U s'
                exact hcond') := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        have hmap_symm : SSet.yonedaEquiv.symm
              ((endpointFiberMap (fullSubQCatIncl Q P).hom x y).app U z') =
            SSet.yonedaEquiv.symm z' ≫ endpointFiberMap (fullSubQCatIncl Q P).hom x y := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hmap_symm, hz'_symm, Category.assoc]
        simp only [endpointFiberMap, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hs'_map
    exact hmap_eq
  haveI : IsIso (endpointFiberMap (fullSubQCatIncl Q P).hom x y) :=
    isIso_of_mono_of_epi _
  exact asIso (endpointFiberMap (fullSubQCatIncl Q P).hom x y)

/-- The inclusion of a full sub-quasicategory induces a bicategorical equivalence on every
`endpointFiber`. -/
theorem fullSubQCat_endpointFiber_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (P : Q.obj _⦋0⦌ → Prop)
    (x y : (fullSubQCat Q P).obj _⦋0⦌) :
    IsBicategoricalEquivalence
      (endpointFiberQCatMap (fullSubQCatIncl Q P) x y
        (endpointFiber_quasicategory (fullSubQCat Q P) x y)
        (endpointFiber_quasicategory Q
          ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
          ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y))) := by
  let e := fullSubQCat_endpointFiberIso Q P x y
  let eQ : endpointFiberQCat (fullSubQCat Q P).obj x y
      (endpointFiber_quasicategory (fullSubQCat Q P) x y) ≅
    endpointFiberQCat Q.obj
      ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
      ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y)
      (endpointFiber_quasicategory Q
        ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
        ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y)) :=
    { hom := endpointFiberQCatMap (fullSubQCatIncl Q P) x y _ _
      inv := ObjectProperty.homMk e.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        have he : (endpointFiberQCatMap (fullSubQCatIncl Q P) x y
            (endpointFiber_quasicategory (fullSubQCat Q P) x y)
            (endpointFiber_quasicategory Q
              ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
              ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y))).hom = e.hom := rfl
        change _ ≫ e.inv = 𝟙 _
        rw [he]
        exact e.hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        have he : (endpointFiberQCatMap (fullSubQCatIncl Q P) x y
            (endpointFiber_quasicategory (fullSubQCat Q P) x y)
            (endpointFiber_quasicategory Q
              ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) x)
              ((fullSubQCatIncl Q P).hom.app (op ⦋0⦌) y))).hom = e.hom := rfl
        change e.inv ≫ _ = 𝟙 _
        rw [he]
        exact e.inv_hom_id }
  exact ⟨bicategoricalEquivalenceOfIso eQ, rfl⟩

end FullSubQCat

/-! ### Part 2: Universal-arrow comma and cocomma sub-quasicategories -/

section UniversalCommaSubQCat

local instance qcatUniversalCommaHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem endpointFiberQCatMap_comp
    {X Y Z : SSet.QCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (x y : X.obj _⦋0⦌) :
    endpointFiberQCatMap (F ≫ G) x y
        (endpointFiber_quasicategory X x y)
        (endpointFiber_quasicategory Z
          ((F ≫ G).hom.app (op ⦋0⦌) x) ((F ≫ G).hom.app (op ⦋0⦌) y)) =
      endpointFiberQCatMap F x y
        (endpointFiber_quasicategory X x y)
        (endpointFiber_quasicategory Y
          (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) ≫
      endpointFiberQCatMap G (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
        (endpointFiber_quasicategory Y
          (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))
        (endpointFiber_quasicategory Z
          ((F ≫ G).hom.app (op ⦋0⦌) x) ((F ≫ G).hom.app (op ⦋0⦌) y)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply Limits.pullback.hom_ext
  · change endpointFiberMap (F ≫ G).hom x y ≫ Limits.pullback.fst _ _ =
      endpointFiberMap F.hom x y ≫ endpointFiberMap G.hom _ _ ≫ Limits.pullback.fst _ _
    simp [endpointFiberMap]
  · change endpointFiberMap (F ≫ G).hom x y ≫ Limits.pullback.snd _ _ =
      endpointFiberMap F.hom x y ≫ endpointFiberMap G.hom _ _ ≫ Limits.pullback.snd _ _
    simp [endpointFiberMap, Functor.map_comp]

/-- A vertex `u` of `qcatComma L` is a **universal comma arrow** when `qcatCommaSnd L` induces
a bicategorical equivalence on `endpointFiber`s into `u` from every object `v` of `qcatComma L`. -/
def IsUniversalCommaObject {A B : SSet.QCat.{u}} (L : A ⟶ B)
    (u : (qcatComma L).obj _⦋0⦌) : Prop :=
  ∀ v : (qcatComma L).obj _⦋0⦌,
    IsBicategoricalEquivalence
      (endpointFiberQCatMap (qcatCommaSnd L) v u
        (endpointFiber_quasicategory (qcatComma L) v u)
        (endpointFiber_quasicategory B
          ((qcatCommaSnd L).hom.app (op ⦋0⦌) v)
          ((qcatCommaSnd L).hom.app (op ⦋0⦌) u)))

/-- The full sub-quasicategory of universal arrows in `qcatComma L`. -/
def qcatCommaUniversal {A B : SSet.QCat.{u}} (L : A ⟶ B) : SSet.QCat.{u} :=
  fullSubQCat (qcatComma L) (IsUniversalCommaObject L)

/-- Canonical inclusion `qcatCommaUniversal L ⟶ qcatComma L`. -/
def qcatCommaUniversalIncl {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    qcatCommaUniversal L ⟶ qcatComma L :=
  fullSubQCatIncl (qcatComma L) (IsUniversalCommaObject L)

/-- Projection `qcatCommaUniversal L ⟶ B` onto the target quasicategory. -/
def qcatCommaUniversalProj {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    qcatCommaUniversal L ⟶ B :=
  qcatCommaUniversalIncl L ≫ qcatCommaSnd L

/-- Unconditionally, `qcatCommaUniversalProj L` induces a bicategorical equivalence on every
`endpointFiber`. -/
theorem qcatCommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    EndpointFiberLocalEquivalenceInput (qcatCommaUniversalProj L)
      (endpointFiber_quasicategory (qcatCommaUniversal L))
      (endpointFiber_quasicategory B) := by
  intro u₁ u₂
  rw [qcatCommaUniversalProj, endpointFiberQCatMap_comp]
  have h1 := fullSubQCat_endpointFiber_isBicategoricalEquivalence
    (qcatComma L) (IsUniversalCommaObject L) u₁ u₂
  have hu₂ : IsUniversalCommaObject L ((qcatCommaUniversalIncl L).hom.app (op ⦋0⦌) u₂) :=
    (mem_fullSubcomplexOnVertices_zero_iff (qcatComma L).obj (IsUniversalCommaObject L) u₂.val).1
      u₂.property
  exact IsBicategoricalEquivalence.comp h1 (hu₂ ((qcatCommaUniversalIncl L).hom.app (op ⦋0⦌) u₁))

/-- If every vertex of `B` admits a universal arrow in `qcatComma L` (up to equivalence in `B`),
then `qcatCommaUniversalProj L : qcatCommaUniversal L ⟶ B` is a bicategorical equivalence. -/
theorem qcatCommaUniversalProj_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (L : A ⟶ B)
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatComma L).obj _⦋0⦌), IsUniversalCommaObject L u ∧
        ∃ e : SSet.Edge ((qcatCommaSnd L).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e) :
    IsBicategoricalEquivalence (qcatCommaUniversalProj L) := by
  refine endpointFiberRecognition (qcatCommaUniversalProj L) ?_
    (qcatCommaUniversalProj_endpointFiber_isBicategoricalEquivalence L)
  apply hoFunctorMap_essSurj_of_inEssentialImage
  intro b
  obtain ⟨u, hu, e, he⟩ := hEss b
  refine ⟨⟨u, (mem_fullSubcomplexOnVertices_zero_iff _ _ _).2 hu⟩, e, he⟩

/-- **Universal-arrow reflection criterion for right adjoints in `SSet.QCat`**:
given a reflective left adjoint `r ⊣ qcatCommaUniversalIncl L` over `B` and pointwise existence
of universal arrows, `L` is a left adjoint (`Bicategory.IsLeftAdjoint L`). -/
theorem isLeftAdjoint_of_commaUniversalReflection
    {A B : SSet.QCat.{u}} (L : A ⟶ B)
    (r : qcatComma L ⟶ qcatCommaUniversal L)
    (hAdj : Bicategory.Adjunction r (qcatCommaUniversalIncl L))
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatComma L).obj _⦋0⦌), IsUniversalCommaObject L u ∧
        ∃ e : SSet.Edge ((qcatCommaSnd L).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e)
    (hTri : r ≫ qcatCommaUniversalProj L ≅ qcatCommaSnd L) :
    Bicategory.IsLeftAdjoint L :=
  isLeftAdjoint_of_commaEquiv L (qcatCommaUniversalIncl L) r hAdj
    (qcatCommaUniversalProj_isBicategoricalEquivalence L hEss) hTri

/-- Dual: a vertex `u` of `qcatCocomma R` is a **universal cocomma arrow** when `qcatCocommaFst R`
induces a bicategorical equivalence on `endpointFiber`s out of `u` to every object `v` of
`qcatCocomma R`. -/
def IsUniversalCocommaObject {A B : SSet.QCat.{u}} (R : A ⟶ B)
    (u : (qcatCocomma R).obj _⦋0⦌) : Prop :=
  ∀ v : (qcatCocomma R).obj _⦋0⦌,
    IsBicategoricalEquivalence
      (endpointFiberQCatMap (qcatCocommaFst R) u v
        (endpointFiber_quasicategory (qcatCocomma R) u v)
        (endpointFiber_quasicategory B
          ((qcatCocommaFst R).hom.app (op ⦋0⦌) u)
          ((qcatCocommaFst R).hom.app (op ⦋0⦌) v)))

/-- The full sub-quasicategory of universal arrows in `qcatCocomma R`. -/
def qcatCocommaUniversal {A B : SSet.QCat.{u}} (R : A ⟶ B) : SSet.QCat.{u} :=
  fullSubQCat (qcatCocomma R) (IsUniversalCocommaObject R)

/-- Canonical inclusion `qcatCocommaUniversal R ⟶ qcatCocomma R`. -/
def qcatCocommaUniversalIncl {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    qcatCocommaUniversal R ⟶ qcatCocomma R :=
  fullSubQCatIncl (qcatCocomma R) (IsUniversalCocommaObject R)

/-- Projection `qcatCocommaUniversal R ⟶ B` onto the target quasicategory. -/
def qcatCocommaUniversalProj {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    qcatCocommaUniversal R ⟶ B :=
  qcatCocommaUniversalIncl R ≫ qcatCocommaFst R

/-- Unconditionally, `qcatCocommaUniversalProj R` induces a bicategorical equivalence on every
`endpointFiber`. -/
theorem qcatCocommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    EndpointFiberLocalEquivalenceInput (qcatCocommaUniversalProj R)
      (endpointFiber_quasicategory (qcatCocommaUniversal R))
      (endpointFiber_quasicategory B) := by
  intro u₁ u₂
  rw [qcatCocommaUniversalProj, endpointFiberQCatMap_comp]
  have h1 := fullSubQCat_endpointFiber_isBicategoricalEquivalence
    (qcatCocomma R) (IsUniversalCocommaObject R) u₁ u₂
  have hu₁ : IsUniversalCocommaObject R ((qcatCocommaUniversalIncl R).hom.app (op ⦋0⦌) u₁) :=
    (mem_fullSubcomplexOnVertices_zero_iff (qcatCocomma R).obj
      (IsUniversalCocommaObject R) u₁.val).1
      u₁.property
  exact IsBicategoricalEquivalence.comp h1 (hu₁ ((qcatCocommaUniversalIncl R).hom.app (op ⦋0⦌) u₂))

/-- If every vertex of `B` admits a universal cocomma arrow in `qcatCocomma R` (up to equivalence
in `B`), then `qcatCocommaUniversalProj R : qcatCocommaUniversal R ⟶ B` is a bicategorical
equivalence. -/
theorem qcatCocommaUniversalProj_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (R : A ⟶ B)
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatCocomma R).obj _⦋0⦌), IsUniversalCocommaObject R u ∧
        ∃ e : SSet.Edge ((qcatCocommaFst R).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e) :
    IsBicategoricalEquivalence (qcatCocommaUniversalProj R) := by
  refine endpointFiberRecognition (qcatCocommaUniversalProj R) ?_
    (qcatCocommaUniversalProj_endpointFiber_isBicategoricalEquivalence R)
  apply hoFunctorMap_essSurj_of_inEssentialImage
  intro b
  obtain ⟨u, hu, e, he⟩ := hEss b
  refine ⟨⟨u, (mem_fullSubcomplexOnVertices_zero_iff _ _ _).2 hu⟩, e, he⟩

/-- **Universal-arrow coreflection criterion for left adjoints in `SSet.QCat`**:
given a coreflective right adjoint `qcatCocommaUniversalIncl R ⊣ l` over `B` and pointwise
existence of universal arrows, `R` is a right adjoint (`Bicategory.IsRightAdjoint R`). -/
theorem isRightAdjoint_of_cocommaUniversalCoreflection
    {A B : SSet.QCat.{u}} (R : A ⟶ B)
    (l : qcatCocomma R ⟶ qcatCocommaUniversal R)
    (hAdj : Bicategory.Adjunction (qcatCocommaUniversalIncl R) l)
    (hEss : ∀ b : B.obj _⦋0⦌,
      ∃ (u : (qcatCocomma R).obj _⦋0⦌), IsUniversalCocommaObject R u ∧
        ∃ e : SSet.Edge ((qcatCocommaFst R).hom.app (op ⦋0⦌) u) b, EdgeIsEquivalence e)
    (hTri : l ≫ qcatCocommaUniversalProj R ≅ qcatCocommaFst R) :
    Bicategory.IsRightAdjoint R :=
  isRightAdjoint_of_cocommaEquiv R (qcatCocommaUniversalIncl R) l hAdj
    (qcatCocommaUniversalProj_isBicategoricalEquivalence R hEss) hTri

end UniversalCommaSubQCat

/-! ### Part 3: Corrected Drinfeld quotient universal-arrow comma/cocomma specializations -/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

local instance correctedQuotientDGCommaHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The pullback restriction functor for `correctedQuotientDGQCat`. -/
abbrev correctedQuotientDGPullbackRestriction :=
  pullbackRestriction correctedQuotientDGQCat
    (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
    (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat)

/-- The pushout restriction functor for `correctedQuotientDGQCat`. -/
abbrev correctedQuotientDGPushoutRestriction :=
  pushoutRestriction correctedQuotientDGQCat
    (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat)

/-- The universal-arrow pullback sub-quasicategory for `correctedQuotientDGQCat`. -/
def correctedQuotientDGPullbackUniversalSubQCat : SSet.QCat.{1} :=
  qcatCommaUniversal correctedQuotientDGPullbackRestriction

/-- The universal-arrow pushout sub-quasicategory for `correctedQuotientDGQCat`. -/
def correctedQuotientDGPushoutUniversalSubQCat : SSet.QCat.{1} :=
  qcatCocommaUniversal correctedQuotientDGPushoutRestriction

/-- Unconditional endpoint-fiber equivalence of the pullback universal-arrow projection for
`correctedQuotientDGQCat`. -/
theorem correctedQuotientDGPullbackUniversalProj_endpointFiber_isBicategoricalEquivalence :
    EndpointFiberLocalEquivalenceInput
      (qcatCommaUniversalProj correctedQuotientDGPullbackRestriction)
      (endpointFiber_quasicategory correctedQuotientDGPullbackUniversalSubQCat)
      (endpointFiber_quasicategory
        (functorQCat PullbackCornerShape.{1} correctedQuotientDGQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))) :=
  qcatCommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    correctedQuotientDGPullbackRestriction

/-- Unconditional endpoint-fiber equivalence of the pushout universal-arrow projection for
`correctedQuotientDGQCat`. -/
theorem correctedQuotientDGPushoutUniversalProj_endpointFiber_isBicategoricalEquivalence :
    EndpointFiberLocalEquivalenceInput
      (qcatCocommaUniversalProj correctedQuotientDGPushoutRestriction)
      (endpointFiber_quasicategory correctedQuotientDGPushoutUniversalSubQCat)
      (endpointFiber_quasicategory
        (functorQCat PushoutCornerShape.{1} correctedQuotientDGQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))) :=
  qcatCocommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    correctedQuotientDGPushoutRestriction

/-- Construct `StableCornerExtensionData correctedQuotientDGQCat` from universal-arrow
reflections/coreflections and pointwise universal-arrow existence (endpoint-fiber equivalence is
already unconditionally discharged). -/
def correctedQuotientDG_stableCornerExtensionData_of_universalReflections
    (r_pb : qcatComma correctedQuotientDGPullbackRestriction ⟶
      correctedQuotientDGPullbackUniversalSubQCat)
    (hAdj_pb : Bicategory.Adjunction r_pb
      (qcatCommaUniversalIncl correctedQuotientDGPullbackRestriction))
    (hEss_pb : ∀ b : (functorQCat PullbackCornerShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌,
      ∃ u : (qcatComma correctedQuotientDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject correctedQuotientDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd correctedQuotientDGPullbackRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e)
    (hTri_pb : r_pb ≫ qcatCommaUniversalProj correctedQuotientDGPullbackRestriction ≅
      qcatCommaSnd correctedQuotientDGPullbackRestriction)
    (l_po : qcatCocomma correctedQuotientDGPushoutRestriction ⟶
      correctedQuotientDGPushoutUniversalSubQCat)
    (hAdj_po : Bicategory.Adjunction
      (qcatCocommaUniversalIncl correctedQuotientDGPushoutRestriction) l_po)
    (hEss_po : ∀ b : (functorQCat PushoutCornerShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌,
      ∃ u : (qcatCocomma correctedQuotientDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject correctedQuotientDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst correctedQuotientDGPushoutRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e)
    (hTri_po : l_po ≫ qcatCocommaUniversalProj correctedQuotientDGPushoutRestriction ≅
      qcatCocommaFst correctedQuotientDGPushoutRestriction) :
    StableCornerExtensionData correctedQuotientDGQCat :=
  correctedQuotientDG_stableCornerExtensionData_of_commaEquiv
    (qcatCommaUniversalIncl correctedQuotientDGPullbackRestriction) r_pb hAdj_pb
    (qcatCommaUniversalProj_isBicategoricalEquivalence
      correctedQuotientDGPullbackRestriction hEss_pb) hTri_pb
    (qcatCocommaUniversalIncl correctedQuotientDGPushoutRestriction) l_po hAdj_po
    (qcatCocommaUniversalProj_isBicategoricalEquivalence
      correctedQuotientDGPushoutRestriction hEss_po) hTri_po

/-! ### Part 4: Lifting enriched-Hom universal properties to `endpointFiber` -/

/-- Helper: lift an isomorphism of simplicial sets out of a Kan-enriched Hom complex to a
bicategorical equivalence in `SSet.QCat` between the corresponding `coherentEndpointFiberQCat`
and the target quasicategory. -/
theorem coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    {K L : ComplexCategory} {Z : SSet.QCat.{1}}
    (e : (correctedQuotientDGObject K ⟶[SSet] correctedQuotientDGObject L) ≅ Z.obj) :
    ∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L) ⟶ Z,
      IsBicategoricalEquivalence φ := by
  obtain ⟨eqv, heqv⟩ :=
    correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence K L
  let eQ : CoherentNerveMappingComparison.coherentHomQCat CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGObject K) (correctedQuotientDGObject L) ≅ Z :=
    { hom := ObjectProperty.homMk e.hom
      inv := ObjectProperty.homMk e.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact e.hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact e.inv_hom_id }
  refine ⟨eqv.inv ≫ eQ.hom, ?_⟩
  have hinv : IsBicategoricalEquivalence eqv.inv :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit eqv.counit.symm eqv.unit.symm, rfl⟩
  exact IsBicategoricalEquivalence.comp hinv ⟨bicategoricalEquivalenceOfIso eQ, rfl⟩

/-- **Unconditional endpoint-fiber shift adjunction equivalence in `correctedQuotientDGQCat`**:
for every pair of bounded complexes `X, Y`, the quasicategorical endpoint fiber
`Map(X[-1], Y)` is bicategorically equivalent to `Map(X, Y[+1])`. -/
theorem correctedQuotientDG_endpointFiber_shiftAdjunction_isBicategoricalEquivalence
    (X Y : ComplexCategory) :
    ∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgEnrichedShiftObject X (-1)))
        (correctedQuotientDGObject Y) ⟶
      coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject X)
        (correctedQuotientDGObject (dgEnrichedShiftObject Y 1)),
      IsBicategoricalEquivalence φ := by
  obtain ⟨eq1, _⟩ :=
    correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
      (dgEnrichedShiftObject X (-1)) Y
  obtain ⟨eq2, _⟩ :=
    correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
      X (dgEnrichedShiftObject Y 1)
  let eIso := correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso X Y
  let eQ : CoherentNerveMappingComparison.coherentHomQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgEnrichedShiftObject X (-1)))
        (correctedQuotientDGObject Y) ≅
      CoherentNerveMappingComparison.coherentHomQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject X)
        (correctedQuotientDGObject (dgEnrichedShiftObject Y 1)) :=
    { hom := ObjectProperty.homMk eIso.hom
      inv := ObjectProperty.homMk eIso.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact eIso.hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact eIso.inv_hom_id }
  refine ⟨eq1.inv ≫ eQ.hom ≫ eq2.hom, ?_⟩
  have h1 : IsBicategoricalEquivalence eq1.inv :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit eq1.counit.symm eq1.unit.symm, rfl⟩
  have h2 : IsBicategoricalEquivalence eq2.hom := ⟨eq2, rfl⟩
  exact IsBicategoricalEquivalence.comp h1
    (IsBicategoricalEquivalence.comp ⟨bicategoricalEquivalenceOfIso eQ, rfl⟩ h2)

/-- Helper: every Dold--Kan simplicial set of a quotient coefficient cochain complex (or limit
thereof) that is isomorphic to an enriched Hom complex of `CorrectedQuotientDGSimplicialCategory`
is a quasicategory. -/
def qcatOfEnrichedHomIso {K L : ComplexCategory} {S : SSet.{1}}
    (e : (correctedQuotientDGObject K ⟶[SSet] correctedQuotientDGObject L) ≅ S) :
    SSet.QCat.{1} :=
  letI : SSet.Quasicategory
      (correctedQuotientDGObject K ⟶[SSet] correctedQuotientDGObject L) := inferInstance
  ⟨S, quasicategory_ofIso e⟩

/-- **Unconditional endpoint-fiber universal property of general cospan pullbacks in
`correctedQuotientDGQCat`**: for every strict cospan `X --f→ Z ←g-- Y` and test object `T`,
`endpointFiber correctedQuotientDGQCat T (dgCospanPullbackObject f g)` is bicategorically
equivalent to the Dold--Kan path pullback of `(f_*, g_*)`. -/
theorem correctedQuotientDG_endpointFiber_cospanPullback_isBicategoricalEquivalence
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject T)
        (correctedQuotientDGObject (dgCospanPullbackObject f g)) ⟶
      qcatOfEnrichedHomIso (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ :=
  coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g)

/-- **Unconditional endpoint-fiber universal property of general span pushouts in
`correctedQuotientDGQCat`**: for every strict span `Y ←f-- X --g→ Z` and test object `T`,
`endpointFiber correctedQuotientDGQCat (dgSpanPushoutObject f g) T` is bicategorically
equivalent to the Dold--Kan path pullback of `(f*, g*)`. -/
theorem correctedQuotientDG_endpointFiber_spanPushout_isBicategoricalEquivalence
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    ∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgSpanPushoutObject f g))
        (correctedQuotientDGObject T) ⟶
      qcatOfEnrichedHomIso (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ :=
  coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g)

/-- **Unconditional endpoint-fiber simultaneous fiber/cofiber representation in
`correctedQuotientDGQCat`**: for every bounded-complex morphism `f : K ⟶ L` and test object `T`,
the single shifted cone `Cone(f)[-1]` satisfies BOTH:
1. `endpointFiber T (Cone(f)[-1])` is bicategorically equivalent to the Dold--Kan path fiber of
   `f_* : Map(T, K) ⟶ Map(T, L)`, and
2. `endpointFiber (Cone(f)[-1]) T` is bicategorically equivalent to the Dold--Kan path fiber of
   `f* : Map(L, T[+1]) ⟶ Map(K, T[+1])`. -/
theorem correctedQuotientDG_endpointFiber_simultaneousFiberCofiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject T)
        (correctedQuotientDGObject (dgMappingCoconeObject f)) ⟶
      qcatOfEnrichedHomIso (correctedQuotientDGMappingCoconePathFiberEnrichedHomIso T f),
      IsBicategoricalEquivalence φ) ∧
    (∃ ψ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgMappingCoconeObject f))
        (correctedQuotientDGObject T) ⟶
      qcatOfEnrichedHomIso
        (correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T ≪≫
          correctedQuotientDGMappingConePathFiberEnrichedHomIso (dgEnrichedShiftObject T 1) f),
      IsBicategoricalEquivalence ψ) :=
  ⟨coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      (correctedQuotientDGMappingCoconePathFiberEnrichedHomIso T f),
   coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      (correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T ≪≫
        correctedQuotientDGMappingConePathFiberEnrichedHomIso (dgEnrichedShiftObject T 1) f)⟩

end DrinfeldWord
end MetrizableBoundedComplexes

end Infinity
end LeanLCAExactChallenge
