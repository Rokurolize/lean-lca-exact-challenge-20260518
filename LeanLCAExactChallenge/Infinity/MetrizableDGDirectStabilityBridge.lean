/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatArrowFibrationPullback
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGCornerLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationTransfer
import LeanLCAExactChallenge.Infinity.MetrizableDGDerivedPackageAssembly

/-!
# Direct-DG Stability Bridge: Unconditional `simplex_horn` & End-to-End Assembly

This module wires the committed inner-horn pullback stability theorems of
`QCatArrowFibrationPullback.lean` (`qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence`
and `qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence`) into the
direct-DG vertical, corner, and iterated-arrow localization machinery, and builds the
narrowed end-to-end assembly theorems for `StableSquareCalculus directDGEquivalenceForcingQCat`
and `MetrizableLCABoundedDerivedInfinityCategory`:

1. **Section 1 (`SimplexHornUnconditional`)**:
   - Proves `internalHomPrecomp_delta0_comp_ihomDeltaZeroIso` and
     `internalHomPrecomp_delta1_comp_ihomDeltaZeroIso`, identifying `internalHomPrecomp (δ 0) L.obj`
     with `qcatArrowCod L` and `internalHomPrecomp (δ 1) L.obj` with `qcatArrowDom L` along
     `ihomDeltaZeroIso L.obj`.
   - Proves `internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence` and
     `internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence` for ANY quasicategory `L`
     and ANY inner horn `Λ[n, k] ↪ Δ[n]` (`0 < k < Fin.last n`), discharging the `simplex_horn`
     hypothesis unconditionally everywhere in the repository.
   - Exports unconditional (`simplex_horn`-free) arrow, corner, and iterated-arrow localization
     theorems (`directDG_targetBaseChangeSecondMap_mappingLocalization`,
     `directDG_sourceBaseChangeSecondMap_mappingLocalization`,
     `directDG_mappingLocalization_arrow_of_sourceVerticalLocalization`,
     `directDG_mappingLocalization_arrow_of_targetVerticalLocalization`,
     `directDG_pullbackCorner_secondMap_mappingLocalization_of_arrow`,
     `directDG_pushoutCorner_secondMap_mappingLocalization_of_arrow`,
     `directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_unconditional`,
     `directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_unconditional`, and
     `directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap`).

2. **Section 2 (`DirectStabilityEndToEndBridge`)**:
   - Builds `directDG_diagramLocalizationNarrowInput_of_mappingLocalizations` with zero
     `HasMonoPushoutLimitGluing`, zero `HasMonoPushoutColimitGluing`, and zero corner
     essential-surjectivity hypotheses (all discharged unconditionally).
   - Packages the Slot 3 strict-corner inputs into `DirectDGStrictCornerInput` and builds
     `directDGEquivalenceForcing_stableSquareCalculus_of_components`, taking only the exact
     remaining component hypotheses from Slots 2, 3, 4, and 6, and producing
     `StableSquareCalculus directDGEquivalenceForcingQCat`.
   - Builds `metrizableLCABoundedDerivedInfinityCategory_of_components`,
     `metrizableLCABoundedDerivedInfinityCategory_of_mappingLocalization_and_components`, and
     `metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSlice_and_components` to
     construct the full `MetrizableLCABoundedDerivedInfinityCategory`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace DirectStabilityBridge

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure

local instance pullbackCornerIndexCategory : Category.{0} PullbackCornerIndex :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategory : Category.{0} PushoutCornerIndex :=
  CategoryTheory.uliftCategory WalkingSpan

/-! ## Section 1: Unconditional Discharge of `simplex_horn` -/

section SimplexHornUnconditional

/-- Identifying `internalHomPrecomp (δ 0) L.obj` with `(qcatArrowCod L).hom` via
`ihomDeltaZeroIso L.obj`. -/
lemma internalHomPrecomp_delta0_comp_ihomDeltaZeroIso (L : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj ≫ (ihomDeltaZeroIso L.obj).hom =
      (qcatArrowCod L).hom := by
  have hpre0 :
      ((Δ[0] : SSet.{u}) ◁ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj) ≫
        (ihom.ev (Δ[0] : SSet.{u})).app L.obj =
      (SSet.stdSimplex.δ (0 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [internalHomPrecomp, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  have hpre1 :
      ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app L.obj) ≫
        (ihom.ev (𝟙_ SSet.{u})).app L.obj =
      (EnrichedMappingCylinder.standardIntervalOne ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have h0 := congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, f)) hpre0
  have h1 := congrArg (fun ψ ↦ ψ.app U (PUnit.unit, f)) hpre1
  change ((Δ[0] : SSet.{u}) ◁ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj ≫
      (ihom.ev (Δ[0] : SSet.{u})).app L.obj).app U (SSet.stdSimplex.const 0 0 U, f) =
    ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app L.obj ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj).app U (PUnit.unit, f)
  rw [h0, h1]
  change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      (EnrichedMappingCylinder.standardIntervalOne.app U PUnit.unit, f)
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U) (Prod.ext ?_ rfl)
  apply SSet.stdSimplex.ext; intro t; rfl

/-- Identifying `internalHomPrecomp (δ 1) L.obj` with `(qcatArrowDom L).hom` via
`ihomDeltaZeroIso L.obj`. -/
lemma internalHomPrecomp_delta1_comp_ihomDeltaZeroIso (L : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj ≫ (ihomDeltaZeroIso L.obj).hom =
      (qcatArrowDom L).hom := by
  have hpre0 :
      ((Δ[0] : SSet.{u}) ◁ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj) ≫
        (ihom.ev (Δ[0] : SSet.{u})).app L.obj =
      (SSet.stdSimplex.δ (1 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [internalHomPrecomp, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  have hpre1 :
      ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app L.obj) ≫
        (ihom.ev (𝟙_ SSet.{u})).app L.obj =
      (EnrichedMappingCylinder.standardIntervalZero ▷ ((ihom (Δ[1] : SSet.{u})).obj L.obj)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app L.obj := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have h0 := congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, f)) hpre0
  have h1 := congrArg (fun ψ ↦ ψ.app U (PUnit.unit, f)) hpre1
  change ((Δ[0] : SSet.{u}) ◁ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj ≫
      (ihom.ev (Δ[0] : SSet.{u})).app L.obj).app U (SSet.stdSimplex.const 0 0 U, f) =
    ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app L.obj ≫
      (ihom.ev (𝟙_ SSet.{u})).app L.obj).app U (PUnit.unit, f)
  rw [h0, h1]
  change ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U), f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U
      (EnrichedMappingCylinder.standardIntervalZero.app U PUnit.unit, f)
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app L.obj).app U) (Prod.ext ?_ rfl)
  apply SSet.stdSimplex.ext; intro t; rfl

private lemma internalHomPrecomp_id (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply ((ihom.adjunction X).homEquiv _ _).symm.injective
  change (X ◁ internalHomPrecomp (𝟙 X) Q) ≫ (ihom.ev X).app Q =
    (X ◁ 𝟙 ((ihom X).obj Q)) ≫ (ihom.ev X).app Q
  rw [internalHomPrecomp, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Generic base-iso + pullback-pasting transport from `pullback.map (i ≫ g ≫ e.hom) q ...` to
`pullback.snd i (pullback.fst g p)` when `p ≫ e.hom = q`. -/
private lemma internalHomPrecomp_pullback_snd_isBicategoricalEquivalence_of_baseIso
    {A B E B₁ B₂ : SSet.{u}} (i : A ⟶ B) (g : B ⟶ B₁) (p : E ⟶ B₁) (q : E ⟶ B₂)
    (e : B₁ ≅ B₂) (hpq : p ≫ e.hom = q) (Q : SSet.QCat.{u})
    (hEquiv : IsBicategoricalEquivalence
      (functorQCatRestriction
        (pullback.map (i ≫ g ≫ e.hom) q (g ≫ e.hom) q i (𝟙 E) (𝟙 B₂)
          (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let eTop : pullback g p ≅ pullback (g ≫ e.hom) q :=
    { hom := pullback.lift (pullback.fst g p) (pullback.snd g p)
        (by rw [← Category.assoc, pullback.condition, Category.assoc, hpq])
      inv := pullback.lift (pullback.fst (g ≫ e.hom) q) (pullback.snd (g ≫ e.hom) q)
        (by
          rw [← cancel_mono e.hom, Category.assoc, Category.assoc, hpq]
          exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp] }
  let eSub : pullback i (pullback.fst g p) ≅ pullback (i ≫ g ≫ e.hom) q :=
    { hom := pullback.lift (pullback.fst i (pullback.fst g p))
        (pullback.snd i (pullback.fst g p) ≫ pullback.snd g p)
        (by
          rw [← Category.assoc, pullback.condition, Category.assoc,
            ← Category.assoc (pullback.fst g p), pullback.condition,
            Category.assoc, hpq, Category.assoc])
      inv := pullback.lift (pullback.fst (i ≫ g ≫ e.hom) q)
        (pullback.lift (pullback.fst (i ≫ g ≫ e.hom) q ≫ i) (pullback.snd (i ≫ g ≫ e.hom) q)
          (by
            rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Category.assoc, hpq]
            exact pullback.condition))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.condition,
              Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp] }
  have hsq : eSub.hom ≫
      pullback.map (i ≫ g ≫ e.hom) q (g ≫ e.hom) q i (𝟙 E) (𝟙 B₂)
        (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) =
      pullback.snd i (pullback.fst g p) ≫ eTop.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      dsimp only [eSub]
      rw [pullback.lift_fst_assoc, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd]
  let qTop : internalHomQCat (pullback g p) Q.obj inferInstance ≅
      functorQCat (pullback (g ≫ e.hom) q) Q (canonicalFunctorQuasicategory _ Q) :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eTop.inv Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eTop.hom Q.obj)
      hom_inv_id := by
        ext : 1
        change internalHomPrecomp eTop.inv Q.obj ≫ internalHomPrecomp eTop.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, eTop.hom_inv_id, internalHomPrecomp_id]
      inv_hom_id := by
        ext : 1
        change internalHomPrecomp eTop.hom Q.obj ≫ internalHomPrecomp eTop.inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, eTop.inv_hom_id, internalHomPrecomp_id] }
  let qSub : functorQCat (pullback (i ≫ g ≫ e.hom) q) Q (canonicalFunctorQuasicategory _ Q) ≅
      internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eSub.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eSub.inv Q.obj)
      hom_inv_id := by
        ext : 1
        change internalHomPrecomp eSub.hom Q.obj ≫ internalHomPrecomp eSub.inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, eSub.inv_hom_id, internalHomPrecomp_id]
      inv_hom_id := by
        ext : 1
        change internalHomPrecomp eSub.inv Q.obj ≫ internalHomPrecomp eSub.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, eSub.hom_inv_id, internalHomPrecomp_id] }
  have hfac :
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance) =
      qTop.hom ≫
        functorQCatRestriction
          (pullback.map (i ≫ g ≫ e.hom) q (g ≫ e.hom) q i (𝟙 E) (𝟙 B₂)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q ≫
        qSub.hom := by
    ext : 1
    change internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj =
      internalHomPrecomp eTop.inv Q.obj ≫
        internalHomPrecomp
          (pullback.map (i ≫ g ≫ e.hom) q (g ≫ e.hom) q i (𝟙 E) (𝟙 B₂)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q.obj ≫
        internalHomPrecomp eSub.hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hsq,
      Category.assoc, eTop.hom_inv_id, Category.comp_id]
  dsimp only
  rw [hfac]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_qcatIso qTop)
    (IsBicategoricalEquivalence.comp hEquiv (isBicategoricalEquivalence_of_qcatIso qSub))

/-- **Unconditional `simplex_horn` stability for `internalHomPrecomp (δ 0) L.obj` (codomain
evaluation)**: for ANY quasicategory `L`, ANY quasicategory `Q`, ANY inner horn
`Λ[n, k] ↪ Δ[n]` (`0 < k < Fin.last n`), and ANY `g : Δ[n] ⟶ (ihom Δ[0]).obj L.obj`,
pulling back `Λ[n, k].ι` along `internalHomPrecomp (δ 0) L.obj` induces a bicategorical
equivalence on internal homs into `Q.obj`. -/
theorem internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
    (L Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1))
    (hk0 : 0 < k) (hkn : k < Fin.last n)
    (g : (Δ[n] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn n k).ι
            (pullback.fst g
              (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
                L.obj))) Q.obj) :
        internalHomQCat
            (pullback g (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
              L.obj))
            Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
                  L.obj)))
            Q.obj inferInstance) := by
  rcases n with _ | _ | m
  · exact absurd (lt_trans hk0 hkn) (by simp)
  · have h1 : (0 : ℕ) < k.val := hk0
    have h2 : k.val < 1 := hkn
    omega
  · exact internalHomPrecomp_pullback_snd_isBicategoricalEquivalence_of_baseIso
      (SSet.horn (m + 2) k).ι g
      (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj)
      (qcatArrowCod L).hom (ihomDeltaZeroIso L.obj)
      (internalHomPrecomp_delta0_comp_ihomDeltaZeroIso L) Q
      (qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
        L m k hk0 hkn (g ≫ (ihomDeltaZeroIso L.obj).hom) Q)

/-- **Unconditional `simplex_horn` stability for `internalHomPrecomp (δ 1) L.obj` (domain
evaluation)**: dual to `internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence`. -/
theorem internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
    (L Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1))
    (hk0 : 0 < k) (hkn : k < Fin.last n)
    (g : (Δ[n] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn n k).ι
            (pullback.fst g
              (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
                L.obj))) Q.obj) :
        internalHomQCat
            (pullback g (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
              L.obj))
            Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
                  L.obj)))
            Q.obj inferInstance) := by
  rcases n with _ | _ | m
  · exact absurd (lt_trans hk0 hkn) (by simp)
  · have h1 : (0 : ℕ) < k.val := hk0
    have h2 : k.val < 1 := hkn
    omega
  · exact internalHomPrecomp_pullback_snd_isBicategoricalEquivalence_of_baseIso
      (SSet.horn (m + 2) k).ι g
      (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj)
      (qcatArrowDom L).hom (ihomDeltaZeroIso L.obj)
      (internalHomPrecomp_delta1_comp_ihomDeltaZeroIso L) Q
      (qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
        L m k hk0 hkn (g ≫ (ihomDeltaZeroIso L.obj).hom) Q)

/-- **Unconditional second-stage localization** for direct-DG target vertex base-change
(`δ 0`), with `simplex_horn` discharged unconditionally. -/
theorem directDG_targetBaseChangeSecondMap_mappingLocalization :
    MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    (fun Q n k hk0 hkn g ↦
      internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn g)

/-- **Unconditional second-stage localization** for direct-DG source vertex base-change
(`δ 1`), with `simplex_horn` discharged unconditionally. -/
theorem directDG_sourceBaseChangeSecondMap_mappingLocalization :
    MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    (fun Q n k hk0 hkn g ↦
      internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn g)

/-- **Unconditional arrow localization from vertical-source localization** (no `simplex_horn`,
no `hReflect`). -/
theorem directDG_mappingLocalization_arrow_of_sourceVerticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_arrow_of_pStarProdMarked_and_simplex_horn hVert
    (fun Q n k hk0 hkn g ↦
      internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn g)

/-- **Unconditional arrow localization from vertical-target localization** (no `simplex_horn`,
no `hReflect`). -/
theorem directDG_mappingLocalization_arrow_of_targetVerticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_arrow_of_targetVerticalLocalization_and_simplex_horn hVert
    (fun Q n k hk0 hkn g ↦
      internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn g)

/-- **Unconditional `PullbackCornerShape` second-stage localization from arrow localization**
(no `simplex_horn`). -/
theorem directDG_pullbackCorner_secondMap_mappingLocalization_of_arrow
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_pullbackCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn hArrow
    (fun Q n k hk0 hkn h ↦
      internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn h)

/-- **Unconditional `PushoutCornerShape` second-stage localization from arrow localization**
(no `simplex_horn`). -/
theorem directDG_pushoutCorner_secondMap_mappingLocalization_of_arrow
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_pushoutCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn hArrow
    (fun Q n k hk0 hkn h ↦
      internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn h)

/-- **Unconditional `PullbackCornerShape` localization from arrow localization and first-stage
`IsWLocalizationEquivalence`** (no `simplex_horn`). -/
theorem directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_unconditional
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap hArrow hFirst
    (fun Q n k hk0 hkn h ↦
      internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn h)

/-- **Unconditional `PushoutCornerShape` localization from arrow localization and first-stage
`IsWLocalizationEquivalence`** (no `simplex_horn`). -/
theorem directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_unconditional
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap hArrow hFirst
    (fun Q n k hk0 hkn h ↦
      internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat Q n k hk0 hkn h)

/-- Postcomposition on `Δ[0]`-diagrams preserves `MappingQuasicategoryLocalizationProperty`
(via naturality of `ihomDeltaZeroIso`). -/
lemma mappingLocalization_functorQCatPostcomp_deltaZero
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : MappingQuasicategoryLocalizationProperty W ell) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W)
      (functorQCatPostcomp (Δ[0] : SSet.{u}) ell) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have hInv : InvertsMarkedEdges (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W)
      (functorQCatPostcomp (Δ[0] : SSet.{u}) ell).hom :=
    functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[0] : SSet.{u}) hEll.1
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom L.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom ((ihom (Δ[0] : SSet.{u})).obj A.obj)).obj Q.obj) :=
    quasicategory_ihom
  have : SSet.Quasicategory ((ihom ((ihom (Δ[0] : SSet.{u})).obj L.obj)).obj Q.obj) :=
    quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  have : SSet.Quasicategory
      (relativeInternalHom (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory _
  have hnat : (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ (ihomDeltaZeroIso L.obj).hom =
      (ihomDeltaZeroIso A.obj).hom ≫ ell.hom := by
    dsimp only [ihomDeltaZeroIso]
    rw [← Category.assoc]
    have h1 : (ihom (Δ[0] : SSet.{u})).map ell.hom ≫
        CartesianMonoidalCategory.lift (toDeltaZero ((ihom (Δ[0] : SSet.{u})).obj L.obj))
          (𝟙 ((ihom (Δ[0] : SSet.{u})).obj L.obj)) =
        CartesianMonoidalCategory.lift (toDeltaZero ((ihom (Δ[0] : SSet.{u})).obj A.obj))
          (𝟙 ((ihom (Δ[0] : SSet.{u})).obj A.obj)) ≫
          ((Δ[0] : SSet.{u}) ◁ (ihom (Δ[0] : SSet.{u})).map ell.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    rw [h1, Category.assoc]
    exact congrArg (CartesianMonoidalCategory.lift _ _ ≫ ·)
      ((ihom.ev (Δ[0] : SSet.{u})).naturality ell.hom)
  have hmark_hom : ∀ e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W).marked e →
      W.marked ((ihomDeltaZeroIso A.obj).hom.app (op ⦋1⦌) e) := by
    intro e he
    exact he (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
  have hmark_inv : ∀ e : A.obj _⦋1⦌,
      W.marked e →
      (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W).marked
        ((ihomDeltaZeroIso A.obj).inv.app (op ⦋1⦌) e) := by
    intro e he v
    have hv : v = SSet.stdSimplex.const 0 0 (op ⦋0⦌) := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hv
    have hcomp : ((ihomDeltaZeroIso A.obj).inv ≫ (ihomDeltaZeroIso A.obj).hom).app (op ⦋1⦌) e = e := by
      rw [(ihomDeltaZeroIso A.obj).inv_hom_id]; rfl
    change W.marked (((ihomDeltaZeroIso A.obj).inv ≫ (ihomDeltaZeroIso A.obj).hom).app (op ⦋1⦌) e)
    rw [hcomp]
    exact he
  let qL : internalHomQCat ((ihom (Δ[0] : SSet.{u})).obj L.obj) Q.obj inferInstance ≅
      internalHomQCat L.obj Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp (ihomDeltaZeroIso L.obj).inv Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp (ihomDeltaZeroIso L.obj).hom Q.obj)
      hom_inv_id := by
        ext : 1
        change internalHomPrecomp _ Q.obj ≫ internalHomPrecomp _ Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, (ihomDeltaZeroIso L.obj).hom_inv_id, internalHomPrecomp_id]
      inv_hom_id := by
        ext : 1
        change internalHomPrecomp _ Q.obj ≫ internalHomPrecomp _ Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, (ihomDeltaZeroIso L.obj).inv_hom_id, internalHomPrecomp_id] }
  let qA : relativeInternalHomQCat W Q.obj inferInstance ≅
      relativeInternalHomQCat (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj inferInstance :=
    { hom := relativeInternalHomPrecompQCatOfMarking (ihomDeltaZeroIso A.obj).hom hmark_hom Q
      inv := relativeInternalHomPrecompQCatOfMarking (ihomDeltaZeroIso A.obj).inv hmark_inv Q
      hom_inv_id := by
        ext : 1
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).mp
        change (relativeInternalHom W Q.obj).ι ≫
            internalHomPrecomp (ihomDeltaZeroIso A.obj).hom Q.obj ≫
            internalHomPrecomp (ihomDeltaZeroIso A.obj).inv Q.obj =
          (relativeInternalHom W Q.obj).ι
        rw [internalHomPrecomp_comp, (ihomDeltaZeroIso A.obj).inv_hom_id,
          internalHomPrecomp_id, Category.comp_id]
      inv_hom_id := by
        ext : 1
        apply (cancel_mono (relativeInternalHom (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj).ι).mp
        change (relativeInternalHom (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj).ι ≫
            internalHomPrecomp (ihomDeltaZeroIso A.obj).inv Q.obj ≫
            internalHomPrecomp (ihomDeltaZeroIso A.obj).hom Q.obj =
          (relativeInternalHom (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj).ι
        rw [internalHomPrecomp_comp, (ihomDeltaZeroIso A.obj).hom_inv_id,
          internalHomPrecomp_id, Category.comp_id] }
  have hfac :
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W)
          (functorQCatPostcomp (Δ[0] : SSet.{u}) ell).hom Q.obj hInv) :
        internalHomQCat ((ihom (Δ[0] : SSet.{u})).obj L.obj) Q.obj inferInstance ⟶
          relativeInternalHomQCat (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj inferInstance) =
      qL.hom ≫
        (ObjectProperty.homMk
          (internalHomPrecompToRelative W ell.hom Q.obj hEll.1) :
          internalHomQCat L.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj inferInstance) ≫
        qA.hom := by
    ext : 1
    apply (cancel_mono (relativeInternalHom (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W) Q.obj).ι).mp
    change internalHomPrecomp ((ihom (Δ[0] : SSet.{u})).map ell.hom) Q.obj =
      internalHomPrecomp (ihomDeltaZeroIso L.obj).inv Q.obj ≫
        internalHomPrecomp ell.hom Q.obj ≫
        internalHomPrecomp (ihomDeltaZeroIso A.obj).hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    congr 1
    rw [← hnat, Category.assoc, (ihomDeltaZeroIso L.obj).hom_inv_id,
      Category.comp_id]
  obtain ⟨locQ⟩ := hEll.2 Q
  have hcompEq :
      locQ.comparison = internalHomPrecompToRelative W ell.hom Q.obj hEll.1 := by
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).mp
    rw [locQ.comparison_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
  have hEq :
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecompToRelative W ell.hom Q.obj hEll.1) :
          internalHomQCat L.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj inferInstance) := by
    convert locQ.isEquivalence
    exact hcompEq.symm
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInv (by
    rw [hfac]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_qcatIso qL)
      (IsBicategoricalEquivalence.comp hEq (isBicategoricalEquivalence_of_qcatIso qA)))⟩

/-- **Unconditional `SquareShape` localization from arrow localization and iterated first-stage
`IsWLocalizationEquivalence` along `δ 1`** (discharging `simplex_horn` on `Fun(Δ[1], L_dg)`!). -/
theorem directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) := by
  let ellArr := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
  let L_arr := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
  have hLoc0 : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[0] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (functorQCatPostcomp (Δ[0] : SSet.{1}) ellArr) :=
    mappingLocalization_functorQCatPostcomp_deltaZero hArrow
  have hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking ellArr)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) ellArr) :=
    pushoutBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (IsPushout.id_horiz (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGArrowQCatEdgeMarking ellArr hLoc0
      (fun Q n k hk0 hkn h ↦
        internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
          L_arr Q n k hk0 hkn h)
  exact directDG_mappingLocalization_functorQCatPostcomp_squareShape_of_vertexBaseChange
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    hIterFirst hSecond

end SimplexHornUnconditional

/-! ## Section 2: Narrowed End-to-End Assembly Bridge -/

section DirectStabilityEndToEndBridge

/-- Bundled Slot 3 strict-corner hypotheses for descending `StableSquareCalculus` from
`directDGHomotopyCoherentNerveQCat` to `directDGEquivalenceForcingQCat`. -/
structure DirectDGStrictCornerInput where
  hIso : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms
  hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat
  eCounit :
    letI := hDirect.pullbackKanExtension
    letI : Category
        (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat) ⟶
          functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    Bicategory.rightAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      pullbackRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat) ≅
      𝟙 _
  eUnit :
    letI := hDirect.pushoutKanExtension
    letI : Category
        (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat) ⟶
          functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    𝟙 _ ≅
      Bicategory.leftAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)
  hPbStrict :
    letI := hDirect.pullbackKanExtension
    ∀ (e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
      {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
      (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂)
      (hf : Homotopy (f₁.hom ≫ w.hom) (u.hom ≫ f₂.hom))
      (hg : Homotopy (g₁.hom ≫ w.hom) (v.hom ≫ g₂.hom)),
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGCospanCornerVertex f₁ g₁ →
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGCospanCornerVertex f₂ g₂ →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.one))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
      let a := ((SSet.Edge.mk' e).map
        ((Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1}
                directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1}
            directDGCoherentNerveToLocalizedQCatMap).hom ≫
          internalHomEvaluationAtVertex SquareShape.{1}
            directDGEquivalenceForcingQCat.obj squareShapeVertex00.{1})).edge
      let b := ((CategoryTheory.nerve.edgeMk
        (dgCospanPullbackHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge
      ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
          homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
        (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
          homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
        edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
          φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)
  hPoStrict :
    letI := hDirect.pushoutKanExtension
    ∀ (e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
      {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
      (f₁ : X₁ ⟶ Y₁) (g₁ : X₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : X₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂)
      (hf : Homotopy (f₁.hom ≫ v.hom) (u.hom ≫ f₂.hom))
      (hg : Homotopy (g₁.hom ≫ w.hom) (u.hom ≫ g₂.hom)),
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGSpanCornerVertex f₁ g₁ →
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGSpanCornerVertex f₂ g₂ →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.zero))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
      let a := ((SSet.Edge.mk' e).map
        ((Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1}
                directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1}
            directDGCoherentNerveToLocalizedQCatMap).hom ≫
          internalHomEvaluationAtVertex SquareShape.{1}
            directDGEquivalenceForcingQCat.obj squareShapeVertex11.{1})).edge
      let b := ((CategoryTheory.nerve.edgeMk
        (dgSpanPushoutHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge
      ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
          homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
        (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
          homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
        edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
          φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)

/-- **Narrowed `DirectDGDiagramLocalizationNarrowInput` assembly from shape mapping localizations
and Kan-extension marked-edge invariance**:
discharges `HasMonoPushoutLimitGluing`, `HasMonoPushoutColimitGluing`, and corner essential
surjectivity (`directDG_functorQCatPostcomp_pullbackCorner_inEssentialImage`,
`directDG_functorQCatPostcomp_pushoutCorner_inEssentialImage`) unconditionally. -/
noncomputable def directDG_diagramLocalizationNarrowInput_of_mappingLocalizations
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hPbInv :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hPoInv :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    DirectDGDiagramLocalizationNarrowInput hDirect := by
  letI := hDirect.pullbackKanExtension
  letI := hDirect.pushoutKanExtension
  let pbDesc := mappingLocalization_descend_mor hLocPb
    (Bicategory.rightAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hPbInv
  let poDesc := mappingLocalization_descend_mor hLocPo
    (Bicategory.leftAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hPoInv
  exact
    { squarePostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          SquareShape.{1} hLocSquare
      pullbackCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PullbackCornerShape.{1} hLocPb
      pushoutCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PushoutCornerShape.{1} hLocPo
      pullbackExtensionL := pbDesc.1
      pullbackExtensionDesc := pbDesc.2
      pushoutExtensionL := poDesc.1
      pushoutExtensionDesc := poDesc.2
      pullbackExtension_isPushout :=
        inEssentialImage_descended_pullback_of_direct hDirect
          pbDesc.1 pbDesc.2 poDesc.1 poDesc.2
          directDG_functorQCatPostcomp_pullbackCorner_inEssentialImage
      pushoutExtension_isPullback :=
        inEssentialImage_descended_pushout_of_direct hDirect
          pbDesc.1 pbDesc.2 poDesc.1 poDesc.2
          directDG_functorQCatPostcomp_pushoutCorner_inEssentialImage }

/-- **End-to-end `StableSquareCalculus directDGEquivalenceForcingQCat` from strict corner
components + arrow vertical-source localization + first-stage corner/iterated-arrow
`IsWLocalizationEquivalence`s**:
all `simplex_horn`, `HasMonoPushoutLimitGluing`, `HasMonoPushoutColimitGluing`, corner essential
surjectivity, and isomorphism-closure hypotheses are discharged unconditionally. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_components
    (strict : DirectDGStrictCornerInput)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    StableSquareCalculus directDGEquivalenceForcingQCat := by
  have hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
    have hArrow' := directDG_mappingLocalization_arrow_of_sourceVerticalLocalization hVertSource
    rwa [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking] at hArrow'
  have hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap hArrow hIterFirst
  have hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_unconditional hArrow hPbFirst
  have hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_unconditional hArrow hPoFirst
  have hPbInv :
      letI := strict.hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
    let _ := strict.hDirect.pullbackKanExtension
    exact directDG_pullbackKanExtension_invertsMarkedEdges
      strict.hDirect strict.hIso strict.eCounit strict.hPbStrict
  have hPoInv :
      letI := strict.hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
    let _ := strict.hDirect.pushoutKanExtension
    exact directDG_pushoutKanExtension_invertsMarkedEdges
      strict.hDirect strict.hIso strict.eUnit strict.hPoStrict
  exact directDGEquivalenceForcing_stableSquareCalculus_of_narrowInput strict.hDirect
    (directDG_diagramLocalizationNarrowInput_of_mappingLocalizations strict.hDirect
      hLocSquare hLocPb hLocPo hPbInv hPoInv)

/-- **Top-level end-to-end packaging theorem**: constructs the full
`MetrizableLCABoundedDerivedInfinityCategory` directly from Obligation A
(`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`) and the exact narrowed Obligation B
components of `directDGEquivalenceForcing_stableSquareCalculus_of_components`. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_components
    (hBaseChange : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (strict : DirectDGStrictCornerInput)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_obligations hBaseChange
    (directDGEquivalenceForcing_stableSquareCalculus_of_components strict
      hVertSource hPbFirst hPoFirst hIterFirst)

/-- Variant of `metrizableLCABoundedDerivedInfinityCategory_of_components` accepting
`MetrizableDirectDGMappingLocalizationProperty`. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_mappingLocalization_and_components
    (hMapLoc : MetrizableDirectDGMappingLocalizationProperty)
    (strict : DirectDGStrictCornerInput)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_mappingLocalization hMapLoc
    (directDGEquivalenceForcing_stableSquareCalculus_of_components strict
      hVertSource hPbFirst hPoFirst hIterFirst)

/-- Variant of `metrizableLCABoundedDerivedInfinityCategory_of_components` accepting the
Slot 5 Obligation A closure criterion (`∀ K Q, IsBicategoricalEquivalence
(dgPathUnderSliceComparisonPrecomp K Q)`). -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSlice_and_components
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q))
    (strict : DirectDGStrictCornerInput)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSliceComparison hcomp
    (directDGEquivalenceForcing_stableSquareCalculus_of_components strict
      hVertSource hPbFirst hPoFirst hIterFirst)

end DirectStabilityEndToEndBridge

end DirectStabilityBridge
end Infinity
end LeanLCAExactChallenge
