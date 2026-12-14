/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGCornerFirstStageLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer
import LeanLCAExactChallenge.Infinity.QCatFullSubcomplexLocalization

/-!
# Unconditional Fiberwise Localization Hypotheses for `directDGCoherentNerveToLocalizedQCatMap`

This module unconditionally discharges fiberwise transfer hypotheses needed to instantiate:
1. `directDG_verticalSourceLocalization_of_fiberwise_underSlice` and
   `directDG_verticalTargetLocalization_of_fiberwise_overSlice`
   (`QCatFiberwiseLocalizationTransfer.lean`);
2. `underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence` and
   `overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`.

Sections:
- **Section 1 (`VerticalArrowInnerFibrations`)**: unconditional `hInner` for both vertical source
  (`δ 1` / `arrowDom`) and vertical target (`δ 0` / `arrowCod`) dependent-product projections.
- **Section 2 (`JRepleteFiberwiseMarkings`)**: general theorem proving
  `IsJRepleteFiberwiseMarking W p Q.obj` for any `QCatIsofibration p` with arrow-replete marking
  `W` (and its fiberwise-equivalent submarking variant), discharging all four `hRep` obligations
  (under-slice left-roof, over-slice right-roof, vertical source, vertical target).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace FiberwiseHypotheses

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.FullSubcomplexLocalization

/-! ## Section 1: Unconditional `hInner` for Vertical Source & Vertical Target (`ev₀` / `ev₁`) -/

section VerticalArrowInnerFibrations

private lemma internalHomPrecomp_id_fh (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  change (MonoidalClosed.pre (𝟙 X)).app Q = 𝟙 _
  rw [MonoidalClosed.pre_id]
  rfl

private lemma isBicategoricalEquivalence_of_iso_fh {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private lemma stdSimplexDelta0_eq_standardIntervalOne :
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) =
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
        EnrichedMappingCylinder.standardIntervalOne := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext; intro i
  fin_cases i
  rfl

private noncomputable def fhIhomDeltaZeroIso (A : SSet.QCat.{u}) :
    ((ihom (Δ[0] : SSet.{u})).obj A.obj) ≅ A.obj :=
  let e0 : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let uHom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj := (functorQCatUnitIso A).hom.hom
  let uInv : A.obj ⟶ ((ihom (𝟙_ SSet.{u})).obj A.obj) := (functorQCatUnitIso A).inv.hom
  { hom := (MonoidalClosed.pre e0.inv).app A.obj ≫ uHom
    inv := uInv ≫ (MonoidalClosed.pre e0.hom).app A.obj
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc uHom,
        show uHom ≫ uInv = 𝟙 _ from
          congrArg (fun m ↦ m.hom) (functorQCatUnitIso A).hom_inv_id,
        Category.id_comp]
      simpa [internalHomPrecomp] using
        (internalHomPrecomp_comp e0.hom e0.inv A.obj).trans
          (by rw [e0.hom_inv_id]; exact internalHomPrecomp_id_fh _ _)
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc ((MonoidalClosed.pre e0.hom).app A.obj),
        show (MonoidalClosed.pre e0.hom).app A.obj ≫ (MonoidalClosed.pre e0.inv).app A.obj = 𝟙 _ from
          (internalHomPrecomp_comp e0.inv e0.hom A.obj).trans
            (by rw [e0.inv_hom_id]; exact internalHomPrecomp_id_fh _ _),
        Category.id_comp]
      exact congrArg (fun m ↦ m.hom) (functorQCatUnitIso A).inv_hom_id }

private lemma internalHomPrecomp_delta0_comp_fhIhomDeltaZeroIso (A : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
        A.obj ≫ (fhIhomDeltaZeroIso A).hom = (qcatArrowCod A).hom := by
  let e0 : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let uHom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj := (functorQCatUnitIso A).hom.hom
  change internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
      A.obj ≫ ((MonoidalClosed.pre e0.inv).app A.obj ≫ uHom) =
    internalHomPrecomp EnrichedMappingCylinder.standardIntervalOne A.obj ≫ uHom
  rw [← Category.assoc]
  have hcomp : internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj ≫
      (MonoidalClosed.pre e0.inv).app A.obj =
      internalHomPrecomp
        (e0.inv ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))) A.obj :=
    internalHomPrecomp_comp _ _ A.obj
  rw [hcomp]
  have heq :
      e0.inv ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) =
        EnrichedMappingCylinder.standardIntervalOne := by
    rw [stdSimplexDelta0_eq_standardIntervalOne, Iso.inv_hom_id_assoc]
  rw [heq]

/-- **Unconditional simplex inner-horn pullback stability for `internalHomPrecomp (δ 0) A.obj`**:
dual of `arrowDom_internalHomPrecomp_simplex_horn_bicategoricalEquivalence`, holding for ANY
quasicategory `A : SSet.QCat.{u}`. -/
theorem arrowCod_internalHomPrecomp_simplex_horn_bicategoricalEquivalence
    (A : SSet.QCat.{u}) (Q : SSet.QCat.{u})
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι
            (pullback.fst g (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)))
          Q.obj) :
        internalHomQCat
          (pullback g (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj))
          Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι
              (pullback.fst g (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)))
            Q.obj inferInstance) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  let p : (qcatArrow A).obj ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj) := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let e0 := fhIhomDeltaZeroIso A
  let σ : (Δ[n + 2] : SSet.{u}) ⟶ A.obj := g ≫ e0.hom
  have hp_eq : p ≫ e0.hom = (qcatArrowCod A).hom :=
    internalHomPrecomp_delta0_comp_fhIhomDeltaZeroIso A
  have hbase := qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
    A n k hk0 hkn σ Q
  let isoTop : pullback g p ≅ pullback σ (qcatArrowCod A).hom :=
    { hom := pullback.lift (pullback.fst g p) (pullback.snd g p) (by
        dsimp only [σ]
        rw [← Category.assoc, pullback.condition, Category.assoc, hp_eq])
      inv := pullback.lift (pullback.fst σ (qcatArrowCod A).hom)
        (pullback.snd σ (qcatArrowCod A).hom) (by
        have hc : (pullback.fst σ (qcatArrowCod A).hom ≫ g) ≫ e0.hom =
            (pullback.snd σ (qcatArrowCod A).hom ≫ p) ≫ e0.hom := by
          rw [Category.assoc, Category.assoc, hp_eq]
          exact pullback.condition (f := σ) (g := (qcatArrowCod A).hom)
        exact (cancel_mono e0.hom).1 hc)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let isoBot : pullback (SSet.horn (n + 2) k).ι (pullback.fst g p) ≅
      pullback ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom :=
    { hom := pullback.lift (pullback.fst _ (pullback.fst g p))
        (pullback.snd _ (pullback.fst g p) ≫ pullback.snd g p) (by
        dsimp only [σ]
        calc
          pullback.fst _ (pullback.fst g p) ≫ (SSet.horn (n + 2) k).ι ≫ g ≫ e0.hom
              = (pullback.fst _ (pullback.fst g p) ≫ (SSet.horn (n + 2) k).ι) ≫ g ≫ e0.hom := by
                simp only [Category.assoc]
          _ = (pullback.snd _ (pullback.fst g p) ≫ pullback.fst g p) ≫ g ≫ e0.hom := by
                rw [pullback.condition]
          _ = pullback.snd _ (pullback.fst g p) ≫ (pullback.fst g p ≫ g) ≫ e0.hom := by
                simp only [Category.assoc]
          _ = pullback.snd _ (pullback.fst g p) ≫ (pullback.snd g p ≫ p) ≫ e0.hom := by
                rw [pullback.condition]
          _ = (pullback.snd _ (pullback.fst g p) ≫ pullback.snd g p) ≫ (qcatArrowCod A).hom := by
                simp only [Category.assoc, hp_eq])
      inv := pullback.lift (pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom)
        (pullback.lift (pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom ≫ (SSet.horn (n + 2) k).ι)
          (pullback.snd ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom) (by
            have hc : ((pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom ≫
                (SSet.horn (n + 2) k).ι) ≫ g) ≫ e0.hom =
                (pullback.snd ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom ≫ p) ≫ e0.hom := by
              rw [Category.assoc (pullback.snd _ _), hp_eq,
                ← pullback.condition (f := (SSet.horn (n + 2) k).ι ≫ σ)
                  (g := (qcatArrowCod A).hom)]
              dsimp only [σ]
              simp only [Category.assoc]
            exact (cancel_mono e0.hom).1 hc))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hcomm :
      pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p) ≫ isoTop.hom =
        isoBot.hom ≫
          pullback.map ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom
            σ (qcatArrowCod A).hom (SSet.horn (n + 2) k).ι (𝟙 (qcatArrow A).obj) (𝟙 A.obj)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) := by
    apply pullback.hom_ext <;> simp [isoTop, isoBot, pullback.condition]
  let eTopQ : internalHomQCat (pullback σ (qcatArrowCod A).hom) Q.obj inferInstance ≅
      internalHomQCat (pullback g p) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoTop.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoTop.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.inv isoTop.hom Q.obj).trans
          (by rw [isoTop.inv_hom_id]; exact internalHomPrecomp_id_fh _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.hom isoTop.inv Q.obj).trans
          (by rw [isoTop.hom_inv_id]; exact internalHomPrecomp_id_fh _ _) }
  let eBotQ : internalHomQCat (pullback ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom)
        Q.obj inferInstance ≅
      internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
        Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoBot.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoBot.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.inv isoBot.hom Q.obj).trans
          (by rw [isoBot.inv_hom_id]; exact internalHomPrecomp_id_fh _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.hom isoBot.inv Q.obj).trans
          (by rw [isoBot.hom_inv_id]; exact internalHomPrecomp_id_fh _ _) }
  have hmap :
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
            Q.obj inferInstance) =
      eTopQ.inv ≫
        functorQCatRestriction
          (pullback.map ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowCod A).hom
            σ (qcatArrowCod A).hom (SSet.horn (n + 2) k).ι (𝟙 (qcatArrow A).obj) (𝟙 A.obj)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q ≫
        eBotQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj =
      internalHomPrecomp isoTop.inv Q.obj ≫ internalHomPrecomp _ Q.obj ≫
        internalHomPrecomp isoBot.hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    congr 1
    rw [← hcomm, Category.assoc, isoTop.hom_inv_id, Category.comp_id]
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
      internalHomQCat (pullback g p) Q.obj inferInstance ⟶
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj inferInstance)
  rw [hmap]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_fh eTopQ.symm)
    (IsBicategoricalEquivalence.comp hbase (isBicategoricalEquivalence_of_iso_fh eBotQ))

/-- **Unconditional `InnerFibration`** for `pStarProdProj (internalHomPrecomp (δ 0) A.obj) Q.obj`
for ANY quasicategories `A` and `Q`. -/
theorem pStarProdProj_arrowCod_innerFibration (A Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj) :=
  pStarProdProj_innerFibration_of_simplex_horn_pullback _ Q
    (arrowCod_internalHomPrecomp_simplex_horn_bicategoricalEquivalence A Q)

/-- **Unconditional simplex inner-horn pullback stability for the pulled-back target base-change
projection `pullback.fst r0 pL`**. -/
theorem targetBaseChange_proj_simplex_horn_bicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj)) :
    let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL))) Q.obj) :
        internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
            Q.obj inferInstance) := by
  intro r0 pL
  have _ : SSet.Quasicategory Q.obj := Q.property
  let gL : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) := g ≫ r0
  have hbase := arrowCod_internalHomPrecomp_simplex_horn_bicategoricalEquivalence L Q n k hk0 hkn gL
  let isoTop : pullback g (pullback.fst r0 pL) ≅ pullback gL pL :=
    { hom := pullback.lift (pullback.fst g (pullback.fst r0 pL))
        (pullback.snd g (pullback.fst r0 pL) ≫ pullback.snd r0 pL) (by
        dsimp only [gL]
        rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, ← Category.assoc])
      inv := pullback.lift (pullback.fst gL pL)
        (pullback.lift (pullback.fst gL pL ≫ g) (pullback.snd gL pL)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext <;> simp [pullback.condition]
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let isoBot : pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)) ≅
      pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL) :=
    { hom := pullback.lift (pullback.fst _ (pullback.fst g (pullback.fst r0 pL)))
        (pullback.snd _ (pullback.fst g (pullback.fst r0 pL)) ≫ isoTop.hom) (by
        rw [Category.assoc, show isoTop.hom ≫ pullback.fst gL pL =
          pullback.fst g (pullback.fst r0 pL) from pullback.lift_fst _ _ _]
        exact pullback.condition)
      inv := pullback.lift (pullback.fst _ (pullback.fst gL pL))
        (pullback.snd _ (pullback.fst gL pL) ≫ isoTop.inv) (by
        rw [Category.assoc, show isoTop.inv ≫ pullback.fst g (pullback.fst r0 pL) =
          pullback.fst gL pL from pullback.lift_fst _ _ _]
        exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc, isoTop.hom_inv_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc, isoTop.inv_hom_id] }
  have hcomm :
      pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)) ≫ isoTop.hom =
        isoBot.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst gL pL) := by
    simp [isoBot]
  let eTopQ : internalHomQCat (pullback gL pL) Q.obj inferInstance ≅
      internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoTop.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoTop.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.inv isoTop.hom Q.obj).trans
          (by rw [isoTop.inv_hom_id]; exact internalHomPrecomp_id_fh _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.hom isoTop.inv Q.obj).trans
          (by rw [isoTop.hom_inv_id]; exact internalHomPrecomp_id_fh _ _) }
  let eBotQ : internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL))
        Q.obj inferInstance ≅
      internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
        Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoBot.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoBot.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.inv isoBot.hom Q.obj).trans
          (by rw [isoBot.inv_hom_id]; exact internalHomPrecomp_id_fh _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.hom isoBot.inv Q.obj).trans
          (by rw [isoBot.hom_inv_id]; exact internalHomPrecomp_id_fh _ _) }
  have hmap :
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL))) Q.obj) :
        internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
            Q.obj inferInstance) =
      eTopQ.inv ≫
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst gL pL)) Q.obj) :
          internalHomQCat (pullback gL pL) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL))
              Q.obj inferInstance) ≫
        eBotQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj =
      internalHomPrecomp isoTop.inv Q.obj ≫ internalHomPrecomp _ Q.obj ≫
        internalHomPrecomp isoBot.hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, ← hcomm,
      Category.assoc, isoTop.hom_inv_id, Category.comp_id]
  dsimp only
  rw [hmap]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_fh eTopQ.symm)
    (IsBicategoricalEquivalence.comp hbase (isBicategoricalEquivalence_of_iso_fh eBotQ))

/-- **Unconditional `InnerFibration`** for `pStarProdProj` of the target base-change projection
`pullback.fst r0 pL`. -/
theorem pStarProdProj_targetBaseChange_innerFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u}) :
    let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    SSet.InnerFibration (pStarProdProj (pullback.fst r0 pL) Q.obj) :=
  pStarProdProj_innerFibration_of_simplex_horn_pullback _ Q
    (targetBaseChange_proj_simplex_horn_bicategoricalEquivalence ell Q)

/-- **Unconditional `hInner` for `directDG_verticalSourceLocalization_of_fiberwise_underSlice`**. -/
theorem directDG_verticalSource_hInner (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGHomotopyCoherentNerveQCat.obj)
        Q.obj) ∧
    SSet.InnerFibration
      (pStarProdProj
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGEquivalenceForcingQCat.obj))
        Q.obj) :=
  ⟨pStarProdProj_arrowDom_innerFibration directDGHomotopyCoherentNerveQCat Q,
   pStarProdProj_sourceBaseChange_innerFibration directDGCoherentNerveToLocalizedQCatMap Q⟩

/-- **Unconditional `hInner` for `directDG_verticalTargetLocalization_of_fiberwise_overSlice`**. -/
theorem directDG_verticalTarget_hInner (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGHomotopyCoherentNerveQCat.obj)
        Q.obj) ∧
    SSet.InnerFibration
      (pStarProdProj
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGEquivalenceForcingQCat.obj))
        Q.obj) :=
  ⟨pStarProdProj_arrowCod_innerFibration directDGHomotopyCoherentNerveQCat Q,
   pStarProdProj_targetBaseChange_innerFibration directDGCoherentNerveToLocalizedQCatMap Q⟩

end VerticalArrowInnerFibrations

/-! ## Section 2: Unconditional `IsJRepleteFiberwiseMarking` (`hRep`) for All Four Fibrations -/

section JRepleteFiberwiseMarkings

/-- The swap involution on `EquivalenceInterval.{u}` exchanging `zero` and `one`. -/
private def equivIntervalSwapFunctor : EquivalenceInterval.{u} ⥤ EquivalenceInterval.{u} where
  obj
    | .zero => .one
    | .one => .zero
  map _ := PUnit.unit

/-- The induced simplicial involution on `nerve EquivalenceInterval.{u}`. -/
private def equivIntervalSwap :
    CategoryTheory.nerve EquivalenceInterval.{u} ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
  CategoryTheory.nerveMap equivIntervalSwapFunctor

private lemma equivIntervalZero_comp_swap :
    equivalenceIntervalZeroInclusion.{u} ≫ equivIntervalSwap.{u} =
      equivalenceIntervalOneInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, equivalenceIntervalZeroInclusion, equivalenceIntervalOneInclusion,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private lemma equivIntervalOne_comp_swap :
    equivalenceIntervalOneInclusion.{u} ≫ equivIntervalSwap.{u} =
      equivalenceIntervalZeroInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, equivalenceIntervalZeroInclusion, equivalenceIntervalOneInclusion,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private lemma pStarProdEquiv_yoneda_fh {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    {U : SimplexCategoryᵒᵖ} (x : (pStarProd p Q).obj U) :
    pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)
      ⟨SSet.yonedaEquiv.symm x, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl⟩ = x.2 := by
  apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hpb_heq : ∀ {X Y : SSet.{u}} {f₁ f₂ : X ⟶ B} (hf : f₁ = f₂)
      {g₁ : pullback f₁ p ⟶ Y} {g₂ : pullback f₂ p ⟶ Y},
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ g₂ = g₁ → HEq g₁ g₂ := by
    intro X Y f₁ f₂ hf g₁ g₂ hg
    subst hf
    exact heq_of_eq (by simpa using hg.symm)
  have h1 : (SSet.yonedaEquiv ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
      x.1 := by
    have h2 := congrArg SSet.yonedaEquiv
      ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).2
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  refine Sigma.ext h1.symm ?_
  refine hpb_heq (congrArg SSet.yonedaEquiv.symm h1.symm) ?_
  have heqToHom_fst : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.fst f₂ p = pullback.fst f₁ p := by
    rintro _ _ rfl; simp
  have heqToHom_snd : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.snd f₂ p = pullback.snd f₁ p := by
    rintro _ _ rfl; simp
  have hEq : (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) :
      SSet.stdSimplex.obj U.unop ⟶ SSet.stdSimplex.obj U.unop) = 𝟙 _ :=
    Equiv.symm_apply_apply SSet.yonedaEquiv (𝟙 _)
  have hw :
      (pullback.fst
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) ≫
        SSet.yonedaEquiv.symm x.1 =
      pullback.snd
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫ p := by
    rw [Category.assoc, hEq, Category.id_comp]
    have hfeq : SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
        SSet.yonedaEquiv.symm x.1 := congrArg SSet.yonedaEquiv.symm h1
    conv_lhs => arg 2; rw [← hfeq]
    exact pullback.condition
  have hpb_id : eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
        (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        (pullback.snd _ p) hw =
      𝟙 (pullback (SSet.yonedaEquiv.symm x.1) p) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hEq, Category.comp_id, Category.id_comp]
      exact heqToHom_fst (congrArg SSet.yonedaEquiv.symm h1.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact heqToHom_snd (congrArg SSet.yonedaEquiv.symm h1.symm)
  change eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
      (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
      (pullback.snd _ p) hw ≫ x.2 = x.2
  rw [← Category.assoc, hpb_id, Category.id_comp]

private lemma edgeIsEquivalence_of_edge_eq_fh {Q : SSet.{u}} {a b c d : Q _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) : EdgeIsEquivalence e₂ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst ha; subst hb
  have heq : e₁ = e₂ := by cases e₁; cases e₂; congr
  exact heq ▸ he

private lemma edgeIsEquivalence_map_fh {X Y : SSet.{u}} (f : X ⟶ Y) {a b : X _⦋0⦌}
    {e : SSet.Edge a b} (he : EdgeIsEquivalence e) : EdgeIsEquivalence (e.map f) := by
  have : IsIso (edgeHomotopyClass e) := he
  exact Functor.map_isIso (SSet.hoFunctor.map f).toFunctor (edgeHomotopyClass e)

private lemma internalHomVertexMap_postcomp_fh {K X Y : SSet.{u}} (f : X ⟶ Y)
    (a : ((ihom K).obj X) _⦋0⦌) :
    internalHomVertexMap K Y (((ihom K).map f).app (op ⦋0⦌) a) =
      internalHomVertexMap K X a ≫ f := by
  dsimp only [internalHomVertexMap, MonoidalClosed.uncurry']
  have hu : (SSet.unitHomEquiv ((ihom K).obj Y)).symm (((ihom K).map f).app (op ⦋0⦌) a) =
      (SSet.unitHomEquiv ((ihom K).obj X)).symm a ≫ (ihom K).map f := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    exact (congrArg (((ihom K).map f).app (op ⦋0⦌))
      ((SSet.unitHomEquiv ((ihom K).obj X)).apply_symm_apply a)).symm
  rw [hu, Category.assoc, ← MonoidalClosed.uncurry_natural_right]

/-- **General `IsJRepleteFiberwiseMarking` theorem**:
for ANY `QCatIsofibration p : E ⟶ B` between quasicategories and ANY arrow-replete edge marking
`W` on `E`, `IsJRepleteFiberwiseMarking W p Q.obj` holds for every quasicategory `Q`. -/
theorem isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete
    {E B : SSet.QCat.{u}} (p : E.obj ⟶ B.obj) (hp : QCatIsofibration p)
    (W : EdgeMarking E.obj)
    (hW : have : SSet.Quasicategory E.obj := E.property; EdgeMarkingArrowReplete W)
    (Q : SSet.QCat.{u}) :
    IsJRepleteFiberwiseMarking W p Q.obj := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory Q.obj := Q.property
  intro l hl0 x
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  let v0Simp : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hx_cases : x = equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌) v0Simp ∨
      x = equivalenceIntervalOneInclusion.{u}.app (op ⦋0⦌) v0Simp := by
    cases h : CategoryTheory.nerveEquiv x with
    | zero =>
      left
      apply CategoryTheory.nerveEquiv.injective
      rw [h]
      change equivalenceIntervalZero.{u} = CategoryTheory.nerveEquiv
        (SSet.yonedaEquiv equivalenceIntervalZeroInclusion.{u})
      rw [equivalenceIntervalZeroInclusion, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    | one =>
      right
      apply CategoryTheory.nerveEquiv.injective
      rw [h]
      change equivalenceIntervalOne.{u} = CategoryTheory.nerveEquiv
        (SSet.yonedaEquiv equivalenceIntervalOneInclusion.{u})
      rw [equivalenceIntervalOneInclusion, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases hx_cases with rfl | rfl
  · exact hl0
  · -- Vertex `x` is `1 ∈ J`.
    dsimp only [vfMarkedPStarProd] at hl0 ⊢
    rw [mem_fullSubcomplexOnVertices_zero_iff] at hl0 ⊢
    let v₀ := l.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌) v0Simp)
    let v₁ := l.app (op ⦋0⦌) (equivalenceIntervalOneInclusion.{u}.app (op ⦋0⦌) v0Simp)
    let g : J ⟶ B.obj := l ≫ pStarProdProj p Q.obj
    let F : pullback g p ⟶ Q.obj := pStarProdEquiv p Q.obj g ⟨l, rfl⟩
    have hg0 : equivalenceIntervalZeroInclusion.{u} ≫ g = SSet.yonedaEquiv.symm v₀.1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hg1 : equivalenceIntervalOneInclusion.{u} ≫ g = SSet.yonedaEquiv.symm v₁.1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hF0 : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm v₀.1) p ≫
        equivalenceIntervalZeroInclusion.{u})
        (pullback.snd (SSet.yonedaEquiv.symm v₀.1) p)
        (by rw [Category.assoc, hg0]; exact pullback.condition) ≫ F = v₀.2 := by
      have hnat := pStarProdEquiv_natural p Q.obj equivalenceIntervalZeroInclusion.{u} hg0 ⟨l, rfl⟩
      rw [← hnat]
      have hsub : (⟨equivalenceIntervalZeroInclusion.{u} ≫ l, by
          rw [Category.assoc]; exact hg0⟩ :
          { h : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm v₀.1 }) =
        ⟨SSet.yonedaEquiv.symm v₀, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl⟩ := by
        apply Subtype.ext
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hsub]
      exact pStarProdEquiv_yoneda_fh p Q.obj v₀
    have hF1 : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm v₁.1) p ≫
        equivalenceIntervalOneInclusion.{u})
        (pullback.snd (SSet.yonedaEquiv.symm v₁.1) p)
        (by rw [Category.assoc, hg1]; exact pullback.condition) ≫ F = v₁.2 := by
      have hnat := pStarProdEquiv_natural p Q.obj equivalenceIntervalOneInclusion.{u} hg1 ⟨l, rfl⟩
      rw [← hnat]
      have hsub : (⟨equivalenceIntervalOneInclusion.{u} ≫ l, by
          rw [Category.assoc]; exact hg1⟩ :
          { h : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm v₁.1 }) =
        ⟨SSet.yonedaEquiv.symm v₁, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl⟩ := by
        apply Subtype.ext
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hsub]
      exact pStarProdEquiv_yoneda_fh p Q.obj v₁
    -- Take any `W`-marked edge `e₁` in the fiber over `v₁.1`.
    intro e₁ he₁
    let e₁Map : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm v₁.1) p :=
      SSet.yonedaEquiv.symm e₁
    let eE₁ : E.obj _⦋1⦌ := (pullback.snd (SSet.yonedaEquiv.symm v₁.1) p).app (op ⦋1⦌) e₁
    have heE₁ : W.marked eE₁ := he₁
    -- Lift `arrowVertexOfEdge eE₁` along the `QCatIsofibration` `(ihom Δ[1]).map p`.
    have hIhomIso : QCatIsofibration ((ihom (Δ[1] : SSet.{u})).map p) :=
      qcatIsofibration_ihom_map p hp (Δ[1] : SSet.{u})
    have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u}
        ((ihom (Δ[1] : SSet.{u})).map p) := hIhomIso.liftEquivInterval
    let gSwap : J ⟶ B.obj := equivIntervalSwap.{u} ≫ g
    let gConst : J ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj :=
      MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) J ≫ gSwap)
    let topMap : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.obj :=
      SSet.yonedaEquiv.symm (arrowVertexOfEdge eE₁)
    have hsq : topMap ≫ (ihom (Δ[1] : SSet.{u})).map p =
        equivalenceIntervalZeroInclusion.{u} ≫ gConst := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      have htop : MonoidalClosed.uncurry topMap =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm eE₁ := by
        have h1 : (SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj E.obj)
              (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eE₁)))) =
            (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
              CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
              MonoidalClosed.curry' (SSet.yonedaEquiv.symm eE₁) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          rfl
        dsimp only [topMap, arrowVertexOfEdge]
        rw [h1, MonoidalClosed.uncurry_natural_left]
        have hun : MonoidalClosed.uncurry (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eE₁)) =
            (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.yonedaEquiv.symm eE₁ := by
          dsimp only [MonoidalClosed.curry']
          rw [MonoidalClosed.uncurry_curry]
        rw [hun, ← Category.assoc]
        congr 1
      rw [htop, Category.assoc]
      have heE₁_p : SSet.yonedaEquiv.symm eE₁ ≫ p =
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ SSet.yonedaEquiv.symm v₁.1 := by
        have h1 : SSet.yonedaEquiv.symm eE₁ = e₁Map ≫ pullback.snd (SSet.yonedaEquiv.symm v₁.1) p := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [h1, Category.assoc, ← pullback.condition, ← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [heE₁_p, ← Category.assoc]
      have hright : ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalZeroInclusion.{u}) ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) J ≫ gSwap =
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm v₁.1 := by
        dsimp only [gSwap]
        rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
          ← Category.assoc equivalenceIntervalZeroInclusion.{u}, equivIntervalZero_comp_swap, hg1]
      rw [hright]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    let sqLift : CommSq topMap equivalenceIntervalZeroInclusion.{u}
        ((ihom (Δ[1] : SSet.{u})).map p) gConst := ⟨hsq⟩
    let H : J ⟶ (ihom (Δ[1] : SSet.{u})).obj E.obj := sqLift.lift
    have hH0 : equivalenceIntervalZeroInclusion.{u} ≫ H = topMap := sqLift.fac_left
    have hHp : H ≫ (ihom (Δ[1] : SSet.{u})).map p = gConst := sqLift.fac_right
    -- Extract the edge `eE₀` at vertex `1 ∈ J` of `H`, and show `W.marked eE₀` by arrow-repleteness.
    let a₁ : ((ihom (Δ[1] : SSet.{u})).obj E.obj) _⦋0⦌ :=
      H.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌) v0Simp)
    let a₀ : ((ihom (Δ[1] : SSet.{u})).obj E.obj) _⦋0⦌ :=
      H.app (op ⦋0⦌) (equivalenceIntervalOneInclusion.{u}.app (op ⦋0⦌) v0Simp)
    have ha₁_eq : a₁ = arrowVertexOfEdge eE₁ := by
      have h := congrFun (congrArg (fun m ↦ m.app (op ⦋0⦌)) hH0) v0Simp
      exact h.trans (by
        change SSet.yonedaEquiv topMap = arrowVertexOfEdge eE₁
        exact Equiv.apply_symm_apply SSet.yonedaEquiv _)
    let αJ : SSet.Edge (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌) v0Simp)
        (equivalenceIntervalOneInclusion.{u}.app (op ⦋0⦌) v0Simp) :=
      ⟨(CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge, by
        apply CategoryTheory.nerveEquiv.injective
        change equivalenceIntervalZero.{u} = CategoryTheory.nerveEquiv
          (SSet.yonedaEquiv equivalenceIntervalZeroInclusion.{u})
        rw [equivalenceIntervalZeroInclusion, Equiv.apply_symm_apply, Equiv.apply_symm_apply], by
        apply CategoryTheory.nerveEquiv.injective
        change equivalenceIntervalOne.{u} = CategoryTheory.nerveEquiv
          (SSet.yonedaEquiv equivalenceIntervalOneInclusion.{u})
        rw [equivalenceIntervalOneInclusion, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    have hαE : EdgeIsEquivalence (αJ.map H) :=
      edgeIsEquivalence_map_fh H (edgeIsEquivalence_nerve_equivInterval αJ)
    have heE₁_vert : (internalHomVertexMap (Δ[1] : SSet.{u}) E.obj a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = eE₁ := by
      rw [ha₁_eq]
      dsimp only [internalHomVertexMap, arrowVertexOfEdge]
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv eE₁
    let eE₀ : E.obj _⦋1⦌ :=
      (internalHomVertexMap (Δ[1] : SSet.{u}) E.obj a₀).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have heE₀_marked : W.marked eE₀ := hW (αJ.map H) hαE (by rw [heE₁_vert]; exact heE₁)
    -- Lift `MonoidalClosed.uncurry H : Δ[1] ⊗ J ⟶ E.obj` into `pullback g p`.
    have hH_unc_p : MonoidalClosed.uncurry H ≫ p =
        (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) J ≫ equivIntervalSwap.{u}) ≫ g := by
      rw [← MonoidalClosed.uncurry_natural_right, hHp, MonoidalClosed.uncurry_curry, Category.assoc]
    let Hpb : (Δ[1] : SSet.{u}) ⊗ J ⟶ pullback g p :=
      pullback.lift (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) J ≫ equivIntervalSwap.{u})
        (MonoidalClosed.uncurry H) hH_unc_p.symm
    -- Curry `Hpb ≫ F : Δ[1] ⊗ J ⟶ Q.obj` to a `J`-map `HQ : J ⟶ Fun(Δ[1], Q)`.
    let HQ : J ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj := MonoidalClosed.curry (Hpb ≫ F)
    -- Helper: uncurrying `yonedaEquiv.symm a : Δ[0] ⟶ (ihom Δ[1]).obj X`.
    have hunc_vert : ∀ {X : SSet.{u}} (a : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌),
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm a) =
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            internalHomVertexMap (Δ[1] : SSet.{u}) X a := by
      intro X a
      have h1 : (SSet.yonedaEquiv.symm a : (Δ[0] : SSet.{u}) ⟶ _) =
          (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
            CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
            (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)).symm a := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        exact ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)).apply_symm_apply a).symm
      rw [h1, MonoidalClosed.uncurry_natural_left]
      dsimp only [internalHomVertexMap, MonoidalClosed.uncurry']
      rw [← Category.assoc]
      congr 1
    let sec : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    have hsec : sec ≫ CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) =
        𝟙 (Δ[1] : SSet.{u}) := CartesianMonoidalCategory.lift_fst _ _
    have hunc1 : ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalOneInclusion.{u}) ≫
        MonoidalClosed.uncurry H =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          internalHomVertexMap (Δ[1] : SSet.{u}) E.obj a₀ := by
      rw [← MonoidalClosed.uncurry_natural_left]
      have heq : equivalenceIntervalOneInclusion.{u} ≫ H = SSet.yonedaEquiv.symm a₀ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [heq, hunc_vert]
    let e₀Map : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm v₀.1) p :=
      pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (internalHomVertexMap (Δ[1] : SSet.{u}) E.obj a₀) (by
          have h2 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              internalHomVertexMap (Δ[1] : SSet.{u}) E.obj a₀ ≫ p =
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
                SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
                SSet.yonedaEquiv.symm v₀.1 := by
            rw [← Category.assoc, ← hunc1, Category.assoc, hH_unc_p,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalOneInclusion.{u}),
              CartesianMonoidalCategory.whiskerLeft_snd_assoc,
              Category.assoc, equivIntervalOne_comp_swap, hg0, ← Category.assoc]
            congr 1
            exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          have h3 := congrArg (fun m ↦ sec ≫ m) h2
          simp only [← Category.assoc, hsec, Category.id_comp] at h3
          exact h3.symm)
    have h1_pb : ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalOneInclusion.{u}) ≫ Hpb =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          e₀Map ≫
          pullback.lift (pullback.fst (SSet.yonedaEquiv.symm v₀.1) p ≫
            equivalenceIntervalZeroInclusion.{u})
            (pullback.snd (SSet.yonedaEquiv.symm v₀.1) p)
            (by rw [Category.assoc, hg0]; exact pullback.condition) := by
      apply pullback.hom_ext
      · simp only [Hpb, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, equivIntervalOne_comp_swap, ← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [Hpb, Category.assoc, pullback.lift_snd]
        rw [pullback.lift_snd]
        exact hunc1
    -- Similarly at `0 ∈ J`, `Hpb` recovers `e₁Map` in the fiber over `v₁.1`.
    have h0_pb : ((Δ[1] : SSet.{u}) ◁ equivalenceIntervalZeroInclusion.{u}) ≫ Hpb =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          e₁Map ≫
          pullback.lift (pullback.fst (SSet.yonedaEquiv.symm v₁.1) p ≫
            equivalenceIntervalOneInclusion.{u})
            (pullback.snd (SSet.yonedaEquiv.symm v₁.1) p)
            (by rw [Category.assoc, hg1]; exact pullback.condition) := by
      apply pullback.hom_ext
      · simp only [Hpb, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, equivIntervalZero_comp_swap, ← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [Hpb, Category.assoc, pullback.lift_snd]
        rw [← MonoidalClosed.uncurry_natural_left, hH0, hunc_vert]
        have h1 : e₁Map ≫ pullback.snd (SSet.yonedaEquiv.symm v₁.1) p = SSet.yonedaEquiv.symm eE₁ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [h1]
        dsimp only [topMap, internalHomVertexMap, arrowVertexOfEdge]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    let e₀ : (pullback (SSet.yonedaEquiv.symm v₀.1) p) _⦋1⦌ := SSet.yonedaEquiv e₀Map
    have he₀_marked : (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm v₀.1) p) W).marked e₀ := by
      change W.marked ((pullback.snd (SSet.yonedaEquiv.symm v₀.1) p).app (op ⦋1⦌) (SSet.yonedaEquiv e₀Map))
      rw [← SSet.yonedaEquiv_comp]
      rw [pullback.lift_snd]
      exact heE₀_marked
    have he₀_eq : EdgeIsEquivalence ((SSet.Edge.mk' e₀).map v₀.2) := hl0 e₀ he₀_marked
    -- Now `equivIntervalSwap ≫ HQ` gives an arrow-equivalence in `Q` from `v₀.2(e₀)` to `v₁.2(e₁)`.
    let q₀ : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋0⦌ :=
      (equivIntervalSwap.{u} ≫ HQ).app (op ⦋0⦌)
        (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌) v0Simp)
    let q₁ : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋0⦌ :=
      (equivIntervalSwap.{u} ≫ HQ).app (op ⦋0⦌)
        (equivalenceIntervalOneInclusion.{u}.app (op ⦋0⦌) v0Simp)
    have hαQ : EdgeIsEquivalence (αJ.map (equivIntervalSwap.{u} ≫ HQ)) :=
      edgeIsEquivalence_map_fh (equivIntervalSwap.{u} ≫ HQ) (edgeIsEquivalence_nerve_equivInterval αJ)
    have hq₀_edge : (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₀).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = v₀.2.app (op ⦋1⦌) e₀ := by
      have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₀ = e₀Map ≫ v₀.2 := by
        have hq0_yon : SSet.yonedaEquiv.symm q₀ =
            equivalenceIntervalOneInclusion.{u} ≫ HQ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) v0Simp) equivIntervalZero_comp_swap
          exact congrArg (HQ.app (op ⦋0⦌)) h
        have h2 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₀ =
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              e₀Map ≫ v₀.2 := by
          rw [← hunc_vert, hq0_yon, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_curry, ← Category.assoc, h1_pb,
            Category.assoc, Category.assoc, hF0]
        have h3 := congrArg (fun m ↦ sec ≫ m) h2
        simpa [← Category.assoc, hsec] using h3
      rw [hmap]
      change SSet.yonedaEquiv (e₀Map ≫ v₀.2) = _
      rw [SSet.yonedaEquiv_comp]
    have hq₁_edge : (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = v₁.2.app (op ⦋1⦌) e₁ := by
      have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₁ = e₁Map ≫ v₁.2 := by
        have hq1_yon : SSet.yonedaEquiv.symm q₁ =
            equivalenceIntervalZeroInclusion.{u} ≫ HQ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have h := congrArg (fun m ↦ m.app (op ⦋0⦌) v0Simp) equivIntervalOne_comp_swap
          exact congrArg (HQ.app (op ⦋0⦌)) h
        have h2 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj q₁ =
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              e₁Map ≫ v₁.2 := by
          rw [← hunc_vert, hq1_yon, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_curry, ← Category.assoc, h0_pb,
            Category.assoc, Category.assoc, hF1]
        have h3 := congrArg (fun m ↦ sec ≫ m) h2
        simpa [← Category.assoc, hsec] using h3
      rw [hmap]
      change SSet.yonedaEquiv (e₁Map ≫ v₁.2) = _
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (v₁.2.app (op ⦋1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv e₁)
    have hres := edgeIsEquivalence_of_arrowEquivalence (αJ.map (equivIntervalSwap.{u} ≫ HQ)) hαQ
      (edgeIsEquivalence_of_edge_eq_fh (e₁ := (SSet.Edge.mk' e₀).map v₀.2) hq₀_edge.symm he₀_eq)
    exact edgeIsEquivalence_of_edge_eq_fh (e₁ := SSet.Edge.mk' _)
      (e₂ := (SSet.Edge.mk' e₁).map v₁.2) hq₁_edge hres

/-- Submarking variant of `isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete`:
if `W₀ ≤ W`, `W` is arrow-replete, and on every fiber over `b : B _⦋0⦌` inverting `W₀` implies
inverting `W`, then `IsJRepleteFiberwiseMarking W₀ p Q.obj` holds for every quasicategory `Q`. -/
theorem isJRepleteFiberwiseMarking_of_submarking_fiberwise_equiv
    {E B : SSet.QCat.{u}} (p : E.obj ⟶ B.obj) (hp : QCatIsofibration p)
    (W₀ W : EdgeMarking E.obj) (hle : ∀ e, W₀.marked e → W.marked e)
    (hW : have : SSet.Quasicategory E.obj := E.property; EdgeMarkingArrowReplete W)
    (Q : SSet.QCat.{u})
    (hfib : ∀ (b : B.obj _⦋0⦌) (φ : pullback (SSet.yonedaEquiv.symm b) p ⟶ Q.obj),
      InvertsMarkedEdges (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm b) p) W₀) φ →
      InvertsMarkedEdges (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm b) p) W) φ) :
    IsJRepleteFiberwiseMarking W₀ p Q.obj := by
  intro l hl0 x
  dsimp only [vfMarkedPStarProd] at hl0 ⊢
  rw [mem_fullSubcomplexOnVertices_zero_iff] at hl0 ⊢
  have hl0W : l.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ∈ (vfMarkedPStarProd W p Q.obj).obj (op ⦋0⦌) := by
    dsimp only [vfMarkedPStarProd]
    rw [mem_fullSubcomplexOnVertices_zero_iff]
    exact hfib _ _ hl0
  have hxW := isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete p hp W hW Q l hl0W x
  dsimp only [vfMarkedPStarProd] at hxW
  rw [mem_fullSubcomplexOnVertices_zero_iff] at hxW
  exact fun e he ↦ hxW e (hle _ he)

private lemma edgeMarkingArrowReplete_pullback {E B : SSet.{u}}
    [SSet.Quasicategory E] [SSet.Quasicategory B]
    (f : E ⟶ B) (W : EdgeMarking B) (hW : EdgeMarkingArrowReplete W) :
    EdgeMarkingArrowReplete (pullbackEdgeMarkingAlong f W) := by
  intro a₁ a₂ α hα ha₁
  have hα' : EdgeIsEquivalence (α.map ((ihom (Δ[1] : SSet.{u})).map f)) :=
    edgeIsEquivalence_map_fh ((ihom (Δ[1] : SSet.{u})).map f) hα
  have hnat : ∀ a : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌,
      (internalHomVertexMap (Δ[1] : SSet.{u}) B
        (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) a)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      f.app (op ⦋1⦌) ((internalHomVertexMap (Δ[1] : SSet.{u}) E a).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
    intro a
    rw [internalHomVertexMap_postcomp_fh f a]
    rfl
  change W.marked (f.app (op ⦋1⦌) _)
  rw [← hnat a₂]
  exact hW (α.map ((ihom (Δ[1] : SSet.{u})).map f)) hα' (by rw [hnat a₁]; exact ha₁)

private lemma edgeMarkingArrowReplete_pointwise {K Q : SSet.{u}}
    [SSet.Quasicategory Q] (W : EdgeMarking Q) (hW : EdgeMarkingArrowReplete W) :
    have : SSet.Quasicategory ((ihom K).obj Q) := quasicategory_ihom
    EdgeMarkingArrowReplete (pointwiseEdgeMarking K W) := by
  intro _ a₁ a₂ α hα ha₁ k
  exact edgeMarkingArrowReplete_pullback (internalHomEvaluationAtVertex K Q k) W hW α hα (ha₁ k)

/-- **Unconditional `hRep` for `underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`**. -/
theorem directDG_underSliceLeftRoof_hRep
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      Q.obj := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have hpIso : QCatIsofibration (underSliceLeftRoofRightEval A W x) :=
    directDG_saturated_underSliceLeftRoofRightEval_qcatIsofibration x
  have : SSet.InnerFibration (underSliceLeftRoofRightEval A W x) := hpIso.innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof A W x) :=
    SSet.quasicategory_of_innerFibration (underSliceLeftRoofRightEval A W x)
  have hEqM : underSliceLeftRoofMarking A W x =
      pullbackEdgeMarkingAlong (underSliceLeftRoofRightEval A W x) W :=
    underSliceLeftRoofMarking_eq_pullback_rightEval_of_twoOfThree A W
      directDG_saturatedEdgeMarking_twoOfThree x
  have hRep : EdgeMarkingArrowReplete (underSliceLeftRoofMarking A W x) := by
    rw [hEqM]
    exact edgeMarkingArrowReplete_pullback (underSliceLeftRoofRightEval A W x) W
      directDG_saturatedEdgeMarking_arrowReplete
  exact isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete
    (E := ⟨underSliceLeftRoof A W x, inferInstance⟩) (B := A)
    (underSliceLeftRoofRightEval A W x) hpIso (underSliceLeftRoofMarking A W x) hRep Q

/-- **Unconditional `hRep` for `overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`**. -/
theorem directDG_overSliceRightRoof_hRep
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      Q.obj := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have hpIso : QCatIsofibration (overSliceRightRoofLeftEval A W x) :=
    directDG_saturated_overSliceRightRoofLeftEval_qcatIsofibration x
  have : SSet.InnerFibration (overSliceRightRoofLeftEval A W x) := hpIso.innerFibration
  have : SSet.Quasicategory (overSliceRightRoof A W x) :=
    SSet.quasicategory_of_innerFibration (overSliceRightRoofLeftEval A W x)
  have hEqM : overSliceRightRoofMarking A W x =
      pullbackEdgeMarkingAlong (overSliceRightRoofLeftEval A W x) W :=
    overSliceRightRoofMarking_eq_pullback_leftEval_of_twoOfThree A W
      directDG_saturatedEdgeMarking_twoOfThree x
  have hRep : EdgeMarkingArrowReplete (overSliceRightRoofMarking A W x) := by
    rw [hEqM]
    exact edgeMarkingArrowReplete_pullback (overSliceRightRoofLeftEval A W x) W
      directDG_saturatedEdgeMarking_arrowReplete
  exact isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete
    (E := ⟨overSliceRightRoof A W x, inferInstance⟩) (B := A)
    (overSliceRightRoofLeftEval A W x) hpIso (overSliceRightRoofMarking A W x) hRep Q

private lemma endpointVertex_eq_yonedaEquiv_symm_fh (Q : SSet.{u}) (x : Q _⦋0⦌) :
    endpointVertex Q x = SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (SSet.const x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x
  simp [SSet.const]

private lemma ihomDelta1OpHom_comp_eval1_fh (Q : SSet.{u}) :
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

private lemma edgeTargetFiberSource_rightFibration_fh
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    RightFibration (edgeTargetFiberSource Q x) := by
  rw [rightFibration_iff_leftFibration_op]
  let Qop := SSet.opFunctor.{u}.obj Q
  let xop : Qop _⦋0⦌ := SSet.opObjEquiv.symm x
  have : SSet.Quasicategory Qop := inferInstance
  have : LeftFibration (edgeSourceFiberTarget Qop xop) := inferInstance
  let e0 : SSet.opFunctor.{u}.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    { hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ SSet.stdSimplex.objEquiv.symm
                  (SimplexCategory.const _ ⦋0⦌ 0)
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      inv := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ SSet.opObjEquiv.symm
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
        apply SSet.stdSimplex.objEquiv.injective; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm) }
  have hpt : e0.hom ≫ endpointVertex Qop xop = SSet.opFunctor.{u}.map (endpointVertex Q x) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
    apply SSet.opObjEquiv.injective
    rfl
  let pbOp : IsPullback
      (SSet.opFunctor.{u}.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.{u}.map (pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.{u}.map (endpointVertex Q x))
      (SSet.opFunctor.{u}.map (internalHomEdgeEval₁ Q)) :=
    (IsPullback.of_hasPullback (endpointVertex Q x) (internalHomEdgeEval₁ Q)).map SSet.opFunctor.{u}
  let eFib : SSet.opFunctor.{u}.obj (edgeTargetFiber Q x) ≅ edgeSourceFiber Qop xop :=
    (IsPullback.of_iso pbOp (Iso.refl _) e0 (ihomDelta1OpIso Q) (Iso.refl _)
      (fst' := SSet.opFunctor.{u}.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ e0.hom)
      (snd' := SSet.opFunctor.{u}.map (pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ (ihomDelta1OpIso Q).hom)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (by simpa using hpt.symm)
      (by exact (ihomDelta1OpHom_comp_eval0 Q).symm)).isoPullback
  let eArr : Arrow.mk (SSet.opFunctor.{u}.map (edgeTargetFiberSource Q x)) ≅
      Arrow.mk (edgeSourceFiberTarget Qop xop) :=
    Arrow.isoMk eFib (Iso.refl Qop) (by
      change eFib.hom ≫ pullback.snd _ _ ≫ internalHomEdgeEval₁ Qop =
        SSet.opFunctor.{u}.map (pullback.snd _ _ ≫ internalHomEdgeEval₀ Q)
      rw [← Category.assoc, IsPullback.isoPullback_hom_snd]
      change SSet.opFunctor.map (pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫
          ihomDelta1OpHom Q ≫ internalHomEdgeEval₁ Q.op = _
      rw [ihomDelta1OpHom_comp_eval1_fh, ← Functor.map_comp])
  exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff eArr).mpr LeftFibration.mem⟩

/-- **Unconditional `hRep` for `directDG_verticalSourceLocalization_of_fiberwise_underSlice`**. -/
theorem directDG_verticalSource_hRep (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat.obj)
      Q.obj := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W₀ := directDGQCatEdgeMarking
  let W := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj
  have hpIso : QCatIsofibration p :=
    qcatIsofibration_functorQCatRestriction
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A
  have hle : ∀ e, (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W).marked e :=
    fun e he k ↦ edgeIsEquivalence_of_edge_eq_fh
      (e₁ := (SSet.Edge.mk' _).map ell.hom) (e₂ := SSet.Edge.mk' _) rfl
      (directDGQCat_invertsMarkedEdges _ (he k))
  have hWRep : EdgeMarkingArrowReplete (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) :=
    edgeMarkingArrowReplete_pointwise W directDG_saturatedEdgeMarking_arrowReplete
  apply isJRepleteFiberwiseMarking_of_submarking_fiberwise_equiv
    (E := ⟨(ihom (Δ[1] : SSet.{1})).obj A.obj, inferInstance⟩)
    (B := ⟨(ihom (Δ[0] : SSet.{1})).obj A.obj, inferInstance⟩)
    p hpIso (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)
    (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) hle hWRep Q
  intro b
  rw [← endpointVertex_eq_yonedaEquiv_symm_fh]
  intro φ hφ
  -- Transport across `sourceBaseChangeFiber₁Iso A.obj b : pullback (endpointVertex _ b) p ≅ edgeSourceFiber A.obj x`.
  let iso := sourceBaseChangeFiber₁Iso A.obj b
  have hm0 := sourceBaseChangeFiber₁Iso_marking W₀ b
  have hmW := sourceBaseChangeFiber₁Iso_marking W b
  have hφ_iso : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W₀)
      (iso.inv ≫ φ) := by
    intro e he
    have he' : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p)
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)).marked (iso.inv.app (op ⦋1⦌) e) := by
      have h := congrFun (congrArg EdgeMarking.marked hm0) (iso.inv.app (op ⦋1⦌) e)
      rw [h]
      change (underSliceMarking A.obj W₀ _).marked ((iso.inv ≫ iso.hom).app (op ⦋1⦌) e)
      rw [iso.inv_hom_id]
      exact he
    exact edgeIsEquivalence_of_edge_eq_fh
      (e₁ := (SSet.Edge.mk' (iso.inv.app (op ⦋1⦌) e)).map φ)
      (e₂ := (SSet.Edge.mk' e).map (iso.inv ≫ φ)) rfl (hφ (iso.inv.app (op ⦋1⦌) e) he')
  have hφ_iso_W : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W)
      (iso.inv ≫ φ) :=
    leftFibration_inverts_of_arrowIso_surj (edgeSourceFiberTarget A.obj _) W₀ W
      (fun e he ↦ saturatedEdgeMarking_directDG_exists_marked_arrowIso e he)
      Q (iso.inv ≫ φ) hφ_iso
  intro e he
  have he' : (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W).marked
      (iso.hom.app (op ⦋1⦌) e) := by
    have h := congrFun (congrArg EdgeMarking.marked hmW) e
    exact h.mp he
  have heq := hφ_iso_W (iso.hom.app (op ⦋1⦌) e) he'
  have hcomp : (iso.hom ≫ iso.inv ≫ φ).app (op ⦋1⦌) e = φ.app (op ⦋1⦌) e := by
    rw [← Category.assoc, iso.hom_inv_id, Category.id_comp]
  exact edgeIsEquivalence_of_edge_eq_fh
    (e₁ := (SSet.Edge.mk' (iso.hom.app (op ⦋1⦌) e)).map (iso.inv ≫ φ))
    (e₂ := (SSet.Edge.mk' e).map φ) hcomp heq

/-- **Unconditional `hRep` for `directDG_verticalTargetLocalization_of_fiberwise_overSlice`**. -/
theorem directDG_verticalTarget_hRep (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat.obj)
      Q.obj := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W₀ := directDGQCatEdgeMarking
  let W := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj
  have hpIso : QCatIsofibration p :=
    qcatIsofibration_functorQCatRestriction
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A
  have hle : ∀ e, (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W).marked e :=
    fun e he k ↦ edgeIsEquivalence_of_edge_eq_fh
      (e₁ := (SSet.Edge.mk' _).map ell.hom) (e₂ := SSet.Edge.mk' _) rfl
      (directDGQCat_invertsMarkedEdges _ (he k))
  have hWRep : EdgeMarkingArrowReplete (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) :=
    edgeMarkingArrowReplete_pointwise W directDG_saturatedEdgeMarking_arrowReplete
  apply isJRepleteFiberwiseMarking_of_submarking_fiberwise_equiv
    (E := ⟨(ihom (Δ[1] : SSet.{1})).obj A.obj, inferInstance⟩)
    (B := ⟨(ihom (Δ[0] : SSet.{1})).obj A.obj, inferInstance⟩)
    p hpIso (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)
    (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) hle hWRep Q
  intro b
  rw [← endpointVertex_eq_yonedaEquiv_symm_fh]
  intro φ hφ
  let iso := targetBaseChangeFiber₁Iso A.obj b
  have hm0 := targetBaseChangeFiber₁Iso_marking W₀ b
  have hmW := targetBaseChangeFiber₁Iso_marking W b
  have hφ_iso : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeTargetFiberSource A.obj _) W₀)
      (iso.inv ≫ φ) := by
    intro e he
    have he' : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p)
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)).marked (iso.inv.app (op ⦋1⦌) e) := by
      have h := congrFun (congrArg EdgeMarking.marked hm0) (iso.inv.app (op ⦋1⦌) e)
      rw [h]
      change (edgeTargetFiberMarking A.obj W₀ _).marked ((iso.inv ≫ iso.hom).app (op ⦋1⦌) e)
      rw [iso.inv_hom_id]
      exact he
    exact edgeIsEquivalence_of_edge_eq_fh
      (e₁ := (SSet.Edge.mk' (iso.inv.app (op ⦋1⦌) e)).map φ)
      (e₂ := (SSet.Edge.mk' e).map (iso.inv ≫ φ)) rfl (hφ (iso.inv.app (op ⦋1⦌) e) he')
  have hφ_iso_W : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeTargetFiberSource A.obj _) W)
      (iso.inv ≫ φ) := by
    exact @rightFibration_inverts_of_arrowIso_surj A _ (edgeTargetFiberSource A.obj _)
      (edgeTargetFiberSource_rightFibration_fh A.obj _) W₀ W
      (fun e he ↦ saturatedEdgeMarking_directDG_exists_marked_arrowIso e he)
      Q (iso.inv ≫ φ) hφ_iso
  intro e he
  have he' : (pullbackEdgeMarkingAlong (edgeTargetFiberSource A.obj _) W).marked
      (iso.hom.app (op ⦋1⦌) e) := by
    have h := congrFun (congrArg EdgeMarking.marked hmW) e
    exact h.mp he
  have heq := hφ_iso_W (iso.hom.app (op ⦋1⦌) e) he'
  have hcomp : (iso.hom ≫ iso.inv ≫ φ).app (op ⦋1⦌) e = φ.app (op ⦋1⦌) e := by
    rw [← Category.assoc, iso.hom_inv_id, Category.id_comp]
  exact edgeIsEquivalence_of_edge_eq_fh
    (e₁ := (SSet.Edge.mk' (iso.hom.app (op ⦋1⦌) e)).map (iso.inv ≫ φ))
    (e₂ := (SSet.Edge.mk' e).map φ) hcomp heq

end JRepleteFiberwiseMarkings

end FiberwiseHypotheses
end Infinity
end LeanLCAExactChallenge
