/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGCornerFirstStageLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGPathFiberwiseComparison
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer
import LeanLCAExactChallenge.Infinity.QCatFullSubcomplexLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv

/-!
# Unconditional Fiberwise Closure Hypotheses for `directDGCoherentNerveToLocalizedQCatMap`

This module proves concrete direct-DG fiberwise closure hypotheses needed to instantiate
`underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence` and
`overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence` from
`QCatLeftRoofRightPullbackEquiv.lean`:

- **Section 1 (`RightFibrationAndEquivOverBaseInnerFibrations`)**:
  - `pStarProdProj_innerFibration_of_rightFibration` (dual of `pStarProdProj_innerFibration` via
    `SSet.opFunctor`);
  - `pStarProdProj_innerFibration_of_bicategoricalEquivalence_over` (transporting simplex-horn
    pullback stability across any bicategorical equivalence between `QCatIsofibration`s over a
    quasicategory base);
  - `pStarProdProj_underSliceLeftRoofPullback_innerFibration` and
    `pStarProdProj_overSliceRightRoofPullback_innerFibration` (`hInner.2` for Group 1 & Group 2).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace FiberwiseClosure

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
open LeanLCAExactChallenge.Infinity.FullSubcomplexLocalization
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure

section RightFibrationAndEquivOverBaseInnerFibrations

private lemma isBicategoricalEquivalence_of_qcatIso_fc {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom :=
  isBicategoricalEquivalence_of_qcatIso e

private lemma isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc
    {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat B Q.obj inferInstance ⟶
          internalHomQCat A Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let e : internalHomQCat B Q.obj inferInstance ≅ internalHomQCat A Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp f Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp (inv f) Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp f Q.obj ≫ internalHomPrecomp (inv f) Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.inv_hom_id]
        dsimp only [internalHomPrecomp]; simp
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (inv f) Q.obj ≫ internalHomPrecomp f Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.hom_inv_id]
        dsimp only [internalHomPrecomp]; simp }
  exact isBicategoricalEquivalence_of_qcatIso_fc e

private def ihomOpDoubleIso_fc (A : SSet.{u}) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
    opQCat (internalHomQCat A (opQCat Q).obj inferInstance) ≅
      internalHomQCat A.op Q.obj inferInstance :=
  ObjectProperty.isoMk _
    (ihomOpIso A Q.obj.op ≪≫ (ihom A.op).mapIso (SSet.opFunctorCompOpFunctorIso.app Q.obj))

private lemma ihomOpDoubleIso_fc_natural {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
    opQCatMap
        (ObjectProperty.homMk (internalHomPrecomp f (opQCat Q).obj) :
          internalHomQCat B (opQCat Q).obj inferInstance ⟶
            internalHomQCat A (opQCat Q).obj inferInstance) ≫
      (ihomOpDoubleIso_fc A Q).hom =
    (ihomOpDoubleIso_fc B Q).hom ≫
      (ObjectProperty.homMk (internalHomPrecomp (SSet.opFunctor.map f) Q.obj) :
        internalHomQCat B.op Q.obj inferInstance ⟶
          internalHomQCat A.op Q.obj inferInstance) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change SSet.opFunctor.map (internalHomPrecomp f Q.obj.op) ≫
      ihomOpHom A Q.obj.op ≫ (ihom A.op).map (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom =
    (ihomOpHom B Q.obj.op ≫ (ihom B.op).map (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom) ≫
      internalHomPrecomp (SSet.opFunctor.map f) Q.obj
  rw [← Category.assoc, ihomOpHom_natural_left, Category.assoc, Category.assoc]
  dsimp only [internalHomPrecomp]
  exact congrArg (ihomOpHom B Q.obj.op ≫ ·)
    ((MonoidalClosed.pre (SSet.opFunctor.map f)).naturality
      (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom).symm

/-- **Simplex inner-horn pullback stability for any `RightFibration`** (exact dual of
`simplex_horn_pullback_leftFibration_isBicategoricalEquivalence` via `SSet.opFunctor`). -/
theorem simplex_horn_pullback_rightFibration_isBicategoricalEquivalence
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [RightFibration q] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
  let eΔ : ((Δ[n + 2] : SSet.{u}).op : SSet.{u}) ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.stdSimplex.opIso (SimplexCategory.mk (n + 2))
  let eH : ((SSet.horn.{u} (n + 2) k).op : SSet.{u}) ≅ SSet.horn.{u} (n + 2) k.rev :=
    hornOpIso (n + 2) k
  let qOp : E.op ⟶ (Δ[n + 2] : SSet.{u}) := SSet.opFunctor.map q ≫ eΔ.hom
  have hqOp_left : LeftFibration qOp := by
    have : LeftFibration (SSet.opFunctor.{u}.map q) :=
      (rightFibration_iff_leftFibration_op q).1 inferInstance
    let eArr : Arrow.mk qOp ≅ Arrow.mk (SSet.opFunctor.{u}.map q) :=
      Arrow.isoMk (Iso.refl E.op) eΔ.symm (by simp [qOp])
    exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff eArr).mpr LeftFibration.mem⟩
  have hkrev0 : 0 < k.rev := by
    change 0 < k.rev.val
    rw [Fin.val_rev]
    have : k.val < n + 2 := hkn
    omega
  have hkrevn : k.rev < Fin.last (n + 2) := by
    change k.rev.val < n + 2
    rw [Fin.val_rev]
    have : 0 < k.val := hk0
    omega
  have hLeft : IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) (opQCat Q).obj) :
        internalHomQCat E.op (opQCat Q).obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp)
            (opQCat Q).obj inferInstance) :=
    innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence qOp
      (SSet.innerAnodyneExtensions.horn_ι hkrev0 hkrevn) (opQCat Q)
  have hLeftOp := isBicategoricalEquivalence_opQCatMap hLeft
  have hMapOp : IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
          Q.obj) :
        internalHomQCat E.op.op Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) := by
    have heq :
        (ObjectProperty.homMk
          (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
            Q.obj) :
          internalHomQCat E.op.op Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) =
        (ihomOpDoubleIso_fc E.op Q).inv ≫
          opQCatMap
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) (opQCat Q).obj) :
              internalHomQCat E.op (opQCat Q).obj inferInstance ⟶
                internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp)
                  (opQCat Q).obj inferInstance) ≫
          (ihomOpDoubleIso_fc (pullback (SSet.horn (n + 2) k.rev).ι qOp) Q).hom := by
      exact (Iso.eq_inv_comp (ihomOpDoubleIso_fc E.op Q)).2
        (ihomOpDoubleIso_fc_natural (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) Q).symm
    rw [heq]
    exact (isBicategoricalEquivalence_of_qcatIso_fc (ihomOpDoubleIso_fc E.op Q).symm).comp
      (hLeftOp.comp (isBicategoricalEquivalence_of_qcatIso_fc _))
  -- Identify `(pullback (horn k.rev).ι qOp).op ≅ pullback (horn k).ι q` compatibly with `E.op.op ≅ E`.
  let eE : E.op.op ≅ E := SSet.opFunctorCompOpFunctorIso.app E
  let eΔ2 : (Δ[n + 2] : SSet.{u}).op ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.opFunctor.mapIso eΔ.symm ≪≫ SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})
  let eH2 : (SSet.horn.{u} (n + 2) k.rev : SSet.{u}).op ≅ (SSet.horn.{u} (n + 2) k : SSet.{u}) :=
    SSet.opFunctor.mapIso eH.symm ≪≫
      SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})
  have hsq_q : eE.hom ≫ q = SSet.opFunctor.map qOp ≫ eΔ2.hom := by
    dsimp only [eE, qOp, eΔ2]
    rw [Functor.map_comp, Iso.trans_hom, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map eΔ.hom)]
    change (SSet.opFunctorCompOpFunctorIso.hom.app E) ≫ q =
      SSet.opFunctor.map (SSet.opFunctor.map q) ≫
        (SSet.opFunctor.map eΔ.hom ≫ SSet.opFunctor.map eΔ.inv) ≫ _
    rw [← Functor.map_comp, eΔ.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality q).symm
  have hsq_h : eH2.hom ≫ (SSet.horn (n + 2) k).ι =
      SSet.opFunctor.map (SSet.horn (n + 2) k.rev).ι ≫ eΔ2.hom := by
    dsimp only [eH2, eΔ2]
    have hnat : (SSet.opFunctorCompOpFunctorIso.app (SSet.horn.{u} (n + 2) k : SSet.{u})).hom ≫
        (SSet.horn.{u} (n + 2) k).ι =
        SSet.opFunctor.map (SSet.opFunctor.map (SSet.horn.{u} (n + 2) k).ι) ≫
          (SSet.opFunctorCompOpFunctorIso.app (Δ[n + 2] : SSet.{u})).hom :=
      (SSet.opFunctorCompOpFunctorIso.hom.naturality (SSet.horn.{u} (n + 2) k).ι).symm
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hnat, ← Category.assoc, ← Category.assoc]
    congr 1
  let pbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.horn (n + 2) k.rev).ι qOp))
      (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
      (SSet.opFunctor.map (SSet.horn (n + 2) k.rev).ι)
      (SSet.opFunctor.map qOp) :=
    (IsPullback.of_hasPullback (SSet.horn (n + 2) k.rev).ι qOp).map SSet.opFunctor.{u}
  let ePB : (pullback (SSet.horn (n + 2) k.rev).ι qOp).op ≅
      pullback (SSet.horn (n + 2) k).ι q :=
    (IsPullback.of_iso pbOp (Iso.refl _) eH2 eE eΔ2
      (fst' := SSet.opFunctor.map (pullback.fst (SSet.horn (n + 2) k.rev).ι qOp) ≫ eH2.hom)
      (snd' := SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) ≫ eE.hom)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (by simpa using hsq_h.symm) (by simpa using hsq_q.symm)).isoPullback
  have hcomm : ePB.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι q =
      SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp) ≫ eE.hom :=
    IsPullback.isoPullback_hom_snd _
  have hcomp :
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp ePB.hom Q.obj) :
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι q) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecomp eE.hom Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat E.op.op Q.obj inferInstance) ≫
      (ObjectProperty.homMk
        (internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp))
          Q.obj) :
        internalHomQCat E.op.op Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k.rev).ι qOp).op Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj ≫
        internalHomPrecomp ePB.hom Q.obj =
      internalHomPrecomp eE.hom Q.obj ≫
        internalHomPrecomp (SSet.opFunctor.map (pullback.snd (SSet.horn (n + 2) k.rev).ι qOp)) Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hcomm]
  have : IsIso eE.hom := Iso.isIso_hom eE
  have : IsIso ePB.hom := Iso.isIso_hom ePB
  exact IsBicategoricalEquivalence.of_comp_right
    (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc ePB.hom Q)
    (hcomp ▸ (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc eE.hom Q).comp hMapOp)

/-- **Unconditional dependent-product inner fibration theorem for any `RightFibration`**
(dual of `pStarProdProj_innerFibration`). -/
theorem pStarProdProj_innerFibration_of_rightFibration
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  apply pStarProdProj_innerFibration_of_simplex_horn_pullback p Q
  intro n k hk0 hkn g
  have : RightFibration (pullback.fst g p) :=
    ⟨rightFibrations.pullback_fst g p RightFibration.mem⟩
  exact simplex_horn_pullback_rightFibration_isBicategoricalEquivalence n k hk0 hkn
    (pullback.fst g p) Q

private lemma stdSimplex_quasicategory_fc (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) := by
  refine ⟨fun {n i} σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve d).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve d).inv,
    by rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma ihom_isPullback_of_isPushout_fc {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) (Q : SSet.{u}) :
    IsPullback
      (internalHomPrecomp inl Q)
      (internalHomPrecomp inr Q)
      (internalHomPrecomp f Q)
      (internalHomPrecomp g Q) :=
  ((MonoidalClosed.internalHom.flip.obj Q).map_isPullback h.op).flip

private def finPredAvoid_fc {m : ℕ} (j x : Fin (m + 2)) : Fin (m + 1) :=
  if h : x.val < j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private lemma finPredAvoid_fc_mono {m : ℕ} (j : Fin (m + 2)) :
    Monotone (finPredAvoid_fc j) := by
  intro a b hab
  change (finPredAvoid_fc j a).val ≤ (finPredAvoid_fc j b).val
  dsimp only [finPredAvoid_fc]
  split_ifs <;> dsimp only <;> omega

private lemma succAbove_finPredAvoid_fc {m : ℕ} {j x : Fin (m + 2)} (hx : x ≠ j) :
    j.succAbove (finPredAvoid_fc j x) = x := by
  ext
  have hne : x.val ≠ j.val := fun h ↦ hx (Fin.ext h)
  dsimp only [Fin.succAbove, finPredAvoid_fc]
  split_ifs with h1 h2 h3
  · rfl
  · change ¬ (x.val < j.val) at h2; omega
  · change x.val - 1 < j.val at h3; omega
  · dsimp only [Fin.succ]; omega

private def faceUnionSubcomplex_fc (n : ℕ) (S : Finset (Fin (n + 1))) :
    SSet.Subcomplex (Δ[n] : SSet.{u}) where
  obj U := { σ : (Δ[n] : SSet.{u}).obj U |
    ∃ j ∈ S, ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv σ).toOrderHom t ≠ j }
  map {U V} φ σ hσ := by
    rcases hσ with ⟨j, hjS, hmiss⟩
    exact ⟨j, hjS, fun t ↦ hmiss (φ.unop.toOrderHom t)⟩

private lemma isPushout_subcomplex_sup_fc {X : SSet.{u}} (A B : SSet.Subcomplex X) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  classical
  refine ⟨⟨rfl⟩, ⟨PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩⟩
  let descApp : ∀ (U : SimplexCategoryᵒᵖ), ((A ⊔ B : SSet.Subcomplex X).obj U) → s.pt.obj U :=
    fun U x ↦
      if hx : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hx⟩
      else s.inr.app U ⟨x.1, x.2.resolve_left hx⟩
  let desc : (A ⊔ B : SSet.Subcomplex X).toSSet ⟶ s.pt :=
    { app := fun U ↦ TypeCat.ofHom (descApp U)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Eq.symm
        change s.pt.map φ (descApp U x) = descApp V (((A ⊔ B : SSet.Subcomplex X).toSSet).map φ x)
        let x' : (A ⊔ B : SSet.Subcomplex X).obj V := ((A ⊔ B : SSet.Subcomplex X).toSSet).map φ x
        change s.pt.map φ (descApp U x) = descApp V x'
        dsimp only [descApp]
        by_cases hxA : x.1 ∈ A.obj U
        · have hxA' : x'.1 ∈ A.obj V := A.map φ hxA
          rw [dite_eq_left hxA, dite_eq_left hxA']
          exact (ConcreteCategory.congr_hom (s.inl.naturality φ) ⟨x.1, hxA⟩).symm
        · have hxB : x.1 ∈ B.obj U := x.2.resolve_left hxA
          have hxB' : x'.1 ∈ B.obj V := B.map φ hxB
          rw [dite_eq_right hxA]
          by_cases hxA' : x'.1 ∈ A.obj V
          · rw [dite_eq_left hxA']
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V)
              ⟨x'.1, ⟨hxA', hxB'⟩⟩
            exact (ConcreteCategory.congr_hom (s.inr.naturality φ) ⟨x.1, hxB⟩).symm.trans hcond.symm
          · rw [dite_eq_right hxA']
            exact (ConcreteCategory.congr_hom (s.inr.naturality φ) ⟨x.1, hxB⟩).symm }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change descApp U ⟨x.1, Or.inl x.2⟩ = s.inl.app U x
    dsimp only [descApp]; rw [dite_eq_left x.2]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change descApp U ⟨x.1, Or.inr x.2⟩ = s.inr.app U x
    dsimp only [descApp]
    by_cases hxA : x.1 ∈ A.obj U
    · rw [dite_eq_left hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) ⟨x.1, ⟨hxA, x.2⟩⟩
    · rw [dite_eq_right hxA]; rfl
  · intro m hm1 hm2
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = descApp U x
    dsimp only [descApp]
    by_cases hxA : x.1 ∈ A.obj U
    · rw [dite_eq_left hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) ⟨x.1, hxA⟩
    · rw [dite_eq_right hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U) ⟨x.1, x.2.resolve_left hxA⟩

/-- For any bicategorical equivalence `η : E₁ ⟶ E₂` between `QCatIsofibration`s over `Δ[n]` and
any union of faces `faceUnionSubcomplex_fc n S ≤ Δ[n]`, pulling back `η` over `faceUnionSubcomplex_fc n S`
induces a bicategorical equivalence on `Fun(-, Q)`. -/
private lemma faceUnion_bicategoricalEquivalence_of_isofibration_equiv :
    ∀ (n : ℕ) (S : Finset (Fin (n + 1)))
      {E₁ E₂ : SSet.{u}} [SSet.Quasicategory E₁] [SSet.Quasicategory E₂]
      (q₁ : E₁ ⟶ (Δ[n] : SSet.{u})) (q₂ : E₂ ⟶ (Δ[n] : SSet.{u}))
      (_hq₁ : QCatIsofibration q₁) (_hq₂ : QCatIsofibration q₂)
      (η : E₁ ⟶ E₂) (hη : η ≫ q₂ = q₁)
      (_hηEq : IsBicategoricalEquivalence
        (ObjectProperty.homMk η : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩))
      (Q : SSet.QCat.{u}),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.lift (pullback.fst (faceUnionSubcomplex_fc.{u} n S).ι q₁)
              (pullback.snd (faceUnionSubcomplex_fc.{u} n S).ι q₁ ≫ η)
              (by rw [Category.assoc, hη]; exact pullback.condition))
            Q.obj) :
          internalHomQCat (pullback (faceUnionSubcomplex_fc.{u} n S).ι q₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback (faceUnionSubcomplex_fc.{u} n S).ι q₁) Q.obj inferInstance) := by
  intro n
  induction n with
  | zero =>
    intro S E₁ E₂ _ _ q₁ q₂ _ _ η hη _ Q
    have : SSet.Quasicategory Q.obj := Q.property
    have hempty : ∀ (U : SimplexCategoryᵒᵖ), ((faceUnionSubcomplex_fc.{u} 0 S).obj U) → False := by
      intro U ⟨σ, j, _, hmiss⟩
      exact hmiss 0 (by
        apply Fin.ext
        have h1 := ((SSet.stdSimplex.objEquiv σ).toOrderHom 0).2
        have h2 := j.2
        dsimp only [SimplexCategory.len_mk] at h1
        omega)
    let ηS := pullback.lift (pullback.fst (faceUnionSubcomplex_fc.{u} 0 S).ι q₁)
      (pullback.snd (faceUnionSubcomplex_fc.{u} 0 S).ι q₁ ≫ η)
      (by rw [Category.assoc, hη]; exact pullback.condition)
    have : IsIso ηS := by
      have : ∀ U, IsIso (ηS.app U) := fun U ↦
        (isIso_iff_bijective _).2
          ⟨fun a _ ↦ False.elim (hempty U ((pullback.fst _ q₁).app U a)),
           fun b ↦ False.elim (hempty U ((pullback.fst _ q₂).app U b))⟩
      exact NatIso.isIso_of_isIso_app ηS
    exact isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc ηS Q
  | succ m ihn =>
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      intro E₁ E₂ _ _ q₁ q₂ _ _ η hη _ Q
      have : SSet.Quasicategory Q.obj := Q.property
      have hempty : ∀ (U : SimplexCategoryᵒᵖ),
          ((faceUnionSubcomplex_fc.{u} (m + 1) ∅).obj U) → False := by
        intro U ⟨_, j, hj, _⟩; exact Finset.notMem_empty j hj
      let ηS := pullback.lift (pullback.fst (faceUnionSubcomplex_fc.{u} (m + 1) ∅).ι q₁)
        (pullback.snd (faceUnionSubcomplex_fc.{u} (m + 1) ∅).ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      have : IsIso ηS := by
        have : ∀ U, IsIso (ηS.app U) := fun U ↦
          (isIso_iff_bijective _).2
            ⟨fun a _ ↦ False.elim (hempty U ((pullback.fst _ q₁).app U a)),
             fun b ↦ False.elim (hempty U ((pullback.fst _ q₂).app U b))⟩
        exact NatIso.isIso_of_isIso_app ηS
      exact isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc ηS Q
    | @insert j S' hj ihS =>
      intro E₁ E₂ _ _ q₁ q₂ hq₁ hq₂ η hη hηEq Q
      have : SSet.Quasicategory Q.obj := Q.property
      let F : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex_fc (m + 1) {j}
      let U' : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex_fc (m + 1) S'
      let US : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex_fc (m + 1) (insert j S')
      let I : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := F ⊓ U'
      have hsup : F ⊔ U' = US := by
        ext U σ
        constructor
        · rintro (⟨j', hj', hmiss⟩ | ⟨j', hj', hmiss⟩)
          · rw [Finset.mem_singleton] at hj'; rw [hj'] at hmiss
            exact ⟨j, Finset.mem_insert_self j S', hmiss⟩
          · exact ⟨j', Finset.mem_insert_of_mem hj', hmiss⟩
        · rintro ⟨j', hj', hmiss⟩
          rcases Finset.mem_insert.1 hj' with hj'eq | hj''
          · rw [hj'eq] at hmiss
            exact Or.inl ⟨j, Finset.mem_singleton_self j, hmiss⟩
          · exact Or.inr ⟨j', hj'', hmiss⟩
      let isoSup : (F ⊔ U' : SSet.Subcomplex (Δ[m + 1] : SSet.{u})).toSSet ≅ (US : SSet.{u}) :=
        { hom :=
            { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x.1, hsup ▸ x.2⟩
              naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
          inv :=
            { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x.1, hsup.symm ▸ x.2⟩
              naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
          hom_inv_id := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl
          inv_hom_id := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
      have hpo_sup : IsPushout
          (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US)) :=
        IsPushout.of_iso (isPushout_subcomplex_sup_fc F U')
          (Iso.refl _) (Iso.refl _) (Iso.refl _) isoSup
          (by simp) (by simp)
          (by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl)
          (by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl)
      -- Identify `F ≅ Δ[m]` via `δ j : Δ[m] ⟶ Δ[m + 1]`.
      let δj : (Δ[m] : SSet.{u}) ⟶ (Δ[m + 1] : SSet.{u}) := SSet.stdSimplex.δ j
      have hδj_mem : ∀ (U : SimplexCategoryᵒᵖ) (σ : (Δ[m] : SSet.{u}).obj U),
          δj.app U σ ∈ F.obj U := by
        intro U σ
        refine ⟨j, Finset.mem_singleton_self j, fun t ht ↦ ?_⟩
        exact Fin.succAbove_ne j ((SSet.stdSimplex.objEquiv σ).toOrderHom t) ht
      let isoF_hom : (Δ[m] : SSet.{u}) ⟶ (F : SSet.{u}) :=
        { app := fun U ↦ TypeCat.ofHom fun σ ↦ ⟨δj.app U σ, hδj_mem U σ⟩
          naturality := fun U V φ ↦ by
            apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
            exact ConcreteCategory.congr_hom (δj.naturality φ) σ }
      have hisoF_bi : ∀ U, Function.Bijective (isoF_hom.app U) := by
        intro U
        constructor
        · intro a b hab
          have hval : δj.app U a = δj.app U b := congrArg Subtype.val hab
          apply SSet.stdSimplex.objEquiv.injective
          ext t
          have ht := congrFun (congrArg (fun f ↦ f.toOrderHom) (congrArg SSet.stdSimplex.objEquiv hval)) t
          exact congrArg Fin.val (Fin.succAbove_right_injective ht)
        · rintro ⟨σ, j', hj', hmiss⟩
          rw [Finset.mem_singleton] at hj'
          have hmiss' : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv σ).toOrderHom t ≠ j := hj' ▸ hmiss
          let f : Fin (U.unop.len + 1) → Fin (m + 1) := fun t ↦
            finPredAvoid_fc j ((SSet.stdSimplex.objEquiv σ).toOrderHom t)
          have hf_mono : Monotone f := fun a b hab ↦
            finPredAvoid_fc_mono j ((SSet.stdSimplex.objEquiv σ).toOrderHom.monotone hab)
          let τ : (Δ[m] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨f, hf_mono⟩)
          refine ⟨τ, Subtype.ext ?_⟩
          apply SSet.stdSimplex.objEquiv.injective
          ext t
          change (j.succAbove (finPredAvoid_fc j ((SSet.stdSimplex.objEquiv σ).toOrderHom t))).val =
            ((SSet.stdSimplex.objEquiv σ).toOrderHom t).val
          exact congrArg Fin.val (succAbove_finPredAvoid_fc (hmiss' t))
      have : IsIso isoF_hom := by
        have : ∀ U, IsIso (isoF_hom.app U) := fun U ↦ (isIso_iff_bijective _).2 (hisoF_bi U)
        exact NatIso.isIso_of_isIso_app isoF_hom
      let isoF : (Δ[m] : SSet.{u}) ≅ (F : SSet.{u}) := asIso isoF_hom
      have hisoF_ι : isoF.hom ≫ F.ι = δj := rfl
      -- Pull back `q₁, q₂, η` along `δj : Δ[m] ⟶ Δ[m + 1]`.
      have : SSet.Quasicategory (Δ[m] : SSet.{u}) := stdSimplex_quasicategory_fc m
      have : SSet.Quasicategory (Δ[m + 1] : SSet.{u}) := stdSimplex_quasicategory_fc (m + 1)
      let q₁F : pullback δj q₁ ⟶ (Δ[m] : SSet.{u}) := pullback.fst δj q₁
      let q₂F : pullback δj q₂ ⟶ (Δ[m] : SSet.{u}) := pullback.fst δj q₂
      have hq₁F : QCatIsofibration q₁F := qcatIsofibration_pullback_fst δj q₁ hq₁
      have hq₂F : QCatIsofibration q₂F := qcatIsofibration_pullback_fst δj q₂ hq₂
      have : SSet.InnerFibration q₁F := hq₁F.innerFibration
      have : SSet.InnerFibration q₂F := hq₂F.innerFibration
      have : SSet.Quasicategory (pullback δj q₁) := SSet.quasicategory_of_innerFibration q₁F
      have : SSet.Quasicategory (pullback δj q₂) := SSet.quasicategory_of_innerFibration q₂F
      let ηF : pullback δj q₁ ⟶ pullback δj q₂ :=
        pullback.lift (pullback.fst δj q₁) (pullback.snd δj q₁ ≫ η)
          (by rw [Category.assoc, hη]; exact pullback.condition)
      have hηF : ηF ≫ q₂F = q₁F := pullback.lift_fst _ _ _
      have hηFEq : IsBicategoricalEquivalence
          (ObjectProperty.homMk ηF :
            (⟨pullback δj q₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback δj q₂, inferInstance⟩) :=
        (show (ObjectProperty.homMk ηF :
            (⟨pullback δj q₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback δj q₂, inferInstance⟩) =
          ObjectProperty.homMk ((IsPullback.of_hasPullback δj q₂).lift
            (pullback.fst δj q₁) (pullback.snd δj q₁ ≫ η)
            (by rw [Category.assoc, hη]; exact pullback.condition)) from by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            apply pullback.hom_ext
            · exact (pullback.lift_fst _ _ _).trans ((IsPullback.of_hasPullback δj q₂).lift_fst _ _ _).symm
            · exact (pullback.lift_snd _ _ _).trans ((IsPullback.of_hasPullback δj q₂).lift_snd _ _ _).symm) ▸
        isBicategoricalEquivalence_pullback_right_of_isofibration
          (IsPullback.of_hasPullback δj q₁) (IsPullback.of_hasPullback δj q₂)
          hq₁ hq₂ η hη hηEq
      -- Corner 1 (`F`): `η_F` is a bicategorical equivalence via `ηF` + `isoF`.
      let η_F := pullback.lift (pullback.fst F.ι q₁) (pullback.snd F.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      let η_U' := pullback.lift (pullback.fst U'.ι q₁) (pullback.snd U'.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      let η_I := pullback.lift (pullback.fst I.ι q₁) (pullback.snd I.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      let η_US := pullback.lift (pullback.fst US.ι q₁) (pullback.snd US.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      let isoPB_F1 : pullback δj q₁ ≅ pullback F.ι q₁ :=
        { hom := pullback.lift (pullback.fst δj q₁ ≫ isoF.hom) (pullback.snd δj q₁)
            (by rw [Category.assoc, hisoF_ι]; exact pullback.condition)
          inv := pullback.lift (pullback.fst F.ι q₁ ≫ isoF.inv) (pullback.snd F.ι q₁)
            (by rw [Category.assoc, ← hisoF_ι, ← Category.assoc isoF.inv, isoF.inv_hom_id, Category.id_comp]; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let isoPB_F2 : pullback δj q₂ ≅ pullback F.ι q₂ :=
        { hom := pullback.lift (pullback.fst δj q₂ ≫ isoF.hom) (pullback.snd δj q₂)
            (by rw [Category.assoc, hisoF_ι]; exact pullback.condition)
          inv := pullback.lift (pullback.fst F.ι q₂ ≫ isoF.inv) (pullback.snd F.ι q₂)
            (by rw [Category.assoc, ← hisoF_ι, ← Category.assoc isoF.inv, isoF.inv_hom_id, Category.id_comp]; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      have hη_F_comm : isoPB_F1.hom ≫ η_F = ηF ≫ isoPB_F2.hom := by
        apply pullback.hom_ext <;> simp [isoPB_F1, isoPB_F2, η_F, ηF]
      have hcornerF : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_F Q.obj) :
            internalHomQCat (pullback F.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback F.ι q₁) Q.obj inferInstance) := by
        have hηF_ihom : IsBicategoricalEquivalence
            (ObjectProperty.homMk (internalHomPrecomp ηF Q.obj) :
              internalHomQCat (pullback δj q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback δj q₁) Q.obj inferInstance) :=
          internalHomPrecomp_isBicategoricalEquivalence hηFEq Q
        have hcomp :
            (ObjectProperty.homMk (internalHomPrecomp isoPB_F2.hom Q.obj) :
              internalHomQCat (pullback F.ι q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback δj q₂) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp ηF Q.obj) :
              internalHomQCat (pullback δj q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback δj q₁) Q.obj inferInstance) =
            (ObjectProperty.homMk (internalHomPrecomp η_F Q.obj) :
              internalHomQCat (pullback F.ι q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback F.ι q₁) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp isoPB_F1.hom Q.obj) :
              internalHomQCat (pullback F.ι q₁) Q.obj inferInstance ⟶
                internalHomQCat (pullback δj q₁) Q.obj inferInstance) := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoPB_F2.hom Q.obj ≫ internalHomPrecomp ηF Q.obj =
            internalHomPrecomp η_F Q.obj ≫ internalHomPrecomp isoPB_F1.hom Q.obj
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hη_F_comm]
        have : IsIso isoPB_F1.hom := Iso.isIso_hom isoPB_F1
        have : IsIso isoPB_F2.hom := Iso.isIso_hom isoPB_F2
        exact IsBicategoricalEquivalence.of_comp_right
          (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc isoPB_F1.hom Q)
          (hcomp ▸ (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc isoPB_F2.hom Q).comp hηF_ihom)
      -- Corner 2 (`U'`): directly from `ihS`.
      have hcornerU' : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_U' Q.obj) :
            internalHomQCat (pullback U'.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback U'.ι q₁) Q.obj inferInstance) :=
        ihS q₁ q₂ hq₁ hq₂ η hη hηEq Q
      -- Corner 3 (`I = F ⊓ U'`): identify `I` with `faceUnionSubcomplex_fc m S''` inside `Δ[m]`.
      let S'' : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ j.succAbove r ∈ S'
      let UI : SSet.Subcomplex (Δ[m] : SSet.{u}) := faceUnionSubcomplex_fc m S''
      have hI_pre : ∀ (U : SimplexCategoryᵒᵖ) (σ : (Δ[m] : SSet.{u}).obj U),
          σ ∈ UI.obj U ↔ δj.app U σ ∈ I.obj U := by
        intro U σ
        constructor
        · rintro ⟨r, hr, hmiss⟩
          refine ⟨hδj_mem U σ, j.succAbove r, (Finset.mem_filter.1 hr).2, fun t ht ↦ ?_⟩
          exact hmiss t (Fin.succAbove_right_injective ht)
        · rintro ⟨_, j', hj', hmiss⟩
          have hj'ne : j' ≠ j := fun h ↦ hj (h ▸ hj')
          refine ⟨finPredAvoid_fc j j', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, fun t ht ↦ ?_⟩
          · rw [succAbove_finPredAvoid_fc hj'ne]; exact hj'
          · apply hmiss t
            change j.succAbove ((SSet.stdSimplex.objEquiv σ).toOrderHom t) = j'
            rw [ht, succAbove_finPredAvoid_fc hj'ne]
      let isoI_hom : (UI : SSet.{u}) ⟶ (I : SSet.{u}) :=
        { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨δj.app U x.1, (hI_pre U x.1).1 x.2⟩
          naturality := fun U V φ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
            exact ConcreteCategory.congr_hom (δj.naturality φ) x.1 }
      have hisoI_bi : ∀ U, Function.Bijective (isoI_hom.app U) := by
        intro U
        constructor
        · intro a b hab
          have hval : δj.app U a.1 = δj.app U b.1 := congrArg Subtype.val hab
          apply Subtype.ext
          exact (hisoF_bi U).1 (Subtype.ext hval)
        · intro y
          obtain ⟨σ, hσ⟩ := (hisoF_bi U).2 ⟨y.1, y.2.1⟩
          have hσval : δj.app U σ = y.1 := congrArg Subtype.val hσ
          refine ⟨⟨σ, (hI_pre U σ).2 (hσval.symm ▸ y.2)⟩, Subtype.ext hσval⟩
      have : IsIso isoI_hom := by
        have : ∀ U, IsIso (isoI_hom.app U) := fun U ↦ (isIso_iff_bijective _).2 (hisoI_bi U)
        exact NatIso.isIso_of_isIso_app isoI_hom
      let isoI : (UI : SSet.{u}) ≅ (I : SSet.{u}) := asIso isoI_hom
      have hisoI_ι : isoI.hom ≫ I.ι = UI.ι ≫ δj := rfl
      let isoPB_I1 : pullback I.ι q₁ ≅ pullback UI.ι q₁F :=
        { hom := pullback.lift (pullback.fst I.ι q₁ ≫ isoI.inv)
            (pullback.lift (pullback.fst I.ι q₁ ≫ isoI.inv ≫ UI.ι) (pullback.snd I.ι q₁)
              (by rw [Category.assoc, Category.assoc, ← hisoI_ι, ← Category.assoc isoI.inv,
                    isoI.inv_hom_id, Category.id_comp]; exact pullback.condition))
            (by simp [q₁F])
          inv := pullback.lift (pullback.fst UI.ι q₁F ≫ isoI.hom)
            (pullback.snd UI.ι q₁F ≫ pullback.snd δj q₁)
            (by rw [Category.assoc, hisoI_ι, ← Category.assoc, pullback.condition,
                  Category.assoc, pullback.condition, Category.assoc])
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [q₁F, pullback.condition]
              · simp }
      let isoPB_I2 : pullback I.ι q₂ ≅ pullback UI.ι q₂F :=
        { hom := pullback.lift (pullback.fst I.ι q₂ ≫ isoI.inv)
            (pullback.lift (pullback.fst I.ι q₂ ≫ isoI.inv ≫ UI.ι) (pullback.snd I.ι q₂)
              (by rw [Category.assoc, Category.assoc, ← hisoI_ι, ← Category.assoc isoI.inv,
                    isoI.inv_hom_id, Category.id_comp]; exact pullback.condition))
            (by simp [q₂F])
          inv := pullback.lift (pullback.fst UI.ι q₂F ≫ isoI.hom)
            (pullback.snd UI.ι q₂F ≫ pullback.snd δj q₂)
            (by rw [Category.assoc, hisoI_ι, ← Category.assoc, pullback.condition,
                  Category.assoc, pullback.condition, Category.assoc])
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [q₂F, pullback.condition]
              · simp }
      let η_UI := pullback.lift (pullback.fst UI.ι q₁F) (pullback.snd UI.ι q₁F ≫ ηF)
        (by rw [Category.assoc, hηF]; exact pullback.condition)
      have hη_I_comm : η_I ≫ isoPB_I2.hom = isoPB_I1.hom ≫ η_UI := by
        apply pullback.hom_ext
        · simp [η_I, isoPB_I1, isoPB_I2, η_UI]
        · apply pullback.hom_ext <;> simp [η_I, isoPB_I1, isoPB_I2, η_UI, ηF]
      have hUI_eq := ihn S'' q₁F q₂F hq₁F hq₂F ηF hηF hηFEq Q
      have hcornerI : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_I Q.obj) :
            internalHomQCat (pullback I.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) := by
        have hcomp :
            (ObjectProperty.homMk (internalHomPrecomp isoPB_I2.hom Q.obj) :
              internalHomQCat (pullback UI.ι q₂F) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₂) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp η_I Q.obj) :
              internalHomQCat (pullback I.ι q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) =
            (ObjectProperty.homMk (internalHomPrecomp η_UI Q.obj) :
              internalHomQCat (pullback UI.ι q₂F) Q.obj inferInstance ⟶
                internalHomQCat (pullback UI.ι q₁F) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp isoPB_I1.hom Q.obj) :
              internalHomQCat (pullback UI.ι q₁F) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoPB_I2.hom Q.obj ≫ internalHomPrecomp η_I Q.obj =
            internalHomPrecomp η_UI Q.obj ≫ internalHomPrecomp isoPB_I1.hom Q.obj
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hη_I_comm]
        have : IsIso isoPB_I1.hom := Iso.isIso_hom isoPB_I1
        have : IsIso isoPB_I2.hom := Iso.isIso_hom isoPB_I2
        exact IsBicategoricalEquivalence.of_comp_left
          (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc isoPB_I2.hom Q)
          (hcomp ▸ hUI_eq.comp (isBicategoricalEquivalence_internalHomPrecomp_of_isIso_fc isoPB_I1.hom Q))
      -- Glue the three corners via `isPushout_pullback` + `isBicategoricalEquivalence_pullback_of_isofibrations`.
      have hpo1 := isPushout_pullback q₁ hpo_sup US.ι
      have hpo2 := isPushout_pullback q₂ hpo_sup US.ι
      let iIF1 : pullback I.ι q₁ ⟶ pullback F.ι q₁ :=
        pullback.lift (pullback.fst I.ι q₁ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (pullback.snd I.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iIU1 : pullback I.ι q₁ ⟶ pullback U'.ι q₁ :=
        pullback.lift (pullback.fst I.ι q₁ ≫ SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (pullback.snd I.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iF1 : pullback F.ι q₁ ⟶ pullback US.ι q₁ :=
        pullback.lift (pullback.fst F.ι q₁ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (pullback.snd F.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iU1 : pullback U'.ι q₁ ⟶ pullback US.ι q₁ :=
        pullback.lift (pullback.fst U'.ι q₁ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US))
          (pullback.snd U'.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iIF2 : pullback I.ι q₂ ⟶ pullback F.ι q₂ :=
        pullback.lift (pullback.fst I.ι q₂ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (pullback.snd I.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iIU2 : pullback I.ι q₂ ⟶ pullback U'.ι q₂ :=
        pullback.lift (pullback.fst I.ι q₂ ≫ SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (pullback.snd I.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iF2 : pullback F.ι q₂ ⟶ pullback US.ι q₂ :=
        pullback.lift (pullback.fst F.ι q₂ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (pullback.snd F.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iU2 : pullback U'.ι q₂ ⟶ pullback US.ι q₂ :=
        pullback.lift (pullback.fst U'.ι q₂ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US))
          (pullback.snd U'.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      have hpo1' : IsPushout iIF1 iIU1 iF1 iU1 :=
        IsPushout.of_iso hpo1
          (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by apply pullback.hom_ext <;> simp [iIF1, I, F, U', US])
          (by apply pullback.hom_ext <;> simp [iIU1, I, F, U', US])
          (by apply pullback.hom_ext <;> simp [iF1, F, US])
          (by apply pullback.hom_ext <;> simp [iU1, U', US])
      have hpo2' : IsPushout iIF2 iIU2 iF2 iU2 :=
        IsPushout.of_iso hpo2
          (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by apply pullback.hom_ext <;> simp [iIF2, I, F, U', US])
          (by apply pullback.hom_ext <;> simp [iIU2, I, F, U', US])
          (by apply pullback.hom_ext <;> simp [iF2, F, US])
          (by apply pullback.hom_ext <;> simp [iU2, U', US])
      have : Mono iIF1 := by
        rw [NatTrans.mono_iff_mono_app]; intro U
        rw [mono_iff_injective]; intro a b hab
        have hfst_eq : iIF1 ≫ pullback.fst F.ι q₁ =
            pullback.fst I.ι q₁ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F) :=
          pullback.lift_fst _ _ _
        have hsnd_eq : iIF1 ≫ pullback.snd F.ι q₁ = pullback.snd I.ι q₁ :=
          pullback.lift_snd _ _ _
        have hfst : (pullback.fst I.ι q₁).app U a = (pullback.fst I.ι q₁).app U b := by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_eq U) a
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_eq U) b
          have h3 := congrArg ((pullback.fst F.ι q₁).app U) hab
          have hval : ((pullback.fst I.ι q₁).app U a).val = ((pullback.fst I.ι q₁).app U b).val :=
            congrArg (fun z : F.obj U ↦ z.val) (h1.symm.trans (h3.trans h2))
          exact Subtype.ext hval
        have hsnd : (pullback.snd I.ι q₁).app U a = (pullback.snd I.ι q₁).app U b := by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_eq U) a
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_eq U) b
          exact h1.symm.trans ((congrArg ((pullback.snd F.ι q₁).app U) hab).trans h2)
        have ha : (SSet.yonedaEquiv.symm a : (Δ[U.unop.len] : SSet.{u}) ⟶ _) =
            SSet.yonedaEquiv.symm b := by
          apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]; exact hfst
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]; exact hsnd
        exact SSet.yonedaEquiv.symm.injective ha
      have : Mono iIF2 := by
        rw [NatTrans.mono_iff_mono_app]; intro U
        rw [mono_iff_injective]; intro a b hab
        have hfst_eq : iIF2 ≫ pullback.fst F.ι q₂ =
            pullback.fst I.ι q₂ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F) :=
          pullback.lift_fst _ _ _
        have hsnd_eq : iIF2 ≫ pullback.snd F.ι q₂ = pullback.snd I.ι q₂ :=
          pullback.lift_snd _ _ _
        have hfst : (pullback.fst I.ι q₂).app U a = (pullback.fst I.ι q₂).app U b := by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_eq U) a
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst_eq U) b
          have h3 := congrArg ((pullback.fst F.ι q₂).app U) hab
          have hval : ((pullback.fst I.ι q₂).app U a).val = ((pullback.fst I.ι q₂).app U b).val :=
            congrArg (fun z : F.obj U ↦ z.val) (h1.symm.trans (h3.trans h2))
          exact Subtype.ext hval
        have hsnd : (pullback.snd I.ι q₂).app U a = (pullback.snd I.ι q₂).app U b := by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_eq U) a
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_eq U) b
          exact h1.symm.trans ((congrArg ((pullback.snd F.ι q₂).app U) hab).trans h2)
        have ha : (SSet.yonedaEquiv.symm a : (Δ[U.unop.len] : SSet.{u}) ⟶ _) =
            SSet.yonedaEquiv.symm b := by
          apply pullback.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]; exact hfst
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]; exact hsnd
        exact SSet.yonedaEquiv.symm.injective ha
      have hpb1 := (ihom_isPullback_of_isPushout_fc hpo1' Q.obj).flip
      have hpb2 := (ihom_isPullback_of_isPushout_fc hpo2' Q.obj).flip
      have hIso1 : QCatIsofibration (internalHomPrecomp iIF1 Q.obj) :=
        qcatIsofibration_functorQCatRestriction iIF1 Q
      have hIso2 : QCatIsofibration (internalHomPrecomp iIF2 Q.obj) :=
        qcatIsofibration_functorQCatRestriction iIF2 Q
      have hglue := isBicategoricalEquivalence_pullback_of_isofibrations
        hpb2 hpb1 hIso2 hIso1
        (internalHomPrecomp η_U' Q.obj)
        (internalHomPrecomp η_F Q.obj)
        (internalHomPrecomp η_I Q.obj)
        (by
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iIU1, iIU2, η_I, η_U'])
        (by
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iIF1, iIF2, η_I, η_F])
        hcornerU' hcornerF hcornerI
      have hlift_eq : hpb1.lift
          (internalHomPrecomp iU2 Q.obj ≫ internalHomPrecomp η_U' Q.obj)
          (internalHomPrecomp iF2 Q.obj ≫ internalHomPrecomp η_F Q.obj)
          (by
            rw [Category.assoc, Category.assoc,
              internalHomPrecomp_comp, internalHomPrecomp_comp,
              internalHomPrecomp_comp, internalHomPrecomp_comp]
            congr 1; apply pullback.hom_ext
            · simp [iIU1, iIF1, iU2, iF2, η_U', η_F]; rfl
            · simp [iIU1, iIF1, iU2, iF2, η_U', η_F]) =
          internalHomPrecomp η_US Q.obj := by
        apply hpb1.hom_ext
        · rw [hpb1.lift_fst, internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iU1, iU2, η_U', η_US]
        · rw [hpb1.lift_snd, internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iF1, iF2, η_F, η_US]
      have hglue' : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_US Q.obj) :
            internalHomQCat (pullback US.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback US.ι q₁) Q.obj inferInstance) :=
        (show (ObjectProperty.homMk (internalHomPrecomp η_US Q.obj) :
          internalHomQCat (pullback US.ι q₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback US.ι q₁) Q.obj inferInstance) =
        ObjectProperty.homMk (hpb1.lift _ _ _) from by
          apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift_eq.symm) ▸ hglue
      exact hglue'

/-- **General transport of `pStarProdProj` inner-fibration property across a bicategorical
equivalence over a quasicategory base**: if `h : E₁ ⟶ E₂` is a bicategorical equivalence over
`B` between `QCatIsofibration`s `p₁` and `p₂`, and `p₁` satisfies simplex inner-horn pullback
stability for `Q`, then `pStarProdProj p₂ Q.obj` is an inner fibration. -/
theorem pStarProdProj_innerFibration_of_bicategoricalEquivalence_over
    {E₁ E₂ B : SSet.QCat.{u}}
    (p₁ : E₁.obj ⟶ B.obj) (p₂ : E₂.obj ⟶ B.obj)
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (h : E₁ ⟶ E₂) (hhp : h.hom ≫ p₂ = p₁)
    (hh : IsBicategoricalEquivalence h)
    (Q : SSet.QCat.{u})
    (hhorn₁ : ∀ (n : ℕ) (k : Fin (n + 3)) (_ : 0 < k) (_ : k < Fin.last (n + 2))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p₁)) Q.obj) :
          internalHomQCat (pullback g p₁) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p₁))
              Q.obj inferInstance)) :
    SSet.InnerFibration (pStarProdProj p₂ Q.obj) := by
  have : SSet.Quasicategory E₁.obj := E₁.property
  have : SSet.Quasicategory E₂.obj := E₂.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : ∀ n, SSet.Quasicategory (Δ[n] : SSet.{u}) := stdSimplex_quasicategory_fc
  apply pStarProdProj_innerFibration_of_simplex_horn_pullback p₂ Q
  intro n k hk0 hkn g
  let q₁ : pullback g p₁ ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p₁
  let q₂ : pullback g p₂ ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p₂
  have hq₁ : QCatIsofibration q₁ := qcatIsofibration_pullback_fst g p₁ hp₁
  have hq₂ : QCatIsofibration q₂ := qcatIsofibration_pullback_fst g p₂ hp₂
  have : SSet.InnerFibration q₁ := hq₁.innerFibration
  have : SSet.InnerFibration q₂ := hq₂.innerFibration
  have : SSet.Quasicategory (pullback g p₁) := SSet.quasicategory_of_innerFibration q₁
  have : SSet.Quasicategory (pullback g p₂) := SSet.quasicategory_of_innerFibration q₂
  let η : pullback g p₁ ⟶ pullback g p₂ :=
    pullback.lift (pullback.fst g p₁) (pullback.snd g p₁ ≫ h.hom)
      (by rw [Category.assoc, hhp]; exact pullback.condition)
  have hη : η ≫ q₂ = q₁ := pullback.lift_fst _ _ _
  have hηEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk η :
        (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback g p₂, inferInstance⟩) :=
    (show (ObjectProperty.homMk η :
        (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback g p₂, inferInstance⟩) =
      ObjectProperty.homMk ((IsPullback.of_hasPullback g p₂).lift
        (pullback.fst g p₁) (pullback.snd g p₁ ≫ h.hom)
        (by rw [Category.assoc, hhp]; exact pullback.condition)) from by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply pullback.hom_ext
        · exact (pullback.lift_fst _ _ _).trans ((IsPullback.of_hasPullback g p₂).lift_fst _ _ _).symm
        · exact (pullback.lift_snd _ _ _).trans ((IsPullback.of_hasPullback g p₂).lift_snd _ _ _).symm) ▸
    isBicategoricalEquivalence_pullback_right_of_isofibration
      (IsPullback.of_hasPullback g p₁) (IsPullback.of_hasPullback g p₂)
      hp₁ hp₂ h.hom hhp hh
  have htop : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp η Q.obj) :
        internalHomQCat (pullback g p₂) Q.obj inferInstance ⟶
          internalHomQCat (pullback g p₁) Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hηEq Q
  have hhorn_eq : SSet.horn.{u} (n + 2) k =
      faceUnionSubcomplex_fc.{u} (n + 2) (Finset.univ.erase k) := by
    ext U σ
    rw [SSet.mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨j, hjk, hnot⟩
      exact ⟨j, Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩, fun t ht ↦ hnot ⟨t, ht⟩⟩
    · rintro ⟨j, hj, hmiss⟩
      exact ⟨j, (Finset.mem_erase.1 hj).1, fun ⟨t, ht⟩ ↦ hmiss t ht⟩
  let ηΛ := pullback.lift (pullback.fst (SSet.horn (n + 2) k).ι q₁)
    (pullback.snd (SSet.horn (n + 2) k).ι q₁ ≫ η)
    (by rw [Category.assoc, hη]; exact pullback.condition)
  have hbot : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp ηΛ Q.obj) :
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₂) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₁) Q.obj inferInstance) := by
    have hS := faceUnion_bicategoricalEquivalence_of_isofibration_equiv
      (n + 2) (Finset.univ.erase k) q₁ q₂ hq₁ hq₂ η hη hηEq Q
    rw [← hhorn_eq] at hS
    exact hS
  have hsq :
      (ObjectProperty.homMk (internalHomPrecomp η Q.obj) :
        internalHomQCat (pullback g p₂) Q.obj inferInstance ⟶
          internalHomQCat (pullback g p₁) Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q₁) Q.obj) :
        internalHomQCat (pullback g p₁) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₁) Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q₂) Q.obj) :
        internalHomQCat (pullback g p₂) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₂) Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp ηΛ Q.obj) :
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₂) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι q₁) Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp η Q.obj ≫ internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q₁) Q.obj =
      internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q₂) Q.obj ≫ internalHomPrecomp ηΛ Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    congr 1; exact (pullback.lift_snd _ _ _).symm
  exact IsBicategoricalEquivalence.of_comp_right hbot
    (hsq ▸ htop.comp (hhorn₁ n k hk0 hkn g))

/-- **Unconditional `hInner.2` for Group 1 (`underSliceLeftRoofToRightPullback`)**:
for any `ell : A ⟶ L`, vertex `x : A _⦋0⦌`, and quasicategory `Q`, the dependent-product
projection `pStarProdProj` of `underSliceLeftRoofPullback ell x ⟶ A.obj` is an `InnerFibration`. -/
theorem pStarProdProj_underSliceLeftRoofPullback_innerFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (@equivEdgeMarking L.obj L.property)
            (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
  let p₂ := pullback.fst ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  have : LeftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) := inferInstance
  have : LeftFibration p₁ := ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩
  have hp₁ : QCatIsofibration p₁ := qcatIsofibration_of_leftFibration p₁
  have hp₂ : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration p₁ := hp₁.innerFibration
  have : SSet.InnerFibration p₂ := hp₂.innerFibration
  have : SSet.Quasicategory (pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration p₂
  let h : (⟨pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
      inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨underSliceLeftRoofPullback ell x, inferInstance⟩ :=
    ObjectProperty.homMk (underSliceTargetPullbackToLeftRoofPullback ell x)
  exact pStarProdProj_innerFibration_of_bicategoricalEquivalence_over
    p₁ p₂ hp₁ hp₂ h (pullback.lift_fst _ _ _)
    (underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x) Q
    (fun n k hk0 hkn g ↦ by
      have : LeftFibration (pullback.fst g p₁) :=
        ⟨leftFibrations.pullback_fst g p₁ LeftFibration.mem⟩
      exact innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence
        (pullback.fst g p₁) (SSet.innerAnodyneExtensions.horn_ι hk0 hkn) Q)

/-- **Unconditional `hInner.2` for Group 2 (`overSliceRightRoofToLeftPullback`)**:
for any `ell : A ⟶ L`, vertex `x : A _⦋0⦌`, and quasicategory `Q`, the dependent-product
projection `pStarProdProj` of `overSliceRightRoofPullback ell x ⟶ A.obj` is an `InnerFibration`. -/
theorem pStarProdProj_overSliceRightRoofPullback_innerFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (@equivEdgeMarking L.obj L.property)
            (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
  let p₂ := pullback.fst ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  have : RightFibration p₁ := ⟨rightFibrations.pullback_fst _ _ RightFibration.mem⟩
  have hp₁ : QCatIsofibration p₁ :=
    qcatIsofibration_pullback_fst _ _
      (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have hp₂ : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration p₁ := hp₁.innerFibration
  have : SSet.InnerFibration p₂ := hp₂.innerFibration
  have : SSet.Quasicategory (pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration p₂
  let h : (⟨pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
      inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨overSliceRightRoofPullback ell x, inferInstance⟩ :=
    ObjectProperty.homMk (overSliceSourcePullbackToRightRoofPullback ell x)
  exact pStarProdProj_innerFibration_of_bicategoricalEquivalence_over
    p₁ p₂ hp₁ hp₂ h (pullback.lift_fst _ _ _)
    (overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x) Q
    (fun n k hk0 hkn g ↦ by
      have : RightFibration (pullback.fst g p₁) :=
        ⟨rightFibrations.pullback_fst g p₁ RightFibration.mem⟩
      exact simplex_horn_pullback_rightFibration_isBicategoricalEquivalence n k hk0 hkn
        (pullback.fst g p₁) Q)

end RightFibrationAndEquivOverBaseInnerFibrations

/-! ## Section 2: Direct-DG `hEssSurj` and `hOreLift` for Under-Slice & Over-Slice -/

section UnderSliceAndOverSliceEssSurjAndOreLifts

private lemma yonedaEquiv_delta_comp_fc {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = Q.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  exact h

private lemma yonedaEquiv_endpointVertex_fc {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q x) = x := by
  unfold endpointVertex
  simp only [SSet.yonedaEquiv]
  change (SSet.const x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x
  simp [SSet.const]

private lemma internalHomEdgeEval₀_arrowVertexOfEdge_fc {Q : SSet.{u}} (e : Q _⦋1⦌) :
    (internalHomEdgeEval₀ Q).app (op ⦋0⦌) (arrowVertexOfEdge e) = Q.δ (1 : Fin 2) e := by
  rw [internalHomEdgeEval₀, internalHomEvaluationAtVertex_app_vertex]
  unfold internalHomVertexMap arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have h0 : stdSimplex1Vertex0 = (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h0]
  change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e) = _
  rw [yonedaEquiv_delta_comp_fc (1 : Fin 2) (SSet.yonedaEquiv.symm e), Equiv.apply_symm_apply]

private lemma internalHomEdgeEval₁_arrowVertexOfEdge_fc {Q : SSet.{u}} (e : Q _⦋1⦌) :
    (internalHomEdgeEval₁ Q).app (op ⦋0⦌) (arrowVertexOfEdge e) = Q.δ (0 : Fin 2) e := by
  rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex]
  unfold internalHomVertexMap arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have h1 : stdSimplex1Vertex1 = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h1]
  change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e) = _
  rw [yonedaEquiv_delta_comp_fc (0 : Fin 2) (SSet.yonedaEquiv.symm e), Equiv.apply_symm_apply]

private lemma edgeHomotopyClass_eq_of_edge_eq_fc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂)
    (h : e₁.edge = e₂.edge) :
    edgeHomotopyClass e₁ =
      eqToHom (congrArg homotopyObject (e₁.src_eq.symm.trans (congrArg (Q.δ 1) h |>.trans e₂.src_eq))) ≫
      edgeHomotopyClass e₂ ≫
      eqToHom (congrArg homotopyObject (e₂.tgt_eq.symm.trans (congrArg (Q.δ 0) h.symm |>.trans e₁.tgt_eq))) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (Q.δ 1) h).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (Q.δ 0) h).trans e₂.tgt_eq)
  subst hx; subst hy
  have he : e₁ = e₂ := by
    cases e₁; cases e₂; congr
  subst he; simp

private lemma edgeIsEquivalence_of_edge_eq_fc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} {e₁ : SSet.Edge x₁ y₁} {e₂ : SSet.Edge x₂ y₂}
    (h₁ : EdgeIsEquivalence e₁) (h : e₁.edge = e₂.edge) :
    EdgeIsEquivalence e₂ := by
  unfold EdgeIsEquivalence at h₁ ⊢
  rw [edgeHomotopyClass_eq_of_edge_eq_fc e₂ e₁ h.symm]
  infer_instance

private lemma saturatedEdgeMarking_iff_factorization_fc {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : A.obj _⦋1⦌) :
    (saturatedEdgeMarking ell).marked e ↔
      (UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell).marked e := by
  have : SSet.Quasicategory L.obj := L.property
  constructor
  · intro h; exact edgeIsEquivalence_of_edge_eq_fc h rfl
  · intro h; exact edgeIsEquivalence_of_edge_eq_fc h rfl

private lemma saturatedEdgeMarking_iff_equiv_fc {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : A.obj _⦋1⦌) :
    (saturatedEdgeMarking ell).marked e ↔
      (@equivEdgeMarking L.obj L.property).marked (ell.hom.app (op ⦋1⦌) e) := by
  have : SSet.Quasicategory L.obj := L.property
  constructor
  · intro h; exact edgeIsEquivalence_of_edge_eq_fc h rfl
  · intro h; exact edgeIsEquivalence_of_edge_eq_fc h rfl

private lemma edge_id_yonedaEquiv_fc {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex Q x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change Q.map (SimplexCategory.σ (0 : Fin 1)).op x =
    (endpointVertex Q x).app (op ⦋1⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  have hnat := ConcreteCategory.congr_hom
    ((endpointVertex Q x).naturality (SimplexCategory.σ (0 : Fin 1)).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have hσ : (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
  rw [← hσ]
  change Q.map (SimplexCategory.σ (0 : Fin 1)).op x =
    ((Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op ≫
      (endpointVertex Q x).app (op ⦋1⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  rw [hnat]
  exact congrArg (Q.map (SimplexCategory.σ (0 : Fin 1)).op) (yonedaEquiv_endpointVertex_fc x).symm

private def stdDelta0IsoUnit_fc : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private lemma delta0_eq_unitHom_fc :
    SSet.stdSimplex.δ (0 : Fin 2) =
      stdDelta0IsoUnit_fc.{u}.hom ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private lemma delta1_eq_unitHom_fc :
    SSet.stdSimplex.δ (1 : Fin 2) =
      stdDelta0IsoUnit_fc.{u}.hom ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private lemma uncurry_comp_pre_fc {A B C Q : SSet.{u}}
    (m : C ⟶ (ihom B).obj Q) (f : A ⟶ B) :
    MonoidalClosed.uncurry (m ≫ (MonoidalClosed.pre f).app Q) =
      (f ▷ C) ≫ MonoidalClosed.uncurry m := by
  simp [MonoidalClosed.uncurry_eq, MonoidalClosed.pre, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]

private lemma pre_delta0_eq_of_eval1_eq_fc {X Q : SSet.{u}}
    {f g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q}
    (h : f ≫ internalHomEdgeEval₁ Q = g ≫ internalHomEdgeEval₁ Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
      g ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q := by
  apply MonoidalClosed.uncurry_injective
  have hunc : ∀ (k : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q),
      MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
        (stdDelta0IsoUnit_fc.{u}.hom ▷ X) ≫ (λ_ X).hom ≫ (k ≫ internalHomEdgeEval₁ Q) := by
    intro k
    rw [uncurry_comp_pre_fc, delta0_eq_unitHom_fc, MonoidalClosed.uncurry_eq]
    dsimp only [internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
  rw [hunc f, hunc g, h]

private lemma pre_delta1_eq_of_eval0_eq_fc {X Q : SSet.{u}}
    {f g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q}
    (h : f ≫ internalHomEdgeEval₀ Q = g ≫ internalHomEdgeEval₀ Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
      g ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q := by
  apply MonoidalClosed.uncurry_injective
  have hunc : ∀ (k : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q),
      MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q) =
        (stdDelta0IsoUnit_fc.{u}.hom ▷ X) ≫ (λ_ X).hom ≫ (k ≫ internalHomEdgeEval₀ Q) := by
    intro k
    rw [uncurry_comp_pre_fc, delta1_eq_unitHom_fc, MonoidalClosed.uncurry_eq]
    dsimp only [internalHomEdgeEval₀, internalHomEvaluationAtVertex]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
  rw [hunc f, hunc g, h]

/-- Glue two arrow maps `sqL, sqR : X ⟶ Fun(Δ[1], Q)` with matching `ev₁` into a map
`X ⟶ Fun(PullbackCornerShape, Q)`. -/
private def pullbackCornerMapOfArrows_fc {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ Q.obj = sqR ≫ internalHomEdgeEval₁ Q.obj) :
    X ⟶ (ihom PullbackCornerShape.{u}).obj Q.obj :=
  let hpb := ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip
  hpb.lift sqL sqR (pre_delta0_eq_of_eval1_eq_fc h1)

private lemma pullbackCornerMapOfArrows_fc_left {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ Q.obj = sqR ≫ internalHomEdgeEval₁ Q.obj) :
    pullbackCornerMapOfArrows_fc Q sqL sqR h1 ≫
      internalHomPrecomp pullbackCornerLeftInclusion.{u} Q.obj = sqL :=
  (((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip).lift_fst _ _ _

private lemma pullbackCornerMapOfArrows_fc_right {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ Q.obj = sqR ≫ internalHomEdgeEval₁ Q.obj) :
    pullbackCornerMapOfArrows_fc Q sqL sqR h1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} Q.obj = sqR :=
  (((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip).lift_snd _ _ _

/-- Glue two arrow maps `sqL, sqR : X ⟶ Fun(Δ[1], Q)` with matching `ev₀` into a map
`X ⟶ Fun(PushoutCornerShape, Q)`. -/
private def pushoutCornerMapOfArrows_fc {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj) :
    X ⟶ (ihom PushoutCornerShape.{u}).obj Q.obj :=
  let hpb := ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip
  hpb.lift sqL sqR (pre_delta1_eq_of_eval0_eq_fc h0)

private lemma pushoutCornerMapOfArrows_fc_left {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj) :
    pushoutCornerMapOfArrows_fc Q sqL sqR h0 ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{u} Q.obj = sqL :=
  (((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip).lift_fst _ _ _

private lemma pushoutCornerMapOfArrows_fc_right {X : SSet.{u}} (Q : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj) :
    pushoutCornerMapOfArrows_fc Q sqL sqR h0 ≫
      internalHomPrecomp pushoutCornerRightInclusion.{u} Q.obj = sqR :=
  (((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip).lift_snd _ _ _

/-- Helper: lift a `1`-simplex `sqL, sqR : Δ[1] ⟶ Fun(Δ[1], A)` into `underSliceLeftRoof A W x`. -/
private def underSliceLeftRoofEdgeOfArrows_fc (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj)
    (hx : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x)
    (hw0 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR h1).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
    (hw1 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR h1).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) :
    (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoof A W x := by
  let sqC := pullbackCornerMapOfArrows_fc A sqL sqR h1
  have hrange : SSet.Subcomplex.range sqC ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj
        (isRightRoofVertex A W) := by
    rintro U _ ⟨σ, rfl⟩ i
    change isRightRoofVertex A W
      (((ihom PullbackCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (sqC.app U σ))
    rw [← NatTrans.naturality_apply sqC (SimplexCategory.const ⦋0⦌ U.unop i).op σ]
    generalize hj_def : (SSet.stdSimplex.objEquiv σ).toOrderHom i = j
    fin_cases j
    · have hj : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ =
          (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.objEquiv.injective; ext k; fin_cases k
        exact congrArg Fin.val hj_def
      rw [hj]; exact hw0
    · have hj : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ =
          (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.objEquiv.injective; ext k; fin_cases k
        exact congrArg Fin.val hj_def
      rw [hj]; exact hw1
  let sqRR : (Δ[1] : SSet.{u}) ⟶ (rightRoofQCat A W).obj :=
    SSet.Subcomplex.lift sqC hrange
  have hRR_incl : sqRR ≫ (rightRoofQCatIncl A W).hom = sqC :=
    SSet.Subcomplex.lift_ι sqC hrange
  refine pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) sqRR ?_
  rw [← Category.assoc]
  change _ = (sqRR ≫ (rightRoofQCatIncl A W).hom ≫
      internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) ≫ internalHomEdgeEval₀ A.obj
  rw [← Category.assoc sqRR, hRR_incl, pullbackCornerMapOfArrows_fc_left, hx]

private lemma underSliceLeftRoofEdgeOfArrows_fc_rightEval (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj)
    (hx : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x)
    (hw0 hw1) :
    underSliceLeftRoofEdgeOfArrows_fc A W x sqL sqR h1 hx hw0 hw1 ≫
      underSliceLeftRoofRightEval A W x = sqR ≫ internalHomEdgeEval₀ A.obj := by
  unfold underSliceLeftRoofEdgeOfArrows_fc underSliceLeftRoofRightEval rightRoofEvalRight
  dsimp only
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [← Category.assoc, ← Category.assoc]
  erw [SSet.Subcomplex.lift_ι]
  rw [pullbackCornerMapOfArrows_fc_right]

private lemma underSliceLeftRoofEdgeOfArrows_fc_toEdgeSourceFiber (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (h1 : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj)
    (hx : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x)
    (hw0 hw1) :
    underSliceLeftRoofEdgeOfArrows_fc A W x sqL sqR h1 hx hw0 hw1 ≫
      underSliceLeftRoofToEdgeSourceFiber A W x =
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) sqL hx.symm := by
  apply pullback.hom_ext
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  · unfold underSliceLeftRoofEdgeOfArrows_fc underSliceLeftRoofToEdgeSourceFiber
    dsimp only
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
    dsimp only [rightRoofToArrow, ObjectProperty.homMk]
    rw [← Category.assoc]
    erw [SSet.Subcomplex.lift_ι]
    exact pullbackCornerMapOfArrows_fc_left A sqL sqR h1

private lemma isRightRoofVertex_of_right_edge_fc (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (c : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌)
    (e : A.obj _⦋1⦌)
    (he : (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) c =
      arrowVertexOfEdge e)
    (hw : W.marked e) :
    isRightRoofVertex A W c := by
  unfold isRightRoofVertex
  have hmap :
      (internalHomVertexMap PullbackCornerShape.{u} A.obj c).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      e := by
    have h1 :
        pullbackCornerRightInclusion.{u} ≫ internalHomVertexMap PullbackCornerShape.{u} A.obj c =
        internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
          ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) c) := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    change (pullbackCornerRightInclusion.{u} ≫ internalHomVertexMap PullbackCornerShape.{u} A.obj c).app
      (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e
    rw [h2, he]
    unfold internalHomVertexMap arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e
  rwa [hmap]

/-- **Unconditional `hEssSurj` for Group 1 (`underSliceLeftRoofToRightPullback`)**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`, the map
`underSliceLeftRoofToRightPullback` is essentially surjective on homotopy categories. -/
theorem directDG_underSliceLeftRoof_hEssSurj
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (z : (underSliceLeftRoofPullback directDGCoherentNerveToLocalizedQCatMap x) _⦋0⦌) :
    ∃ u : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋0⦌,
      Nonempty ((SSet.hoFunctor.map
        (underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk u) ≅
        SSet.Truncated.HomotopyCategory.mk z) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W_sat := saturatedEdgeMarking ell
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory (edgeSourceFiber L.obj xL) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj xL)
  have : SSet.InnerFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL) :=
    (underSliceLeftRoofRightEval_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) xL) :=
    SSet.quasicategory_of_innerFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)
  have : SSet.InnerFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)) :=
    (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration _)).innerFibration
  have : SSet.Quasicategory (pullback ell.hom (edgeSourceFiberTarget L.obj xL)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL))
  have : SSet.InnerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)) :=
    (qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L xL)).innerFibration
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL))
  -- Step 1: Pull `z` back along the bicategorical equivalence `f : targetPullback ⟶ leftRoofPullback`.
  let f := underSliceTargetPullbackToLeftRoofPullback ell x
  have hfEq := underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x
  have : (SSet.hoFunctor.map f).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hfEq
  let zObj : SSet.hoFunctor.obj (underSliceLeftRoofPullback ell x) :=
    SSet.Truncated.HomotopyCategory.mk z
  let z₀Obj := (SSet.hoFunctor.map f).toFunctor.objPreimage zObj
  let z₀ : (pullback ell.hom (edgeSourceFiberTarget L.obj xL)) _⦋0⦌ := z₀Obj.as.as
  have hIsoZ : SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) ≅ zObj :=
    (SSet.hoFunctor.map f).toFunctor.objObjPreimageIso zObj
  -- Step 2: Obtain the left-fraction roof edge `σ` from `z₀` to `toTargetPullback u₀`.
  obtain ⟨u₀, Y, Q, w, σ, hwGen, hσ1, hσ0, hσFst, hσSndEq⟩ :=
    directDG_underSliceTargetPullback_exists_roofEdge_to_image x z₀
  let yA : A.obj _⦋0⦌ := (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀
  let w_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hwA_sat : W_sat.marked w_A := by
    have hgen : GeneratedWeakEquivalence
        (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom
          (CategoryTheory.ComposableArrows.mk₁ w))) := hwGen
    exact (saturatedEdgeMarking_iff_factorization_fc ell w_A).2
      ((saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w_A
        (CategoryTheory.ComposableArrows.mk₁ w) rfl).2 hgen)
  have hwA_d1 : A.obj.δ (1 : Fin 2) w_A = yA := by
    dsimp only [w_A]
    rw [← hσFst, ← SSet.δ_naturality_apply, hσ1]
  have hwA_d0 : A.obj.δ (0 : Fin 2) w_A = (edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) u₀ := by
    dsimp only [w_A]
    rw [← hσFst, ← SSet.δ_naturality_apply, hσ0]
    change ((edgeSourceFiberToTargetPullback ell.hom x ≫
      pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌)) u₀ = _
    unfold edgeSourceFiberToTargetPullback
    rw [pullback.lift_fst]
  -- Step 3: Build the vertex `u = (g, w_A)` in `underSliceLeftRoof A W_sat x` over `yA`.
  let gVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (edgeSourceFiberToHom A.obj x).app (op ⦋0⦌) u₀
  let wVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ := arrowVertexOfEdge w_A
  have hgw_ev1 : SSet.yonedaEquiv.symm gVert ≫ internalHomEdgeEval₁ A.obj =
      SSet.yonedaEquiv.symm wVert ≫ internalHomEdgeEval₁ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    change (edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) u₀ =
      (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (arrowVertexOfEdge w_A)
    rw [← hwA_d0]
    exact (internalHomEdgeEval₁_arrowVertexOfEdge_fc w_A).symm
  let uC_map : (Δ[0] : SSet.{1}) ⟶ (ihom PullbackCornerShape.{1}).obj A.obj :=
    pullbackCornerMapOfArrows_fc A (SSet.yonedaEquiv.symm gVert) (SSet.yonedaEquiv.symm wVert)
      hgw_ev1
  have huC_range : SSet.Subcomplex.range uC_map ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{1} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{1} A)).obj
        (isRightRoofVertex A W_sat) := by
    rintro U _ ⟨σ₀, rfl⟩ i
    change isRightRoofVertex A W_sat
      (((ihom PullbackCornerShape.{1}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (uC_map.app U σ₀))
    rw [← NatTrans.naturality_apply uC_map (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀]
    have h0 : (Δ[0] : SSet.{1}).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀ =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply SSet.stdSimplex.ext; intro k
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [h0]
    refine isRightRoofVertex_of_right_edge_fc A W_sat _ w_A ?_ hwA_sat
    change (uC_map ≫ internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = wVert
    rw [pullbackCornerMapOfArrows_fc_right]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv wVert
  let uRR_map : (Δ[0] : SSet.{1}) ⟶ (rightRoofQCat A W_sat).obj :=
    SSet.Subcomplex.lift uC_map huC_range
  have huRR_ev0 : endpointVertex A.obj x =
      uRR_map ≫ (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj := by
    rw [← Category.assoc]
    change endpointVertex A.obj x =
      (uRR_map ≫ (rightRoofQCatIncl A W_sat).hom ≫
        internalHomPrecomp pullbackCornerLeftInclusion.{1} A.obj) ≫ internalHomEdgeEval₀ A.obj
    have huRR_incl : uRR_map ≫ (rightRoofQCatIncl A W_sat).hom = uC_map :=
      SSet.Subcomplex.lift_ι uC_map huC_range
    rw [← Category.assoc uRR_map]
    erw [huRR_incl]
    rw [pullbackCornerMapOfArrows_fc_left]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_endpointVertex_fc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex A.obj x)
        (g := internalHomEdgeEval₀ A.obj)) (op ⦋0⦌)) u₀
    change x = (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj) ≫
      internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) u₀
    rw [← hcond]
    exact (yonedaEquiv_endpointVertex_fc x).symm
  let u_map : (Δ[0] : SSet.{1}) ⟶ underSliceLeftRoof A W_sat x :=
    pullback.lift (𝟙 (Δ[0] : SSet.{1})) uRR_map (by rw [Category.id_comp]; exact huRR_ev0)
  let u : (underSliceLeftRoof A W_sat x) _⦋0⦌ := SSet.yonedaEquiv u_map
  -- Step 4: Build a vertical equivalence edge `η_pb` in `underSliceLeftRoofPullback ell x`
  -- from `f(z₀)` to `φ(u)` over `id_yA`.
  let σL : (edgeSourceFiber L.obj xL) _⦋1⦌ :=
    (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌) σ
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    SSet.yonedaEquiv.symm σL ≫ edgeSourceFiberToHom L.obj xL
  let w_L : L.obj _⦋1⦌ := ell.hom.app (op ⦋1⦌) w_A
  let ew_L : SSet.Edge (ell.hom.app (op ⦋0⦌) yA)
      (ell.hom.app (op ⦋0⦌) ((edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) u₀)) :=
    SSet.Edge.mk w_L
      (by change L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) w_A) = _; rw [← SSet.δ_naturality_apply, hwA_d1])
      (by change L.obj.δ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) w_A) = _; rw [← SSet.δ_naturality_apply, hwA_d0])
  let csIdW : SSet.Edge.CompStruct (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)) ew_L ew_L :=
    SSet.Edge.CompStruct.idComp ew_L
  let sqR : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowSquareMap csIdW.simplex csIdW.simplex rfl
  have hsq_ev1 : sqL ≫ internalHomEdgeEval₁ L.obj = sqR ≫ internalHomEdgeEval₁ L.obj := by
    apply SSet.yonedaEquiv.injective
    have hL1 : SSet.yonedaEquiv (sqL ≫ internalHomEdgeEval₁ L.obj) = w_L := by
      dsimp only [sqL]
      rw [Category.assoc]
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σL ≫ edgeSourceFiberTarget L.obj xL) = w_L
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      dsimp only [σL]
      change (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
        edgeSourceFiberTarget L.obj xL).app (op ⦋1⦌) σ = w_L
      rw [← pullback.condition]
      change ell.hom.app (op ⦋1⦌)
        ((pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌) σ) = w_L
      rw [hσFst]
    have hR1 : SSet.yonedaEquiv (sqR ≫ internalHomEdgeEval₁ L.obj) = w_L := by
      rw [SSet.yonedaEquiv_comp]
      dsimp only [internalHomEdgeEval₁, stdSimplex1Vertex1, sqR]
      exact (arrowSquareMap_eval1 csIdW.simplex csIdW.simplex rfl).trans csIdW.d₀
    exact hL1.trans hR1.symm
  have hsqL_ev0 : sqL ≫ internalHomEdgeEval₀ L.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex L.obj xL := by
    dsimp only [sqL]
    rw [Category.assoc]
    change SSet.yonedaEquiv.symm σL ≫
      (pullback.snd (endpointVertex L.obj xL) (internalHomEdgeEval₀ L.obj) ≫
        internalHomEdgeEval₀ L.obj) = _
    rw [← pullback.condition, ← Category.assoc]
    congr 1; apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  have hwL0 : isRightRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_fc L sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_fc L (equivEdgeMarking L.obj) _
      (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge ?_ ((equivEdgeMarking L.obj).id_marked _)
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_fc L sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_fc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csIdW.d₂]
  have hwL1 : isRightRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_fc L sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_fc L (equivEdgeMarking L.obj) _ w_L ?_
      ((saturatedEdgeMarking_iff_equiv_fc ell w_A).1 hwA_sat)
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_fc L sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_fc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csIdW.d₀]
    rfl
  let η_roof_map : (Δ[1] : SSet.{1}) ⟶ underSliceLeftRoof L (equivEdgeMarking L.obj) xL :=
    underSliceLeftRoofEdgeOfArrows_fc L (equivEdgeMarking L.obj) xL sqL sqR hsq_ev1 hsqL_ev0 hwL0 hwL1
  have hη_rightEval : η_roof_map ≫ underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL =
      SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge ≫ ell.hom := by
    rw [underSliceLeftRoofEdgeOfArrows_fc_rightEval]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [internalHomEdgeEval₀, stdSimplex1Vertex0, sqR]
    rw [arrowSquareMap_eval0, csIdW.d₂]
    change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
      ell.hom.app (op ⦋1⦌) (SSet.Edge.id yA).edge
    exact (NatTrans.naturality_apply ell.hom (SimplexCategory.σ (0 : Fin 1)).op yA).symm
  let η_pb_map : (Δ[1] : SSet.{1}) ⟶ underSliceLeftRoofPullback ell x :=
    pullback.lift (SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge) η_roof_map hη_rightEval.symm
  let η_pb : (underSliceLeftRoofPullback ell x) _⦋1⦌ := SSet.yonedaEquiv η_pb_map
  -- Prove `η_roof` is an equivalence via `underSliceLeftRoofToEdgeSourceFiber`!
  have hproj_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL) :
        (⟨underSliceLeftRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber L.obj xL, inferInstance⟩) := by
    have hsec := edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence L xL
    exact IsBicategoricalEquivalence.of_comp_left hsec (by
      have hid : (ObjectProperty.homMk
            (edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL) :
            (⟨edgeSourceFiber L.obj xL, inferInstance⟩ : SSet.QCat.{1}) ⟶
              ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩) ≫
          ObjectProperty.homMk (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL) =
          𝟙 _ := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact edgeSourceFiberToUnderSliceLeftRoof_comp_proj L (equivEdgeMarking L.obj) xL
      rw [hid]
      exact isBicategoricalEquivalence_of_qcatIso (Iso.refl _))
  have hη_roof_eq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)) := by
    have : (SSet.hoFunctor.map
        (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence hproj_eq
    have hmapped : ((SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)).map
        (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)).edge = σL := by
      change (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL).app (op ⦋1⦌)
        (SSet.yonedaEquiv η_roof_map) = σL
      rw [← SSet.yonedaEquiv_comp, underSliceLeftRoofEdgeOfArrows_fc_toEdgeSourceFiber]
      conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv σL]
      apply congrArg SSet.yonedaEquiv
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · simp [sqL, edgeSourceFiberToHom]
    have hIsoMap : IsIso ((SSet.hoFunctor.map
        (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)))) := by
      have hEq : (SSet.hoFunctor.map
          (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)).toFunctor.map
          (edgeHomotopyClass (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map))) =
          edgeHomotopyClass ((SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)).map
            (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)) := rfl
      rw [hEq]
      exact edgeIsEquivalence_of_edge_eq_fc hσSndEq hmapped.symm
    exact isIso_of_reflects_iso _
      (SSet.hoFunctor.map (underSliceLeftRoofToEdgeSourceFiber L (equivEdgeMarking L.obj) xL)).toFunctor
  have : SSet.InnerFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL) :=
    (underSliceLeftRoofRightEval_qcatIsofibration L xL).innerFibration
  have hη_pb_eq : EdgeIsEquivalence (SSet.Edge.mk' η_pb) := by
    refine pullback_vertical_edge_isEquivalence ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL) η_pb yA ?_ ?_
    · change (pullback.fst ell.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv η_pb_map) = _
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rfl
    · have hsnd : ((SSet.Edge.mk' η_pb).map
          (pullback.snd ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL))).edge =
          SSet.yonedaEquiv η_roof_map := by
        change (pullback.snd ell.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv η_pb_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      exact edgeIsEquivalence_of_edge_eq_fc hη_roof_eq hsnd.symm
  -- Identify `δ 1 η_pb = f(z₀)` and `δ 0 η_pb = φ(u)`.
  have hη_d1 : (underSliceLeftRoofPullback ell x).δ (1 : Fin 2) η_pb = f.app (op ⦋0⦌) z₀ := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rw [(SSet.Edge.id yA).src_eq]
      change yA = (f ≫ pullback.fst ell.hom _).app (op ⦋0⦌) z₀
      simp [f, underSliceTargetPullbackToLeftRoofPullback, yA]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
          dsimp only [rightRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pullbackCornerShape_isPushout.{1}.op).flip).hom_ext
        · change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj = _
          have hL : η_roof_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj = sqL := by
            unfold η_roof_map underSliceLeftRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_fc_left L sqL sqR hsq_ev1
          rw [hL]
          have hf_symm : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) z₀) =
              SSet.yonedaEquiv.symm z₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hR_comp : f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj =
              pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
                edgeSourceFiberToHom L.obj xL := by
            dsimp only [f, underSliceTargetPullbackToLeftRoofPullback,
              edgeSourceFiberToUnderSliceLeftRoof]
            rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc]
            have h1 : (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj = 𝟙 _ :=
              congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow L _)
            rw [Category.assoc (edgeSourceFiberToHom L.obj xL), h1]
            erw [Category.comp_id]
          rw [hf_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, ← SSet.δ_naturality_apply]
          have hσL1 : (edgeSourceFiber L.obj xL).δ (1 : Fin 2) σL =
              (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀ := by
            dsimp only [σL]; rw [← SSet.δ_naturality_apply, hσ1]
          rw [hσL1, Equiv.apply_symm_apply]
          rfl
        · change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj = _
          have hR : η_roof_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj = sqR := by
            unfold η_roof_map underSliceLeftRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_fc_right L sqL sqR hsq_ev1
          rw [hR]
          have hf_symm : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) z₀) =
              SSet.yonedaEquiv.symm z₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hR_comp : f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj =
              pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
                edgeSourceFiberToHom L.obj xL ≫
                internalHomPrecomp (pullbackCornerRightInclusion.{1} ≫
                  pullbackCornerLeftRetract.{1}) L.obj := by
            dsimp only [f, underSliceTargetPullbackToLeftRoofPullback,
              edgeSourceFiberToUnderSliceLeftRoof]
            rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc,
              Category.assoc (edgeSourceFiberToHom L.obj xL),
              ← Category.assoc (arrowToRightRoof L (equivEdgeMarking L.obj)).hom,
              show (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                internalHomPrecomp pullbackCornerLeftRetract.{1} L.obj from
                congrArg (·.hom) (arrowToRightRoof_comp_incl L _),
              internalHomPrecomp_comp]
          rw [hf_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csIdW.d₂,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change arrowVertexOfEdge (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge = _
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
          apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm.injective
          apply MonoidalClosed.uncurry'_injective
          apply SSet.yonedaEquiv.injective
          dsimp only [arrowVertexOfEdge]
          rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
          have hR_eq : pullbackCornerRightInclusion.{1} ≫ pullbackCornerLeftRetract.{1} =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
                SSet.stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hR_eq]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
              ((edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋1⦌)
              ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
                SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          have hconst : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
              SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
              (SSet.Edge.id stdSimplex1Vertex1).edge := by
            apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hconst]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj _).app (op ⦋1⦌)
              ((Δ[1] : SSet.{1}).map (SimplexCategory.σ (0 : Fin 1)).op stdSimplex1Vertex1)
          rw [NatTrans.naturality_apply]
          have htgt : (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
              ((edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋0⦌)
              stdSimplex1Vertex1 = ell.hom.app (op ⦋0⦌) yA := by
            rw [← internalHomEvaluationAtVertex_app_vertex]
            have hc := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := ell.hom)
                (g := edgeSourceFiberTarget L.obj xL)) (op ⦋0⦌)) z₀
            exact hc.symm
          rw [htgt]
          rfl
  have hη_d0 : (underSliceLeftRoofPullback ell x).δ (0 : Fin 2) η_pb =
      (underSliceLeftRoofToRightPullback ell W_sat
        (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rw [(SSet.Edge.id yA).tgt_eq]
      change yA = (underSliceLeftRoofToRightPullback ell W_sat
        (saturatedEdgeMarking_inverts ell) x ≫ pullback.fst ell.hom _).app (op ⦋0⦌) u
      unfold underSliceLeftRoofToRightPullback
      rw [pullback.lift_fst]
      change yA = SSet.yonedaEquiv (u_map ≫ underSliceLeftRoofRightEval A W_sat x)
      unfold u_map underSliceLeftRoofRightEval rightRoofEvalRight
      rw [← Category.assoc]; erw [pullback.lift_snd]
      rw [← Category.assoc, ← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
      rw [pullbackCornerMapOfArrows_fc_right, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ((internalHomEdgeEval₀_arrowVertexOfEdge_fc w_A).trans hwA_d1).symm
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
          dsimp only [rightRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pullbackCornerShape_isPushout.{1}.op).flip).hom_ext
        · change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj = _
          have hL : η_roof_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj = sqL := by
            unfold η_roof_map underSliceLeftRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_fc_left L sqL sqR hsq_ev1
          rw [hL]
          have hu_symm : SSet.yonedaEquiv.symm ((underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u) =
              u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
                (saturatedEdgeMarking_inverts ell) x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have hR_comp : u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{1} L.obj =
              SSet.yonedaEquiv.symm gVert ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            unfold underSliceLeftRoofToRightPullback underSliceLeftRoofMap u_map
            rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc]
            erw [pullback.lift_snd_assoc]
            rw [← Category.assoc (rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell))]
            rw [
              show rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (rightRoofQCatIncl A W_sat).hom ≫ (ihom PullbackCornerShape.{1}).map ell.hom from
                SSet.Subcomplex.lift_ι _ _,
              Category.assoc (rightRoofQCatIncl A W_sat).hom]
            erw [(MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).naturality ell.hom]
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            rw [← Category.assoc]
            erw [pullbackCornerMapOfArrows_fc_left]
          rw [hu_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, ← SSet.δ_naturality_apply]
          have hσL0 : (edgeSourceFiber L.obj xL).δ (0 : Fin 2) σL =
              (edgeSourceFiberMap ell.hom x).app (op ⦋0⦌) u₀ := by
            dsimp only [σL]; rw [← SSet.δ_naturality_apply, hσ0]
            change (edgeSourceFiberToTargetPullback ell.hom x ≫
              pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) u₀ = _
            rw [← edgeSourceFiberMap_eq_comp_targetPullback]
          rw [hσL0, Equiv.apply_symm_apply]
          change (edgeSourceFiberMap ell.hom x ≫ edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌) u₀ = _
          dsimp only [edgeSourceFiberMap, edgeSourceFiberToHom]
          rw [pullback.lift_snd]
          rfl
        · change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj = _
          have hR : η_roof_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L _).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj = sqR := by
            unfold η_roof_map underSliceLeftRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_fc_right L sqL sqR hsq_ev1
          rw [hR]
          have hu_symm : SSet.yonedaEquiv.symm ((underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u) =
              u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
                (saturatedEdgeMarking_inverts ell) x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have hR_comp : u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{1} L.obj =
              SSet.yonedaEquiv.symm wVert ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            unfold underSliceLeftRoofToRightPullback underSliceLeftRoofMap u_map
            rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc]
            erw [pullback.lift_snd_assoc]
            rw [← Category.assoc (rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell))]
            rw [
              show rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (rightRoofQCatIncl A W_sat).hom ≫ (ihom PullbackCornerShape.{1}).map ell.hom from
                SSet.Subcomplex.lift_ι _ _,
              Category.assoc (rightRoofQCatIncl A W_sat).hom]
            erw [(MonoidalClosed.pre pullbackCornerRightInclusion.{1}).naturality ell.hom]
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            rw [← Category.assoc]
            erw [pullbackCornerMapOfArrows_fc_right]
          rw [hu_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csIdW.d₀,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm.injective
          apply MonoidalClosed.uncurry'_injective
          apply SSet.yonedaEquiv.injective
          dsimp only [arrowVertexOfEdge, wVert]
          have hnat : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm
              (((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌)
                ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj A.obj))
                  (MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A)))) =
              MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A) ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            apply (SSet.unitHomEquiv _).injective
            rw [Equiv.apply_symm_apply]
            have hcomp : ∀ {X Y : SSet.{1}} (f : X ⟶ Y) (g : 𝟙_ SSet.{1} ⟶ X),
                SSet.unitHomEquiv Y (g ≫ f) = f.app (op ⦋0⦌) (SSet.unitHomEquiv X g) := by
              intro X Y f g; rfl
            rw [hcomp]
          rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply, hnat]
          have hunc_nat : MonoidalClosed.uncurry'
              (MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A) ≫
                (ihom (Δ[1] : SSet.{1})).map ell.hom) =
              SSet.yonedaEquiv.symm w_A ≫ ell.hom := by
            simp only [MonoidalClosed.uncurry', MonoidalClosed.curry',
              MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
              Category.assoc, Iso.inv_hom_id_assoc]
          rw [hunc_nat, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
  let eIso : SSet.Edge (f.app (op ⦋0⦌) z₀)
      ((underSliceLeftRoofToRightPullback ell W_sat
        (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u) :=
    SSet.Edge.mk η_pb hη_d1 hη_d0
  have heIso : IsIso (edgeHomotopyClass eIso) :=
    edgeIsEquivalence_of_edge_eq_fc hη_pb_eq rfl
  refine ⟨u, ⟨(asIso (edgeHomotopyClass eIso)).symm ≪≫ hIsoZ⟩⟩

/-- **Unconditional `hOreLift` for Group 1 (`underSliceLeftRoofToRightPullback`)**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`, every `u` in
`underSliceLeftRoof A W_sat x`, and every `W_sat`-marked edge `s` starting at `rightEval u`,
there exists a `1`-simplex `eLift` in `underSliceLeftRoof A W_sat x` starting at `u` with
`rightEval eLift = s`. -/
theorem directDG_underSliceLeftRoof_hOreLift
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (u : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋0⦌)
    (s : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (hs_src : directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) s =
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋0⦌) u)
    (_hs_sat : (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked s) :
    ∃ eLift : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋1⦌,
      (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ (1 : Fin 2) eLift = u ∧
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋1⦌) eLift = s := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W_sat := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  -- Extract the left leg `f : x → y'` and right leg `w : y → y'` (in `W_sat`) of `u`.
  let uRR : (rightRoofQCat A W_sat).obj _⦋0⦌ :=
    (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) u
  let uC : ((ihom PullbackCornerShape.{1}).obj A.obj) _⦋0⦌ :=
    (rightRoofQCatIncl A W_sat).hom.app (op ⦋0⦌) uRR
  let fVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pullbackCornerLeftInclusion.{1} A.obj).app (op ⦋0⦌) uC
  let wVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj).app (op ⦋0⦌) uC
  let f_e : A.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm fVert))
  let w_e : A.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm wVert))
  have hfVert : arrowVertexOfEdge f_e = fVert := by
    simp [arrowVertexOfEdge, f_e]
  have hwVert : arrowVertexOfEdge w_e = wVert := by
    simp [arrowVertexOfEdge, w_e]
  have hw_sat : W_sat.marked w_e := by
    have huMem : isRightRoofVertex A W_sat uC := uRR.2 0
    unfold isRightRoofVertex at huMem
    have hEq : (internalHomVertexMap PullbackCornerShape.{1} A.obj uC).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{1}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        w_e := by
      have h1 : pullbackCornerRightInclusion.{1} ≫ internalHomVertexMap PullbackCornerShape.{1} A.obj uC =
          internalHomVertexMap (Δ[1] : SSet.{1}) A.obj wVert := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change (pullbackCornerRightInclusion.{1} ≫
        internalHomVertexMap PullbackCornerShape.{1} A.obj uC).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w_e
      rw [h2, ← hwVert]
      unfold internalHomVertexMap arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv w_e
    rwa [hEq] at huMem
  have hf_src : A.obj.δ (1 : Fin 2) f_e = x := by
    have hev0 : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) fVert = A.obj.δ (1 : Fin 2) f_e := by
      rw [← hfVert]; exact internalHomEdgeEval₀_arrowVertexOfEdge_fc f_e
    rw [← hev0]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex A.obj x)
        (g := (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj)) (op ⦋0⦌)) u
    change (pullback.snd _ _ ≫ (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj).app
      (op ⦋0⦌) u = x
    rw [← hcond]
    exact yonedaEquiv_endpointVertex_fc x
  have hw_src : A.obj.δ (1 : Fin 2) w_e = A.obj.δ (1 : Fin 2) s := by
    rw [hs_src]
    have hev0 : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) wVert = A.obj.δ (1 : Fin 2) w_e := by
      rw [← hwVert]; exact internalHomEdgeEval₀_arrowVertexOfEdge_fc w_e
    exact hev0.symm
  have hfw_tgt : A.obj.δ (0 : Fin 2) f_e = A.obj.δ (0 : Fin 2) w_e := by
    have h1 : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) fVert = A.obj.δ (0 : Fin 2) f_e := by
      rw [← hfVert]; exact internalHomEdgeEval₁_arrowVertexOfEdge_fc f_e
    have h2 : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) wVert = A.obj.δ (0 : Fin 2) w_e := by
      rw [← hwVert]; exact internalHomEdgeEval₁_arrowVertexOfEdge_fc w_e
    rw [← h1, ← h2]
    have hpb := ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pullbackCornerShape_isPushout.{1}.op).flip
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) uC
    have hev : ∀ v : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌,
        (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) v =
          (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).app (op ⦋0⦌)
            (((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app A.obj).app (op ⦋0⦌) v) := by
      intro v
      rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex,
        internalHomEvaluationAtVertex_app_vertex]
      have hnat : SSet.stdSimplex.δ (0 : Fin 2) ≫ internalHomVertexMap (Δ[1] : SSet.{1}) A.obj v =
          internalHomVertexMap (Δ[0] : SSet.{1}) A.obj
            (((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app A.obj).app (op ⦋0⦌) v) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have hnat0 := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rw [← hnat0]
      have h1' : stdSimplex1Vertex1 = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [h1']; rfl
    rw [hev fVert, hev wVert]
    exact congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).app (op ⦋0⦌)) hw
  -- Lift `s` and `w_e` to ordinary morphisms in `DirectDGSimplicialCategory` and apply left Ore!
  obtain ⟨α_w, hα_w⟩ := ordinaryNerveToSimplicialNerve_edge_surjective DirectDGSimplicialCategory w_e
  obtain ⟨α_s, hα_s⟩ := ordinaryNerveToSimplicialNerve_edge_surjective DirectDGSimplicialCategory s
  change directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α_w = w_e at hα_w
  change directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α_s = s at hα_s
  have hw_ord_gen : DirectDGGeneratedWeakEquivalence (CategoryTheory.ComposableArrows.hom α_w) :=
    (saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w_e α_w hα_w).1
      ((saturatedEdgeMarking_iff_factorization_fc ell w_e).1 hw_sat)
  have hnerve_src : ∀ (α : (nerve DirectDGSimplicialCategory) _⦋1⦌),
      A.obj.δ (1 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm α.left) := by
    intro α
    have hnat := ConcreteCategory.congr_hom
      (directDGOrdinaryNerveToHomotopyCoherentNerve.naturality (SimplexCategory.δ (1 : Fin 2)).op) α
    change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) ≫
        directDGHomotopyCoherentNerve.map (SimplexCategory.δ (1 : Fin 2)).op) α = _
    rw [← hnat]
    apply congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌))
    exact CategoryTheory.ComposableArrows.ext₀ rfl
  have hnerve_tgt : ∀ (α : (nerve DirectDGSimplicialCategory) _⦋1⦌),
      A.obj.δ (0 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm α.right) := by
    intro α
    have hnat := ConcreteCategory.congr_hom
      (directDGOrdinaryNerveToHomotopyCoherentNerve.naturality (SimplexCategory.δ (0 : Fin 2)).op) α
    change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) ≫
        directDGHomotopyCoherentNerve.map (SimplexCategory.δ (0 : Fin 2)).op) α = _
    rw [← hnat]
    apply congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌))
    exact CategoryTheory.ComposableArrows.ext₀ rfl
  have hobj_eq : α_w.left = α_s.left := by
    apply directDGOrdinaryHomotopyFunctor_obj_injective
    have h1 : directDGOrdinaryHomotopyFunctor.obj α_w.left =
        homotopyObject (A.obj.δ (1 : Fin 2) w_e) := by
      rw [← hα_w, hnerve_src]; rfl
    have h2 : directDGOrdinaryHomotopyFunctor.obj α_s.left =
        homotopyObject (A.obj.δ (1 : Fin 2) s) := by
      rw [← hα_s, hnerve_src]; rfl
    rw [h1, h2, hw_src]
  let s_ord : α_w.left ⟶ α_s.right := eqToHom hobj_eq ≫ CategoryTheory.ComposableArrows.hom α_s
  obtain ⟨Q_ord, w'_ord, g_ord, hw'_ord, hOre_sq⟩ :=
    directDGOrdinaryHomotopy_leftOre s_ord (CategoryTheory.ComposableArrows.hom α_w) hw_ord_gen
  -- Translate the Ore square back into edges in `A.obj`.
  let w'_e : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let g_e : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hw'_sat : W_sat.marked w'_e :=
    (saturatedEdgeMarking_iff_factorization_fc ell w'_e).2
      ((saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w'_e
        (CategoryTheory.ComposableArrows.mk₁ w'_ord) rfl).2 hw'_ord)
  let e_s : SSet.Edge (A.obj.δ (1 : Fin 2) s) (A.obj.δ (0 : Fin 2) s) := SSet.Edge.mk' s
  let e_w : SSet.Edge (A.obj.δ (1 : Fin 2) s) (A.obj.δ (0 : Fin 2) w_e) :=
    SSet.Edge.mk w_e hw_src rfl
  let q_v : A.obj _⦋0⦌ :=
    directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm Q_ord)
  have hw'_src : A.obj.δ (1 : Fin 2) w'_e = A.obj.δ (0 : Fin 2) s := by
    rw [← hα_s, hnerve_tgt]
    exact ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
  have hg_src : A.obj.δ (1 : Fin 2) g_e = A.obj.δ (0 : Fin 2) w_e := by
    rw [← hα_w, hnerve_tgt]
    exact ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
  have hw'_tgt : A.obj.δ (0 : Fin 2) w'_e = q_v :=
    ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
  have hg_tgt : A.obj.δ (0 : Fin 2) g_e = q_v :=
    ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
  let e_w' : SSet.Edge (A.obj.δ (0 : Fin 2) s) q_v := SSet.Edge.mk w'_e hw'_src hw'_tgt
  let e_g : SSet.Edge (A.obj.δ (0 : Fin 2) w_e) q_v := SSet.Edge.mk g_e hg_src hg_tgt
  have hsq_ho : edgeHomotopyClass e_w ≫ edgeHomotopyClass e_g =
      edgeHomotopyClass e_s ≫ edgeHomotopyClass e_w' := by
    have h1 : edgeHomotopyClass e_s =
        eqToHom (by rw [← hα_s, hnerve_src, ← hobj_eq]; rfl) ≫ directDGOrdinaryHomotopyFunctor.map s_ord ≫
        eqToHom (by rw [← hα_s, hnerve_tgt]; rfl) := by
      dsimp only [s_ord]
      rw [directDGOrdinaryHomotopyFunctor.map_comp]
      have heq : directDGOrdinaryHomotopyFunctor.map (eqToHom hobj_eq) =
          eqToHom (congrArg directDGOrdinaryHomotopyFunctor.obj hobj_eq) :=
        eqToHom_map directDGOrdinaryHomotopyFunctor hobj_eq
      rw [heq]
      have hαs_edge : edgeHomotopyClass e_s =
          eqToHom (by rw [← hα_s, hnerve_src]; rfl) ≫
          directDGOrdinaryHomotopyFunctor.map (CategoryTheory.ComposableArrows.hom α_s) ≫
          eqToHom (by rw [← hα_s, hnerve_tgt]; rfl) := by
        have hEdge : e_s.edge = ((CategoryTheory.nerve.edgeMk
            (CategoryTheory.ComposableArrows.hom α_s)).map
            directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
          have hmk : CategoryTheory.ComposableArrows.mk₁ (CategoryTheory.ComposableArrows.hom α_s) =
              α_s := CategoryTheory.ComposableArrows.ext₁ rfl rfl (by simp)
          exact hα_s.symm.trans (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)) hmk.symm)
        exact edgeHomotopyClass_eq_of_edge_eq_fc _ _ hEdge
      simpa [Category.assoc] using hαs_edge
    have h2 : edgeHomotopyClass e_w =
        eqToHom (by rw [← hw_src, ← hα_w, hnerve_src]; rfl) ≫
        directDGOrdinaryHomotopyFunctor.map (CategoryTheory.ComposableArrows.hom α_w) ≫
        eqToHom (by rw [← hα_w, hnerve_tgt]; rfl) :=
      edgeHomotopyClass_eq_of_edge_eq_fc _ _ (by
        have hmk : CategoryTheory.ComposableArrows.mk₁ (CategoryTheory.ComposableArrows.hom α_w) =
            α_w := CategoryTheory.ComposableArrows.ext₁ rfl rfl (by simp)
        exact hα_w.symm.trans (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)) hmk.symm))
    have h3 : edgeHomotopyClass e_w' =
        eqToHom (by rw [← hα_s, hnerve_tgt]; rfl) ≫ directDGOrdinaryHomotopyFunctor.map w'_ord :=
      (edgeHomotopyClass_eq_of_edge_eq_fc e_w'
        ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve) rfl)
    have h4 : edgeHomotopyClass e_g =
        eqToHom (by rw [← hα_w, hnerve_tgt]; rfl) ≫ directDGOrdinaryHomotopyFunctor.map g_ord :=
      (edgeHomotopyClass_eq_of_edge_eq_fc e_g
        ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve) rfl)
    rw [h1, h2, h3, h4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) hOre_sq.symm
  -- Build the right square `sqR` with `src = w_e`, `tgt = w'_e`, `ev₀ = s`, `ev₁ = g_e`.
  obtain ⟨dR_trunc, hdR_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_w ≫ edgeHomotopyClass e_g)
  let e_dR := SSet.Edge.ofTruncated dR_trunc
  let csR_top := compStructOfHomotopyCompEq e_w e_g e_dR hdR_trunc.symm
  let csR_bot := compStructOfHomotopyCompEq e_s e_w' e_dR (hsq_ho.symm.trans hdR_trunc.symm)
  let sqR : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap csR_top.simplex csR_bot.simplex (csR_top.d₁.trans csR_bot.d₁.symm)
  -- Build the left square `sqL` with `src = f_e`, `ev₀ = id_x`, `ev₁ = g_e`.
  let e_f : SSet.Edge x (A.obj.δ (0 : Fin 2) w_e) := SSet.Edge.mk f_e hf_src hfw_tgt
  obtain ⟨dL_trunc, hdL_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_f ≫ edgeHomotopyClass e_g)
  let e_dL := SSet.Edge.ofTruncated dL_trunc
  let csL_top := compStructOfHomotopyCompEq e_f e_g e_dL hdL_trunc.symm
  let csL_bot := SSet.Edge.CompStruct.idComp e_dL
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap csL_top.simplex csL_bot.simplex (csL_top.d₁.trans csL_bot.d₁.symm)
  have hsq_ev1 : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = e_g.edge from
        (arrowSquareMap_eval1 _ _ _).trans csL_top.d₀,
      show (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) = e_g.edge from
        (arrowSquareMap_eval1 _ _ _).trans csR_top.d₀]
  have hsqL_ev0 : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex A.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = (SSet.Edge.id x).edge from
        (arrowSquareMap_eval0 _ _ _).trans csL_bot.d₂]
    rw [← edge_id_yonedaEquiv_fc, Equiv.apply_symm_apply]
  have hw0 : isRightRoofVertex A W_sat
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_fc A W_sat _ w_e ?_ hw_sat
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_fc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csR_top.d₂]
    rfl
  have hw1 : isRightRoofVertex A W_sat
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_fc A W_sat _ w'_e ?_ hw'_sat
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_fc A sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_fc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csR_bot.d₀]
    rfl
  let eLift_map := underSliceLeftRoofEdgeOfArrows_fc A W_sat x sqL sqR hsq_ev1 hsqL_ev0 hw0 hw1
  refine ⟨SSet.yonedaEquiv eLift_map, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · have hMono : Mono (rightRoofQCatIncl A W_sat).hom := by
        dsimp only [rightRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
      apply hMono.right_cancellation
      apply (((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
        pullbackCornerShape_isPushout.{1}.op).flip).hom_ext
      · change SSet.stdSimplex.δ (1 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{1} A.obj = _
        have hL : eLift_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{1} A.obj = sqL := by
          unfold eLift_map underSliceLeftRoofEdgeOfArrows_fc
          dsimp only
          rw [← Category.assoc]
          erw [pullback.lift_snd]
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact pullbackCornerMapOfArrows_fc_left A sqL sqR hsq_ev1
        rw [hL]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csL_top.d₂]
        change arrowVertexOfEdge f_e = _
        rw [hfVert]
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      · change SSet.stdSimplex.δ (1 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj = _
        have hR : eLift_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{1} A.obj = sqR := by
          unfold eLift_map underSliceLeftRoofEdgeOfArrows_fc
          dsimp only
          rw [← Category.assoc]
          erw [pullback.lift_snd]
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact pullbackCornerMapOfArrows_fc_right A sqL sqR hsq_ev1
        rw [hR]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csR_top.d₂]
        change arrowVertexOfEdge w_e = _
        rw [hwVert]
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
  · change (underSliceLeftRoofRightEval A W_sat x).app (op ⦋1⦌) (SSet.yonedaEquiv eLift_map) = s
    rw [← SSet.yonedaEquiv_comp, underSliceLeftRoofEdgeOfArrows_fc_rightEval,
      SSet.yonedaEquiv_comp]
    dsimp only [internalHomEdgeEval₀, stdSimplex1Vertex0, sqR]
    rw [arrowSquareMap_eval0, csR_bot.d₂]
    rfl

/-! ### Over-slice duals (`directDG_overSliceRightRoof_hEssSurj` & `directDG_overSliceRightRoof_hOreLift`) -/

/-- Construct a vertex of `edgeTargetFiber Q x` from an edge `e : Q _⦋1⦌` with `δ 0 e = x`. -/
private noncomputable def edgeTargetFiberVertexOfEdge_fc {Q : SSet.{u}} {x : Q _⦋0⦌}
    (e : Q _⦋1⦌) (he : Q.δ (0 : Fin 2) e = x) : (edgeTargetFiber Q x) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm (arrowVertexOfEdge e)) (by
      apply SSet.yonedaEquiv.injective
      rw [Category.id_comp, yonedaEquiv_endpointVertex_fc, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, internalHomEdgeEval₁_arrowVertexOfEdge_fc, he]))

private lemma edgeTargetFiberToHom_vertexOfEdge_fc {Q : SSet.{u}} {x : Q _⦋0⦌}
    (e : Q _⦋1⦌) (he : Q.δ (0 : Fin 2) e = x) :
    (edgeTargetFiberToHom Q x).app (op ⦋0⦌) (edgeTargetFiberVertexOfEdge_fc e he) =
      arrowVertexOfEdge e := by
  dsimp only [edgeTargetFiberVertexOfEdge_fc, edgeTargetFiberToHom]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Build an edge `Δ[1] ⟶ overSliceRightRoof Q W x` from two arrow edges `sqL, sqR` with
matching `ev₀`, `sqR ≫ ev₁ = const x`, and both vertices satisfying `isLeftRoofVertex Q W`. -/
private noncomputable def overSliceRightRoofEdgeOfArrows_fc (Q : SSet.QCat.{u})
    (W : EdgeMarking Q.obj) (x : Q.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj)
    (hR1 : sqR ≫ internalHomEdgeEval₁ Q.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex Q.obj x)
    (hw0 : isLeftRoofVertex Q W
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerMapOfArrows_fc Q sqL sqR h0).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
    (hw1 : isLeftRoofVertex Q W
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pushoutCornerMapOfArrows_fc Q sqL sqR h0).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) :
    (Δ[1] : SSet.{u}) ⟶ overSliceRightRoof Q W x :=
  let cMap := pushoutCornerMapOfArrows_fc Q sqL sqR h0
  have hRange : SSet.Subcomplex.range cMap ≤
      fullSubcomplexOnVertices
        (functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory _ _)).obj
        (isLeftRoofVertex Q W) := by
    intro U s ⟨t, ht⟩
    rw [← ht]
    intro j
    have hj_nat : ((ihom PushoutCornerShape.{u}).obj Q.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop j).op (cMap.app U t) =
        cMap.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op t) :=
      (NatTrans.naturality_apply cMap (SimplexCategory.const ⦋0⦌ U.unop j).op t).symm
    change isLeftRoofVertex Q W _
    erw [hj_nat]
    let v := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op t
    have hv : v = (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ∨
        v = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      have hval : (SSet.stdSimplex.objEquiv v).toOrderHom 0 = 0 ∨
          (SSet.stdSimplex.objEquiv v).toOrderHom 0 = 1 := by
        match h : (SSet.stdSimplex.objEquiv v).toOrderHom 0 with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
      rcases hval with h0' | h1'
      · left
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
        exact h0'
      · right
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
        exact h1'
    change isLeftRoofVertex Q W (cMap.app (op ⦋0⦌) v)
    rcases hv with hv0 | hv1
    · rw [hv0]; exact hw0
    · rw [hv1]; exact hw1
  let lrMap : (Δ[1] : SSet.{u}) ⟶ (leftRoofQCat Q W).obj :=
    SSet.Subcomplex.lift cMap hRange
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) lrMap (by
    rw [hR1.symm]
    change sqR ≫ internalHomEdgeEval₁ Q.obj =
      lrMap ≫ ((leftRoofQCatIncl Q W).hom ≫
        internalHomPrecomp pushoutCornerRightInclusion.{u} Q.obj) ≫ internalHomEdgeEval₁ Q.obj
    rw [← Category.assoc lrMap, ← Category.assoc lrMap]
    erw [SSet.Subcomplex.lift_ι]
    rw [pushoutCornerMapOfArrows_fc_right])

private lemma overSliceRightRoofEdgeOfArrows_fc_leftEval (Q : SSet.QCat.{u})
    (W : EdgeMarking Q.obj) (x : Q.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj)
    (hR1 : sqR ≫ internalHomEdgeEval₁ Q.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex Q.obj x)
    (hw0 hw1) :
    overSliceRightRoofEdgeOfArrows_fc Q W x sqL sqR h0 hR1 hw0 hw1 ≫
      overSliceRightRoofLeftEval Q W x = sqL ≫ internalHomEdgeEval₁ Q.obj := by
  unfold overSliceRightRoofEdgeOfArrows_fc overSliceRightRoofLeftEval leftRoofEvalLeft
  dsimp only
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [← Category.assoc, ← Category.assoc]
  erw [SSet.Subcomplex.lift_ι]
  rw [pushoutCornerMapOfArrows_fc_left]

private lemma overSliceRightRoofEdgeOfArrows_fc_toEdgeTargetFiber (Q : SSet.QCat.{u})
    (W : EdgeMarking Q.obj) (x : Q.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h0 : sqL ≫ internalHomEdgeEval₀ Q.obj = sqR ≫ internalHomEdgeEval₀ Q.obj)
    (hR1 : sqR ≫ internalHomEdgeEval₁ Q.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex Q.obj x)
    (hw0 hw1) :
    overSliceRightRoofEdgeOfArrows_fc Q W x sqL sqR h0 hR1 hw0 hw1 ≫
      overSliceRightRoofToEdgeTargetFiber Q W x =
      pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) sqR hR1.symm := by
  apply pullback.hom_ext
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  · unfold overSliceRightRoofEdgeOfArrows_fc overSliceRightRoofToEdgeTargetFiber leftRoofToArrow
    dsimp only
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
    erw [pullback.lift_snd (f := endpointVertex Q.obj x) (g := leftRoofEvalRight Q W)]
    rw [pullback.lift_snd]
    erw [← Category.assoc, SSet.Subcomplex.lift_ι]
    exact pushoutCornerMapOfArrows_fc_right Q sqL sqR h0

/-- Helper: verify `isLeftRoofVertex Q W v` from an equality of its left arrow with `arrowVertexOfEdge e`. -/
private lemma isLeftRoofVertex_of_left_edge_fc (Q : SSet.QCat.{u}) (W : EdgeMarking Q.obj)
    (v : ((ihom PushoutCornerShape.{u}).obj Q.obj) _⦋0⦌)
    (e : Q.obj _⦋1⦌)
    (hLeft : (internalHomPrecomp pushoutCornerLeftInclusion.{u} Q.obj).app (op ⦋0⦌) v =
      arrowVertexOfEdge e)
    (he : W.marked e) :
    isLeftRoofVertex Q W v := by
  have hEq : (internalHomVertexMap PushoutCornerShape.{u} Q.obj v).app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = e := by
    have h1 : (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj (arrowVertexOfEdge e)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e := by
      dsimp only [arrowVertexOfEdge, internalHomVertexMap]
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv e
    rw [← hLeft] at h1
    exact h1
  change W.marked ((internalHomVertexMap PushoutCornerShape.{u} Q.obj v).app (op ⦋1⦌)
    (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
  rw [hEq]
  exact he

/-- Dual of `directDG_underSliceTargetPullback_exists_roofEdge_to_image`: for any vertex `z` of the
over-slice source pullback `A ×_L L_{/ell x}`, there exist `u ∈ A_{/x}`, a generating weak
equivalence `w : P ⟶ Y` in `DirectDGSimplicialCategory`, and a 1-simplex `σ` from
`edgeTargetFiberToSourcePullback u` to `z` projecting to `nerve(w)` in `A` and to an equivalence
edge in `L_{/ell x}`. -/
theorem directDG_overSliceSourcePullback_exists_roofEdge_from_image
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (z : (pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) _⦋0⦌) :
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory
        (edgeTargetFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      have : SSet.InnerFibration
          (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
        (edgeTargetFiberSource_qcatIsofibration directDGEquivalenceForcingQCat
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)).innerFibration
      SSet.quasicategory_of_innerFibration
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    ∃ (u : (edgeTargetFiber directDGHomotopyCoherentNerveQCat.obj x) _⦋0⦌)
      (P Y : DirectDGSimplicialCategory) (w : P ⟶ Y)
      (σ : (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) _⦋1⦌),
      DirectDGGeneratedWeakEquivalence w ∧
      (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).δ (1 : Fin 2) σ =
        (edgeTargetFiberToSourcePullback directDGCoherentNerveToLocalizedQCatMap.hom x).app
          (op ⦋0⦌) u ∧
      (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).δ (0 : Fin 2) σ = z ∧
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).app (op ⦋1⦌) σ =
        ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge ∧
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).app (op ⦋1⦌) σ)) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have : RightFibration (edgeTargetFiberSource L.obj xL) :=
    edgeTargetFiberSource_rightFibration L.obj xL
  have : SSet.InnerFibration (edgeTargetFiberSource L.obj xL) :=
    (edgeTargetFiberSource_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (edgeTargetFiber L.obj xL) :=
    SSet.quasicategory_of_innerFibration (edgeTargetFiberSource L.obj xL)
  let yA : A.obj _⦋0⦌ := (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z
  let zL : (edgeTargetFiber L.obj xL) _⦋0⦌ :=
    (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z
  let eVert : ((ihom (Δ[1] : SSet.{1})).obj L.obj) _⦋0⦌ :=
    (edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌) zL
  let eL : L.obj _⦋1⦌ := SSet.yonedaEquiv
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm eVert))
  have heVert : arrowVertexOfEdge eL = eVert := by
    simp only [arrowVertexOfEdge, eL, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have heL_tgt : L.obj.δ (0 : Fin 2) eL = xL := by
    rw [← internalHomEdgeEval₁_arrowVertexOfEdge_fc, heVert]
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := endpointVertex L.obj xL) (g := internalHomEdgeEval₁ L.obj))) zL
    change (pullback.snd (endpointVertex L.obj xL) (internalHomEdgeEval₁ L.obj) ≫
      internalHomEdgeEval₁ L.obj).app (op ⦋0⦌) zL = xL
    rw [← hcond]
    simp [endpointVertex, SSet.const_app]
  have heL_src : L.obj.δ (1 : Fin 2) eL = ell.hom.app (op ⦋0⦌) yA := by
    rw [← internalHomEdgeEval₀_arrowVertexOfEdge_fc, heVert]
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := ell.hom) (g := edgeTargetFiberSource L.obj xL))) z
    exact hcond.symm
  obtain ⟨X, hX_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject x)
  obtain ⟨Y, hY_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject yA)
  have hX : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = x :=
    congrArg (fun o ↦ o.as.as) hX_ho
  have hY : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm Y) = yA :=
    congrArg (fun o ↦ o.as.as) hY_ho
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X))) :=
    SSet.Edge.mk eL (by rw [heL_src, hY]) (by rw [heL_tgt, hX])
  obtain ⟨P, w, f, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_rightRoof_ordinary (X := Y) (Y := X) (edgeHomotopyClass eEdge)
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let w_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ef := ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).map
    ell.hom
  let ew := ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).map
    ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csTop : SSet.Edge.CompStruct ef (SSet.Edge.id _) ef := SSet.Edge.CompStruct.compId ef
  let csBot : SSet.Edge.CompStruct ew eEdge ef := compStructOfHomotopyCompEq ew eEdge ef hroof
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hsqL_ev1 : sqL ≫ internalHomEdgeEval₁ L.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex L.obj xL := by
    apply SSet.yonedaEquiv.injective
    dsimp only [internalHomEdgeEval₁, stdSimplex1Vertex1]
    rw [SSet.yonedaEquiv_comp, arrowSquareMap_eval1, csTop.d₀]
    change (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)))).edge = _
    rw [hX, ← edge_id_yonedaEquiv_fc, Equiv.apply_symm_apply]
  let sqL_fib : (Δ[1] : SSet.{1}) ⟶ edgeTargetFiber L.obj xL :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) sqL hsqL_ev1.symm
  have hsqL_ev0 : sqL_fib ≫ edgeTargetFiberSource L.obj xL =
      SSet.yonedaEquiv.symm w_A ≫ ell.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv ((sqL_fib ≫ edgeTargetFiberToHom L.obj xL) ≫
        internalHomEdgeEval₀ L.obj) = _
    have hsnd : sqL_fib ≫ edgeTargetFiberToHom L.obj xL = sqL := pullback.lift_snd _ _ _
    rw [hsnd]
    dsimp only [internalHomEdgeEval₀, stdSimplex1Vertex0]
    rw [SSet.yonedaEquiv_comp, arrowSquareMap_eval0, csBot.d₂,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ pullback ell.hom (edgeTargetFiberSource L.obj xL) :=
    pullback.lift (SSet.yonedaEquiv.symm w_A) sqL_fib hsqL_ev0.symm
  let σ := SSet.yonedaEquiv σ_map
  have hf_tgt : A.obj.δ (0 : Fin 2) f_A = x := by
    rw [← hX]
    exact ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
  let u : (edgeTargetFiber A.obj x) _⦋0⦌ := edgeTargetFiberVertexOfEdge_fc f_A hf_tgt
  have hσ_fst : (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌) σ = w_A := by
    change (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌)
        (SSet.yonedaEquiv σ_map) = w_A
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hσ_snd : (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌) σ =
      SSet.yonedaEquiv sqL_fib := by
    change (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌)
        (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hσ_d0 : (pullback ell.hom (edgeTargetFiberSource L.obj xL)).δ (0 : Fin 2) σ = z := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq,
      Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      have hw_tgt : A.obj.δ (0 : Fin 2) w_A = yA := by
        rw [← hY]
        exact ((CategoryTheory.nerve.edgeMk w).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
      exact hw_tgt
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · rw [Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact heVert
  have hσ_d1 : (pullback ell.hom (edgeTargetFiberSource L.obj xL)).δ (1 : Fin 2) σ =
      (edgeTargetFiberToSourcePullback ell.hom x).app (op ⦋0⦌) u := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq,
      Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      change A.obj.δ (1 : Fin 2) w_A =
        ((edgeTargetFiberToSourcePullback ell.hom x ≫
          pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌)) u
      rw [edgeTargetFiberToSourcePullback, pullback.lift_fst]
      change A.obj.δ (1 : Fin 2) w_A =
        (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) ((edgeTargetFiberToHom A.obj x).app (op ⦋0⦌) u)
      rw [edgeTargetFiberToHom_vertexOfEdge_fc, internalHomEdgeEval₀_arrowVertexOfEdge_fc]
      have hw_src : A.obj.δ (1 : Fin 2) w_A =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm P) :=
        ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
      have hf_src : A.obj.δ (1 : Fin 2) f_A =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm P) :=
        ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
      exact hw_src.trans hf_src.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · rw [Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csTop.d₂,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hfib_hom : (edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌)
            ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌)
              ((edgeTargetFiberToSourcePullback ell.hom x).app (op ⦋0⦌) u)) =
            ((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
          change ((edgeTargetFiberToSourcePullback ell.hom x ≫
              pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)) ≫
              edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌) u = _
          rw [edgeTargetFiberToSourcePullback, pullback.lift_snd]
          change (edgeTargetFiberMap ell.hom x ≫ edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌) u = _
          dsimp only [edgeTargetFiberMap, edgeTargetFiberToHom]
          rw [pullback.lift_snd]
          change ((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌)
            ((edgeTargetFiberToHom A.obj x).app (op ⦋0⦌) u) = _
          rw [edgeTargetFiberToHom_vertexOfEdge_fc]
        erw [hfib_hom]
        apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm.injective
        apply MonoidalClosed.uncurry'_injective
        apply SSet.yonedaEquiv.injective
        dsimp only [arrowVertexOfEdge]
        have hnat : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm
            (((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌)
              ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj A.obj))
                (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A)))) =
            MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
          apply (SSet.unitHomEquiv _).injective
          rw [Equiv.apply_symm_apply]
          have hcomp : ∀ {X Y : SSet.{1}} (f : X ⟶ Y) (g : 𝟙_ SSet.{1} ⟶ X),
              SSet.unitHomEquiv Y (g ≫ f) = f.app (op ⦋0⦌) (SSet.unitHomEquiv X g) := fun _ _ ↦ rfl
          rw [hcomp]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply, hnat]
        have hunc_nat : MonoidalClosed.uncurry'
            (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
              (ihom (Δ[1] : SSet.{1})).map ell.hom) =
            SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
          simp only [MonoidalClosed.uncurry', MonoidalClosed.curry',
            MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
            Category.assoc, Iso.inv_hom_id_assoc]
        rw [hunc_nat, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
  have hσ_snd_eq : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌) σ)) := by
    have hw_sat : (saturatedEdgeMarking ell).marked w_A := by
      have hgen : GeneratedWeakEquivalence
          (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom
            (CategoryTheory.ComposableArrows.mk₁ w))) := hw
      exact (saturatedEdgeMarking_iff_factorization_fc ell w_A).2
        ((saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w_A
          (CategoryTheory.ComposableArrows.mk₁ w) rfl).2 hgen)
    have hew_eq : EdgeIsEquivalence ew := by
      exact edgeIsEquivalence_of_edge_eq_fc hw_sat rfl
    have hproj : ((SSet.Edge.mk' ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app
        (op ⦋1⦌) σ)).map (edgeTargetFiberSource L.obj xL)).edge = ew.edge := by
      rw [hσ_snd]
      change (edgeTargetFiberSource L.obj xL).app (op ⦋1⦌) (SSet.yonedaEquiv sqL_fib) = ew.edge
      rw [← SSet.yonedaEquiv_comp, hsqL_ev0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hbase_eq : EdgeIsEquivalence
        ((SSet.Edge.mk' ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌) σ)).map
          (edgeTargetFiberSource L.obj xL)) :=
      edgeIsEquivalence_of_edge_eq_fc hew_eq hproj.symm
    exact RightFibration.edgeIsEquivalence_of_map (edgeTargetFiberSource L.obj xL) _ hbase_eq
  exact ⟨u, P, Y, w, σ, hw, hσ_d1, hσ_d0, hσ_fst, hσ_snd_eq⟩

/-- **Unconditional `hEssSurj` for Group 2** (`overSliceRightRoofToLeftPullback` for `directDG`):
every vertex of `overSliceRightRoofPullback ell x` is isomorphic in `ho` to the image of a vertex
of `overSliceRightRoof A W_sat x`. -/
theorem directDG_overSliceRightRoof_hEssSurj
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (z : (overSliceRightRoofPullback directDGCoherentNerveToLocalizedQCatMap x) _⦋0⦌) :
    let A := directDGHomotopyCoherentNerveQCat
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let W_sat := saturatedEdgeMarking ell
    ∃ u : (overSliceRightRoof A W_sat x) _⦋0⦌,
      Nonempty ((SSet.hoFunctor.map
        (overSliceRightRoofToLeftPullback ell W_sat
          (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk u) ≅
        SSet.Truncated.HomotopyCategory.mk z) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W_sat := saturatedEdgeMarking ell
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : RightFibration (edgeTargetFiberSource L.obj xL) :=
    edgeTargetFiberSource_rightFibration L.obj xL
  have _ : SSet.InnerFibration (edgeTargetFiberSource L.obj xL) :=
    (edgeTargetFiberSource_qcatIsofibration L xL).innerFibration
  have _ : SSet.Quasicategory (edgeTargetFiber L.obj xL) :=
    SSet.quasicategory_of_innerFibration
      (edgeTargetFiberSource L.obj xL)
  have _ : SSet.InnerFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) :=
    (overSliceRightRoofLeftEval_qcatIsofibration L xL).innerFibration
  have _ : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) xL) :=
    SSet.quasicategory_of_innerFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)
  have _ : SSet.InnerFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) :=
    (qcatIsofibration_pullback_fst ell.hom (edgeTargetFiberSource L.obj xL)
      (edgeTargetFiberSource_qcatIsofibration L xL)).innerFibration
  have _ : SSet.Quasicategory (pullback ell.hom (edgeTargetFiberSource L.obj xL)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL))
  have _ : SSet.InnerFibration
      (pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)) :=
    (qcatIsofibration_pullback_fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)
      (overSliceRightRoofLeftEval_qcatIsofibration L xL)).innerFibration
  have _ : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL))
  let f := overSliceSourcePullbackToRightRoofPullback ell x
  have hfEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk f :
        (⟨pullback ell.hom (edgeTargetFiberSource L.obj xL), inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨overSliceRightRoofPullback ell x, inferInstance⟩) :=
    overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x
  have _ : (SSet.hoFunctor.map f).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hfEq
  let zObj : SSet.hoFunctor.obj (overSliceRightRoofPullback ell x) :=
    SSet.Truncated.HomotopyCategory.mk z
  let z₀Obj := (SSet.hoFunctor.map f).toFunctor.objPreimage zObj
  let z₀ : (pullback ell.hom (edgeTargetFiberSource L.obj xL)) _⦋0⦌ := z₀Obj.as.as
  have hIsoZ : SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) ≅ zObj :=
    (SSet.hoFunctor.map f).toFunctor.objObjPreimageIso zObj
  obtain ⟨u₀, P, Y, w, σ, hwGen, hσ1, hσ0, hσFst, hσSndEq⟩ :=
    directDG_overSliceSourcePullback_exists_roofEdge_from_image x z₀
  let yA : A.obj _⦋0⦌ := (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z₀
  let w_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hwA_sat : W_sat.marked w_A := by
    have hgen : GeneratedWeakEquivalence
        (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom
          (CategoryTheory.ComposableArrows.mk₁ w))) := hwGen
    exact (saturatedEdgeMarking_iff_factorization_fc ell w_A).2
      ((saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w_A
        (CategoryTheory.ComposableArrows.mk₁ w) rfl).2 hgen)
  have hwA_d0 : A.obj.δ (0 : Fin 2) w_A = yA := by
    dsimp only [w_A]
    rw [← hσFst, ← SSet.δ_naturality_apply, hσ0]
  have hwA_d1 : A.obj.δ (1 : Fin 2) w_A = (edgeTargetFiberSource A.obj x).app (op ⦋0⦌) u₀ := by
    dsimp only [w_A]
    rw [← hσFst, ← SSet.δ_naturality_apply, hσ1]
    change (edgeTargetFiberToSourcePullback ell.hom x ≫
      pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) u₀ = _
    rw [edgeTargetFiberToSourcePullback, pullback.lift_fst]
  -- Construct the vertex `u ∈ overSliceRightRoof A W_sat x` representing `(yA ←w_A P →g x)`.
  let gVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (edgeTargetFiberToHom A.obj x).app (op ⦋0⦌) u₀
  let wVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ := arrowVertexOfEdge w_A
  have hwg_ev0 : SSet.yonedaEquiv.symm wVert ≫ internalHomEdgeEval₀ A.obj =
      SSet.yonedaEquiv.symm gVert ≫ internalHomEdgeEval₀ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, internalHomEdgeEval₀_arrowVertexOfEdge_fc]
    exact hwA_d1
  let uC_map : (Δ[0] : SSet.{1}) ⟶ (ihom PushoutCornerShape.{1}).obj A.obj :=
    pushoutCornerMapOfArrows_fc A (SSet.yonedaEquiv.symm wVert) (SSet.yonedaEquiv.symm gVert) hwg_ev0
  have huC_range : SSet.Subcomplex.range uC_map ≤
      fullSubcomplexOnVertices
        (functorQCat PushoutCornerShape.{1} A (canonicalFunctorQuasicategory _ _)).obj
        (isLeftRoofVertex A W_sat) := by
    intro U s ⟨t, ht⟩
    rw [← ht]
    intro j
    have hj : ((ihom PushoutCornerShape.{1}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop j).op (uC_map.app U t) =
        uC_map.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      rw [← NatTrans.naturality_apply]
      congr 1
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; fin_cases i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change isLeftRoofVertex A W_sat _
    erw [hj]
    refine isLeftRoofVertex_of_left_edge_fc A W_sat _ w_A ?_ hwA_sat
    change SSet.yonedaEquiv (uC_map ≫ internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj) = _
    rw [pushoutCornerMapOfArrows_fc_left, Equiv.apply_symm_apply]
  let uLR_map : (Δ[0] : SSet.{1}) ⟶ (leftRoofQCat A W_sat).obj :=
    SSet.Subcomplex.lift uC_map huC_range
  have huLR_ev1 : endpointVertex A.obj x =
      uLR_map ≫ (leftRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₁ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_endpointVertex_fc]
    unfold leftRoofToArrow
    change x = SSet.yonedaEquiv ((uLR_map ≫ (leftRoofQCatIncl A W_sat).hom) ≫
      internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj ≫ internalHomEdgeEval₁ A.obj)
    erw [SSet.Subcomplex.lift_ι]
    rw [← Category.assoc, pushoutCornerMapOfArrows_fc_right, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex A.obj x)
        (g := internalHomEdgeEval₁ A.obj)) (op ⦋0⦌)) u₀
    have h1 : (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
        endpointVertex A.obj x).app (op ⦋0⦌) u₀ = x := by
      simp [endpointVertex, SSet.const_app]
    exact h1.symm.trans hcond
  let u_map : (Δ[0] : SSet.{1}) ⟶ overSliceRightRoof A W_sat x :=
    pullback.lift (𝟙 (Δ[0] : SSet.{1})) uLR_map (by rw [Category.id_comp]; exact huLR_ev1)
  let u : (overSliceRightRoof A W_sat x) _⦋0⦌ := SSet.yonedaEquiv u_map
  -- Construct an equivalence edge `η_pb : φ(u) ⟶ f(z₀)` in `overSliceRightRoofPullback ell x`
  -- over `id_{yA}`.
  let σL : (edgeTargetFiber L.obj xL) _⦋1⦌ :=
    (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋1⦌) σ
  let sqR : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    SSet.yonedaEquiv.symm σL ≫ edgeTargetFiberToHom L.obj xL
  let w_L : L.obj _⦋1⦌ := ell.hom.app (op ⦋1⦌) w_A
  let ew_L : SSet.Edge (ell.hom.app (op ⦋0⦌) ((edgeTargetFiberSource A.obj x).app (op ⦋0⦌) u₀))
      (ell.hom.app (op ⦋0⦌) yA) :=
    SSet.Edge.mk w_L (by rw [← SSet.δ_naturality_apply, hwA_d1])
      (by rw [← SSet.δ_naturality_apply, hwA_d0])
  let csWId : ew_L.CompStruct (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)) ew_L :=
    SSet.Edge.CompStruct.compId ew_L
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowSquareMap csWId.simplex csWId.simplex rfl
  have hsq_ev0 : sqL ≫ internalHomEdgeEval₀ L.obj = sqR ≫ internalHomEdgeEval₀ L.obj := by
    apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv (sqL ≫ internalHomEdgeEval₀ L.obj) = w_L := by
      rw [SSet.yonedaEquiv_comp]
      exact (arrowSquareMap_eval0 _ _ _).trans csWId.d₂
    have hR : SSet.yonedaEquiv (sqR ≫ internalHomEdgeEval₀ L.obj) =
        (edgeTargetFiberSource L.obj xL).app (op ⦋1⦌) σL := by
      dsimp only [sqR]
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [hL, hR]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := ell.hom)
        (g := edgeTargetFiberSource L.obj xL)) (op ⦋1⦌)) σ
    exact (congrArg (ell.hom.app (op ⦋1⦌)) hσFst.symm).trans hcond
  have hsqR_ev1 : sqR ≫ internalHomEdgeEval₁ L.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex L.obj xL := by
    dsimp only [sqR, edgeTargetFiberToHom]
    rw [Category.assoc, ← pullback.condition]
    rw [← Category.assoc]
    congr 1
    apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  have hwL0 : isLeftRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerMapOfArrows_fc L sqL sqR hsq_ev0).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isLeftRoofVertex_of_left_edge_fc L (equivEdgeMarking L.obj) _ w_L ?_
      ((saturatedEdgeMarking_iff_equiv_fc ell w_A).1 hwA_sat)
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerMapOfArrows_fc L sqL sqR hsq_ev0 ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pushoutCornerMapOfArrows_fc_left]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqL) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csWId.d₂]
    rfl
  have hwL1 : isLeftRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pushoutCornerMapOfArrows_fc L sqL sqR hsq_ev0).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isLeftRoofVertex_of_left_edge_fc L (equivEdgeMarking L.obj) _
      (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge ?_
      ((equivEdgeMarking L.obj).id_marked _)
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pushoutCornerMapOfArrows_fc L sqL sqR hsq_ev0 ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pushoutCornerMapOfArrows_fc_left]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqL) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csWId.d₀]
  let η_roof_map : (Δ[1] : SSet.{1}) ⟶ overSliceRightRoof L (equivEdgeMarking L.obj) xL :=
    overSliceRightRoofEdgeOfArrows_fc L (equivEdgeMarking L.obj) xL sqL sqR hsq_ev0 hsqR_ev1
      hwL0 hwL1
  have hη_leftEval : η_roof_map ≫ overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL =
      SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge ≫ ell.hom := by
    rw [overSliceRightRoofEdgeOfArrows_fc_leftEval]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (internalHomEdgeEval₁ L.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = _
    erw [arrowSquareMap_eval1, csWId.d₀]
    exact (congrArg SSet.Edge.edge (SSet.Edge.map_id yA ell.hom)).symm
  let η_pb_map : (Δ[1] : SSet.{1}) ⟶ overSliceRightRoofPullback ell x :=
    pullback.lift (SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge) η_roof_map hη_leftEval.symm
  let η_pb : (overSliceRightRoofPullback ell x) _⦋1⦌ := SSet.yonedaEquiv η_pb_map
  have hproj_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL) :
        (⟨overSliceRightRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeTargetFiber L.obj xL, inferInstance⟩) := by
    have hSec := edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence L xL
    have hComp : (ObjectProperty.homMk
          (edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL) :
          (⟨edgeTargetFiber L.obj xL, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨overSliceRightRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩) ≫
        ObjectProperty.homMk (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL) =
        𝟙 _ := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact edgeTargetFiberToOverSliceRightRoof_comp_proj L (equivEdgeMarking L.obj) xL
    have hId : IsBicategoricalEquivalence
        (𝟙 (⟨edgeTargetFiber L.obj xL, inferInstance⟩ : SSet.QCat.{1})) :=
      isBicategoricalEquivalence_of_qcatIso (Iso.refl _)
    rw [← hComp] at hId
    exact IsBicategoricalEquivalence.of_comp_left hSec hId
  have hη_roof_eq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)) := by
    have hImg : ((SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)).map
        (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)).edge = σL := by
      change (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL).app (op ⦋1⦌)
        (SSet.yonedaEquiv η_roof_map) = σL
      rw [← SSet.yonedaEquiv_comp, overSliceRightRoofEdgeOfArrows_fc_toEdgeTargetFiber]
      have hsqR_fib : pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) sqR
          hsqR_ev1.symm = SSet.yonedaEquiv.symm σL := by
        apply pullback.hom_ext
        · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
        · simp [sqR, edgeTargetFiberToHom]
      rw [hsqR_fib, Equiv.apply_symm_apply]
    have hMapEq : EdgeIsEquivalence
        ((SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)).map
          (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)) :=
      edgeIsEquivalence_of_edge_eq_fc hσSndEq hImg.symm
    have _ : (SSet.hoFunctor.map
        (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence hproj_eq
    have hIsoMap : IsIso ((SSet.hoFunctor.map
        (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)))) := by
      have hEq : (SSet.hoFunctor.map
          (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)).toFunctor.map
          (edgeHomotopyClass (SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map))) =
          edgeHomotopyClass ((SSet.Edge.mk' (SSet.yonedaEquiv η_roof_map)).map
            (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)) := rfl
      rw [hEq]
      exact hMapEq
    exact isIso_of_reflects_iso _
      (SSet.hoFunctor.map (overSliceRightRoofToEdgeTargetFiber L (equivEdgeMarking L.obj) xL)).toFunctor
  have hη_pb_eq : EdgeIsEquivalence (SSet.Edge.mk' η_pb) := by
    have _ : SSet.InnerFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) :=
      (overSliceRightRoofLeftEval_qcatIsofibration L xL).innerFibration
    refine pullback_vertical_edge_isEquivalence ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) η_pb yA ?_ ?_
    · change (pullback.fst ell.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv η_pb_map) = _
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rfl
    · have hsnd : ((SSet.Edge.mk' η_pb).map
          (pullback.snd ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL))).edge =
          SSet.yonedaEquiv η_roof_map := by
        change (pullback.snd ell.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv η_pb_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      exact edgeIsEquivalence_of_edge_eq_fc hη_roof_eq hsnd.symm
  -- Identify `δ 0 η_pb = f(z₀)` and `δ 1 η_pb = φ(u)`.
  have hη_d0 : (overSliceRightRoofPullback ell x).δ (0 : Fin 2) η_pb = f.app (op ⦋0⦌) z₀ := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rw [(SSet.Edge.id yA).tgt_eq]
      change yA = (f ≫ pullback.fst ell.hom _).app (op ⦋0⦌) z₀
      simp [f, overSliceSourcePullbackToRightRoofPullback, yA]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
          dsimp only [leftRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pushoutCornerShape_isPushout.{1}.op).flip).hom_ext
        · change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj = _
          have hL : η_roof_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj = sqL := by
            unfold η_roof_map overSliceRightRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pushoutCornerMapOfArrows_fc_left L sqL sqR hsq_ev0
          rw [hL]
          have hf_symm : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) z₀) =
              SSet.yonedaEquiv.symm z₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hR_comp : f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj =
              pullback.snd ell.hom (edgeTargetFiberSource L.obj xL) ≫
                edgeTargetFiberToHom L.obj xL ≫
                internalHomPrecomp (pushoutCornerLeftInclusion.{1} ≫
                  pushoutCornerRightRetract.{1}) L.obj := by
            dsimp only [f, overSliceSourcePullbackToRightRoofPullback,
              edgeTargetFiberToOverSliceRightRoof]
            rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc,
              Category.assoc (edgeTargetFiberToHom L.obj xL),
              ← Category.assoc (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom,
              show (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
                (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                internalHomPrecomp pushoutCornerRightRetract.{1} L.obj from
                congrArg (·.hom) (arrowToLeftRoof_comp_incl L _),
              internalHomPrecomp_comp]
          rw [hf_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt, csWId.d₀,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change arrowVertexOfEdge (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge = _
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
          apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm.injective
          apply MonoidalClosed.uncurry'_injective
          apply SSet.yonedaEquiv.injective
          dsimp only [arrowVertexOfEdge]
          rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
          have hL_eq : pushoutCornerLeftInclusion.{1} ≫ pushoutCornerRightRetract.{1} =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
                SSet.stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hL_eq]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
              ((edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋1⦌)
              ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
                SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          have hconst : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
              SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
              (SSet.Edge.id stdSimplex1Vertex0).edge := by
            apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hconst]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj _).app (op ⦋1⦌)
              ((Δ[1] : SSet.{1}).map (SimplexCategory.σ (0 : Fin 1)).op stdSimplex1Vertex0)
          rw [NatTrans.naturality_apply]
          have hsrc : (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
              ((edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋0⦌)
              stdSimplex1Vertex0 = ell.hom.app (op ⦋0⦌) yA := by
            rw [← internalHomEvaluationAtVertex_app_vertex]
            have hc := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := ell.hom)
                (g := edgeTargetFiberSource L.obj xL)) (op ⦋0⦌)) z₀
            exact hc.symm
          rw [hsrc]
          rfl
        · change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj = _
          have hR : η_roof_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj = sqR := by
            unfold η_roof_map overSliceRightRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pushoutCornerMapOfArrows_fc_right L sqL sqR hsq_ev0
          rw [hR]
          have hf_symm : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) z₀) =
              SSet.yonedaEquiv.symm z₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hR_comp : f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj =
              pullback.snd ell.hom (edgeTargetFiberSource L.obj xL) ≫
                edgeTargetFiberToHom L.obj xL := by
            dsimp only [f, overSliceSourcePullbackToRightRoofPullback,
              edgeTargetFiberToOverSliceRightRoof]
            rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc]
            have h1 : (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
                (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj = 𝟙 _ :=
              congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow L _)
            rw [Category.assoc (edgeTargetFiberToHom L.obj xL), h1]
            erw [Category.comp_id]
          rw [hf_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, ← SSet.δ_naturality_apply]
          have hσL0 : (edgeTargetFiber L.obj xL).δ (0 : Fin 2) σL =
              (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) z₀ := by
            dsimp only [σL]; rw [← SSet.δ_naturality_apply, hσ0]
          rw [hσL0, Equiv.apply_symm_apply]
          rfl
  have hη_d1 : (overSliceRightRoofPullback ell x).δ (1 : Fin 2) η_pb =
      (overSliceRightRoofToLeftPullback ell W_sat
        (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u := by
    rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_fc, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rw [(SSet.Edge.id yA).src_eq]
      change yA = (overSliceRightRoofToLeftPullback ell W_sat
        (saturatedEdgeMarking_inverts ell) x ≫ pullback.fst ell.hom _).app (op ⦋0⦌) u
      unfold overSliceRightRoofToLeftPullback
      rw [pullback.lift_fst]
      change yA = SSet.yonedaEquiv (u_map ≫ overSliceRightRoofLeftEval A W_sat x)
      unfold u_map overSliceRightRoofLeftEval leftRoofEvalLeft
      rw [← Category.assoc]; erw [pullback.lift_snd]
      rw [← Category.assoc, ← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
      rw [pushoutCornerMapOfArrows_fc_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ((internalHomEdgeEval₁_arrowVertexOfEdge_fc w_A).trans hwA_d0).symm
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
          dsimp only [leftRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pushoutCornerShape_isPushout.{1}.op).flip).hom_ext
        · change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj = _
          have hL : η_roof_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj = sqL := by
            unfold η_roof_map overSliceRightRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pushoutCornerMapOfArrows_fc_left L sqL sqR hsq_ev0
          rw [hL]
          have hu_symm : SSet.yonedaEquiv.symm ((overSliceRightRoofToLeftPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u) =
              u_map ≫ overSliceRightRoofToLeftPullback ell W_sat
                (saturatedEdgeMarking_inverts ell) x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have hR_comp : u_map ≫ overSliceRightRoofToLeftPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{1} L.obj =
              SSet.yonedaEquiv.symm wVert ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            unfold overSliceRightRoofToLeftPullback overSliceRightRoofMap u_map
            rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc]
            erw [pullback.lift_snd_assoc]
            rw [← Category.assoc (leftRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell))]
            rw [
              show leftRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (leftRoofQCatIncl A W_sat).hom ≫ (ihom PushoutCornerShape.{1}).map ell.hom from
                SSet.Subcomplex.lift_ι _ _,
              Category.assoc (leftRoofQCatIncl A W_sat).hom]
            erw [(MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).naturality ell.hom]
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            rw [← Category.assoc]
            erw [pushoutCornerMapOfArrows_fc_left]
          rw [hu_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src, csWId.d₂,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm.injective
          apply MonoidalClosed.uncurry'_injective
          apply SSet.yonedaEquiv.injective
          dsimp only [arrowVertexOfEdge, wVert]
          have hnat : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm
              (((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌)
                ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj A.obj))
                  (MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A)))) =
              MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A) ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            apply (SSet.unitHomEquiv _).injective
            rw [Equiv.apply_symm_apply]
            have hcomp : ∀ {X Y : SSet.{1}} (f : X ⟶ Y) (g : 𝟙_ SSet.{1} ⟶ X),
                SSet.unitHomEquiv Y (g ≫ f) = f.app (op ⦋0⦌) (SSet.unitHomEquiv X g) := fun _ _ ↦ rfl
            rw [hcomp]
          rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply, hnat]
          have hunc_nat : MonoidalClosed.uncurry'
              (MonoidalClosed.curry' (SSet.yonedaEquiv.symm w_A) ≫
                (ihom (Δ[1] : SSet.{1})).map ell.hom) =
              SSet.yonedaEquiv.symm w_A ≫ ell.hom := by
            simp only [MonoidalClosed.uncurry', MonoidalClosed.curry',
              MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
              Category.assoc, Iso.inv_hom_id_assoc]
          rw [hunc_nat, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
        · change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof_map ≫
              pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj = _
          have hR : η_roof_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl L _).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj = sqR := by
            unfold η_roof_map overSliceRightRoofEdgeOfArrows_fc
            dsimp only
            rw [← Category.assoc]; erw [pullback.lift_snd]
            rw [← Category.assoc]; erw [SSet.Subcomplex.lift_ι]
            exact pushoutCornerMapOfArrows_fc_right L sqL sqR hsq_ev0
          rw [hR]
          have hu_symm : SSet.yonedaEquiv.symm ((overSliceRightRoofToLeftPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u) =
              u_map ≫ overSliceRightRoofToLeftPullback ell W_sat
                (saturatedEdgeMarking_inverts ell) x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have hR_comp : u_map ≫ overSliceRightRoofToLeftPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
              (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{1} L.obj =
              SSet.yonedaEquiv.symm gVert ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom := by
            unfold overSliceRightRoofToLeftPullback overSliceRightRoofMap u_map
            rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, Category.assoc]
            erw [pullback.lift_snd_assoc]
            rw [← Category.assoc (leftRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell))]
            rw [
              show leftRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (leftRoofQCatIncl A W_sat).hom ≫ (ihom PushoutCornerShape.{1}).map ell.hom from
                SSet.Subcomplex.lift_ι _ _,
              Category.assoc (leftRoofQCatIncl A W_sat).hom]
            erw [(MonoidalClosed.pre pushoutCornerRightInclusion.{1}).naturality ell.hom]
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            rw [← Category.assoc]
            erw [pushoutCornerMapOfArrows_fc_right]
          rw [hu_symm]
          simp only [Category.assoc]
          erw [hR_comp]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_fc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, ← SSet.δ_naturality_apply]
          have hσL1 : (edgeTargetFiber L.obj xL).δ (1 : Fin 2) σL =
              (edgeTargetFiberMap ell.hom x).app (op ⦋0⦌) u₀ := by
            dsimp only [σL]; rw [← SSet.δ_naturality_apply, hσ1]
            change (edgeTargetFiberToSourcePullback ell.hom x ≫
              pullback.snd ell.hom (edgeTargetFiberSource L.obj xL)).app (op ⦋0⦌) u₀ = _
            rw [edgeTargetFiberToSourcePullback, pullback.lift_snd]
          rw [hσL1, Equiv.apply_symm_apply]
          change (edgeTargetFiberMap ell.hom x ≫ edgeTargetFiberToHom L.obj xL).app (op ⦋0⦌) u₀ = _
          dsimp only [edgeTargetFiberMap, edgeTargetFiberToHom]
          rw [pullback.lift_snd]
          rfl
  let eIso : SSet.Edge ((overSliceRightRoofToLeftPullback ell W_sat
      (saturatedEdgeMarking_inverts ell) x).app (op ⦋0⦌) u)
      (f.app (op ⦋0⦌) z₀) :=
    SSet.Edge.mk η_pb hη_d1 hη_d0
  have heIso_eq : EdgeIsEquivalence eIso := edgeIsEquivalence_of_edge_eq_fc hη_pb_eq rfl
  have _ : IsIso (edgeHomotopyClass eIso) := heIso_eq
  let isoUtoFZ₀ : (SSet.hoFunctor.map
        (overSliceRightRoofToLeftPullback ell W_sat
          (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk u) ≅
      SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) :=
    asIso (edgeHomotopyClass eIso)
  exact ⟨u, ⟨isoUtoFZ₀ ≪≫ hIsoZ⟩⟩

/-- **Unconditional `hOreLift` for Group 2** (`overSliceRightRoofLeftEval` for `directDG`):
every `W_sat`-marked edge `s : y' ⟶ y` in `A` targeting `overSliceRightRoofLeftEval(u)` lifts
to an edge `eLift` in `overSliceRightRoof A W_sat x` targeting `u` and projecting to `s`. -/
theorem directDG_overSliceRightRoof_hOreLift
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (u : (overSliceRightRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋0⦌)
    (s : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (hs_tgt : directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) s =
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋0⦌) u)
    (_hs_mark : (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked s) :
    let A := directDGHomotopyCoherentNerveQCat
    let W_sat := saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap
    ∃ eLift : (overSliceRightRoof A W_sat x) _⦋1⦌,
      (overSliceRightRoof A W_sat x).δ (0 : Fin 2) eLift = u ∧
      (overSliceRightRoofLeftEval A W_sat x).app (op ⦋1⦌) eLift = s := by
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W_sat := saturatedEdgeMarking ell
  have _ : SSet.Quasicategory A.obj := A.property
  let uLR : (leftRoofQCat A W_sat).obj _⦋0⦌ :=
    (pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W_sat)).app (op ⦋0⦌) u
  let uC : ((ihom PushoutCornerShape.{1}).obj A.obj) _⦋0⦌ :=
    (leftRoofQCatIncl A W_sat).hom.app (op ⦋0⦌) uLR
  let wVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj).app (op ⦋0⦌) uC
  let fVert : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj).app (op ⦋0⦌) uC
  let w_e : A.obj _⦋1⦌ := SSet.yonedaEquiv
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj A.obj)).symm wVert))
  let f_e : A.obj _⦋1⦌ := SSet.yonedaEquiv
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj A.obj)).symm fVert))
  have hwVert : arrowVertexOfEdge w_e = wVert := by
    simp only [arrowVertexOfEdge, w_e, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hfVert : arrowVertexOfEdge f_e = fVert := by
    simp only [arrowVertexOfEdge, f_e, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hw_sat : W_sat.marked w_e := by
    have huM : isLeftRoofVertex A W_sat uC := by
      have hu2 := uLR.2 (0 : Fin 1)
      change isLeftRoofVertex A W_sat (((ihom PushoutCornerShape.{1}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op uC) at hu2
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      rw [hid, op_id] at hu2
      have hmap : ((ihom PushoutCornerShape.{1}).obj A.obj).map (𝟙 (op ⦋0⦌)) uC = uC := by
        simp
      erw [hmap] at hu2
      exact hu2
    have hwEq : (internalHomVertexMap PushoutCornerShape.{1} A.obj uC).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{1}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w_e := by
      have h1 : (internalHomVertexMap (Δ[1] : SSet.{1}) A.obj (arrowVertexOfEdge w_e)).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w_e := by
        dsimp only [arrowVertexOfEdge, internalHomVertexMap]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
        exact Equiv.apply_symm_apply SSet.yonedaEquiv w_e
      rw [hwVert] at h1
      exact h1
    rw [← hwEq]
    exact huM
  have hw_tgt : A.obj.δ (0 : Fin 2) w_e = (overSliceRightRoofLeftEval A W_sat x).app (op ⦋0⦌) u := by
    rw [← internalHomEdgeEval₁_arrowVertexOfEdge_fc, hwVert]
    rfl
  have hf_tgt : A.obj.δ (0 : Fin 2) f_e = x := by
    rw [← internalHomEdgeEval₁_arrowVertexOfEdge_fc, hfVert]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex A.obj x)
        (g := leftRoofEvalRight A W_sat)) (op ⦋0⦌)) u
    have h1 : (pullback.fst (endpointVertex A.obj x) (leftRoofEvalRight A W_sat) ≫
        endpointVertex A.obj x).app (op ⦋0⦌) u = x := by
      simp [endpointVertex, SSet.const_app]
    exact hcond.symm.trans h1
  have hwf_src : A.obj.δ (1 : Fin 2) w_e = A.obj.δ (1 : Fin 2) f_e := by
    rw [← internalHomEdgeEval₀_arrowVertexOfEdge_fc, ← internalHomEdgeEval₀_arrowVertexOfEdge_fc,
      hwVert, hfVert]
    have hEq := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (show internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj ≫ internalHomEdgeEval₀ A.obj =
        internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj ≫ internalHomEdgeEval₀ A.obj by
        have hpt : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
            pushoutCornerLeftInclusion.{1} =
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
              pushoutCornerRightInclusion.{1} :=
          pushoutCornerShape_isPushout.{1}.w
        have hpre : internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj ≫
            (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app A.obj =
            internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj ≫
              (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app A.obj := by
          change internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{1}) A.obj =
            internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerRightInclusion.{1}) A.obj
          rw [hpt]
        have hunc : ∀ (k : ((ihom PushoutCornerShape.{1}).obj A.obj) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj),
            MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app A.obj) =
              (stdDelta0IsoUnit_fc.{1}.hom ▷ _) ≫ (λ_ _).hom ≫ (k ≫ internalHomEdgeEval₀ A.obj) := by
          intro k
          rw [uncurry_comp_pre_fc, delta1_eq_unitHom_fc, MonoidalClosed.uncurry_eq]
          dsimp only [internalHomEdgeEval₀, internalHomEvaluationAtVertex]
          simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
          congr 1
        have hL := hunc (internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj)
        have hR := hunc (internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj)
        have hEqU := congrArg MonoidalClosed.uncurry hpre
        rw [hL, hR] at hEqU
        have hIso1 : IsIso (stdDelta0IsoUnit_fc.{1}.hom ▷ ((ihom PushoutCornerShape.{1}).obj A.obj)) :=
          inferInstance
        have hEqU2 := (cancel_epi (stdDelta0IsoUnit_fc.{1}.hom ▷ _)).1 hEqU
        exact (cancel_epi (λ_ ((ihom PushoutCornerShape.{1}).obj A.obj)).hom).1 hEqU2)) uC
    exact hEq
  -- Lift `s` and `w_e` along `ordinaryNerveToSimplicialNerve_edge_surjective` and apply right Ore.
  obtain ⟨α_s, hα_s⟩ := ordinaryNerveToSimplicialNerve_edge_surjective DirectDGSimplicialCategory s
  obtain ⟨α_w, hα_w⟩ := ordinaryNerveToSimplicialNerve_edge_surjective DirectDGSimplicialCategory w_e
  have hnerve_src : ∀ (α : (CategoryTheory.nerve DirectDGSimplicialCategory) _⦋1⦌),
      A.obj.δ (1 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (α.obj 0)) := by
    intro α
    erw [← SSet.δ_naturality_apply]
    congr 1
    exact CategoryTheory.ComposableArrows.ext₀ rfl
  have hnerve_tgt : ∀ (α : (CategoryTheory.nerve DirectDGSimplicialCategory) _⦋1⦌),
      A.obj.δ (0 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (α.obj 1)) := by
    intro α
    erw [← SSet.δ_naturality_apply]
    congr 1
    exact CategoryTheory.ComposableArrows.ext₀ rfl
  have hObjEq : α_s.obj 1 = α_w.obj 1 := by
    apply directDGOrdinaryHomotopyFunctor_obj_injective
    apply congrArg (SSet.Truncated.HomotopyCategory.mk)
    calc directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (α_s.obj 1))
        = A.obj.δ (0 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α_s) :=
          (hnerve_tgt α_s).symm
      _ = A.obj.δ (0 : Fin 2) s := by erw [hα_s]
      _ = A.obj.δ (0 : Fin 2) w_e := hs_tgt.trans hw_tgt.symm
      _ = A.obj.δ (0 : Fin 2) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α_w) := by
          erw [hα_w]
      _ = directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (α_w.obj 1)) := hnerve_tgt α_w
  let s_ord : α_s.obj 0 ⟶ α_w.obj 1 :=
    CategoryTheory.ComposableArrows.hom α_s ≫ eqToHom hObjEq
  let w_ord : α_w.obj 0 ⟶ α_w.obj 1 := CategoryTheory.ComposableArrows.hom α_w
  have hw_gen : DirectDGGeneratedWeakEquivalence w_ord :=
    (saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w_e α_w hα_w).1
      ((saturatedEdgeMarking_iff_factorization_fc ell w_e).1 hw_sat)
  obtain ⟨P, w'_ord, g_ord, hw'_gen, hOre_sq⟩ :=
    directDGOrdinaryHomotopy_rightOre s_ord w_ord hw_gen
  let w'_e : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let g_e : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hw'_sat : W_sat.marked w'_e := by
    have hgen : GeneratedWeakEquivalence
        (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom
          (CategoryTheory.ComposableArrows.mk₁ w'_ord))) := hw'_gen
    exact (saturatedEdgeMarking_iff_factorization_fc ell w'_e).2
      ((saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence w'_e
        (CategoryTheory.ComposableArrows.mk₁ w'_ord) rfl).2 hgen)
  have hw'_src : A.obj.δ (1 : Fin 2) w'_e =
      directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm P) :=
    ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
  have hw'_tgt : A.obj.δ (0 : Fin 2) w'_e = A.obj.δ (1 : Fin 2) s := by
    rw [← hα_s]; erw [hnerve_src]
    exact ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
  have hg_src : A.obj.δ (1 : Fin 2) g_e =
      directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm P) :=
    ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
  have hg_tgt : A.obj.δ (0 : Fin 2) g_e = A.obj.δ (1 : Fin 2) w_e := by
    rw [← hα_w]; erw [hnerve_src]
    exact ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
  let e_s : SSet.Edge (A.obj.δ (1 : Fin 2) s) (A.obj.δ (0 : Fin 2) w_e) :=
    SSet.Edge.mk s rfl (hs_tgt.trans hw_tgt.symm)
  let e_w : SSet.Edge (A.obj.δ (1 : Fin 2) w_e) (A.obj.δ (0 : Fin 2) w_e) :=
    SSet.Edge.mk w_e rfl rfl
  let e_w' : SSet.Edge (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm P)) (A.obj.δ (1 : Fin 2) s) :=
    SSet.Edge.mk w'_e hw'_src hw'_tgt
  let e_g : SSet.Edge (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm P)) (A.obj.δ (1 : Fin 2) w_e) :=
    SSet.Edge.mk g_e hg_src hg_tgt
  have hsq_ho : edgeHomotopyClass e_w' ≫ edgeHomotopyClass e_s =
      edgeHomotopyClass e_g ≫ edgeHomotopyClass e_w := by
    have h1 : edgeHomotopyClass e_s =
        eqToHom (by rw [← hα_s]; exact congrArg homotopyObject (hnerve_src α_s)) ≫
        directDGOrdinaryHomotopyFunctor.map s_ord ≫
        eqToHom (by rw [← hα_w]; exact (congrArg homotopyObject (hnerve_tgt α_w)).symm) := by
      dsimp only [s_ord]
      rw [Functor.map_comp, eqToHom_map]
      have hαs_edge : edgeHomotopyClass e_s =
          eqToHom (by rw [← hα_s]; exact congrArg homotopyObject (hnerve_src α_s)) ≫
          directDGOrdinaryHomotopyFunctor.map (CategoryTheory.ComposableArrows.hom α_s) ≫
          eqToHom (by
            rw [hw_tgt, ← hs_tgt, ← hα_s]
            exact (congrArg homotopyObject (hnerve_tgt α_s)).symm) := by
        have hEdge : e_s.edge = ((CategoryTheory.nerve.edgeMk
            (CategoryTheory.ComposableArrows.hom α_s)).map
            directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
          have hmk : CategoryTheory.ComposableArrows.mk₁ (CategoryTheory.ComposableArrows.hom α_s) =
              α_s := CategoryTheory.ComposableArrows.ext₁ rfl rfl (by simp)
          exact hα_s.symm.trans (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)) hmk.symm)
        exact edgeHomotopyClass_eq_of_edge_eq_fc _ _ hEdge
      simpa [Category.assoc] using hαs_edge
    have h2 : edgeHomotopyClass e_w =
        eqToHom (by rw [← hα_w]; exact congrArg homotopyObject (hnerve_src α_w)) ≫
        directDGOrdinaryHomotopyFunctor.map (CategoryTheory.ComposableArrows.hom α_w) ≫
        eqToHom (by rw [← hα_w]; exact (congrArg homotopyObject (hnerve_tgt α_w)).symm) :=
      edgeHomotopyClass_eq_of_edge_eq_fc _ _ (by
        have hmk : CategoryTheory.ComposableArrows.mk₁ (CategoryTheory.ComposableArrows.hom α_w) =
            α_w := CategoryTheory.ComposableArrows.ext₁ rfl rfl (by simp)
        exact hα_w.symm.trans (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)) hmk.symm))
    have h3 : edgeHomotopyClass e_w' =
        directDGOrdinaryHomotopyFunctor.map w'_ord ≫
        eqToHom (by rw [← hα_s]; exact (congrArg homotopyObject (hnerve_src α_s)).symm) :=
      (edgeHomotopyClass_eq_of_edge_eq_fc e_w'
        ((CategoryTheory.nerve.edgeMk w'_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve) rfl).trans
        (by simp; rfl)
    have h4 : edgeHomotopyClass e_g =
        directDGOrdinaryHomotopyFunctor.map g_ord ≫
        eqToHom (by rw [← hα_w]; exact (congrArg homotopyObject (hnerve_src α_w)).symm) :=
      (edgeHomotopyClass_eq_of_edge_eq_fc e_g
        ((CategoryTheory.nerve.edgeMk g_ord).map directDGOrdinaryNerveToHomotopyCoherentNerve) rfl).trans
        (by simp; rfl)
    rw [h1, h2, h3, h4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ eqToHom _) hOre_sq
  -- Build the left square `sqL` with `src = w'_e`, `tgt = w_e`, `ev₀ = g_e`, `ev₁ = s`.
  obtain ⟨dL_trunc, hdL_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_w' ≫ edgeHomotopyClass e_s)
  let e_dL := SSet.Edge.ofTruncated dL_trunc
  let csL_top := compStructOfHomotopyCompEq e_w' e_s e_dL hdL_trunc.symm
  let csL_bot := compStructOfHomotopyCompEq e_g e_w e_dL (hsq_ho.symm.trans hdL_trunc.symm)
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap csL_top.simplex csL_bot.simplex (csL_top.d₁.trans csL_bot.d₁.symm)
  -- Build the right square `sqR` with `tgt = f_e`, `ev₀ = g_e`, `ev₁ = id_x`.
  let e_f : SSet.Edge (A.obj.δ (1 : Fin 2) w_e) x := SSet.Edge.mk f_e hwf_src.symm hf_tgt
  obtain ⟨dR_trunc, hdR_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_g ≫ edgeHomotopyClass e_f)
  let e_dR := SSet.Edge.ofTruncated dR_trunc
  let csR_top := SSet.Edge.CompStruct.compId e_dR
  let csR_bot := compStructOfHomotopyCompEq e_g e_f e_dR hdR_trunc.symm
  let sqR : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap csR_top.simplex csR_bot.simplex (csR_top.d₁.trans csR_bot.d₁.symm)
  have hsq_ev0 : sqL ≫ internalHomEdgeEval₀ A.obj = sqR ≫ internalHomEdgeEval₀ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = e_g.edge from
        (arrowSquareMap_eval0 _ _ _).trans csL_bot.d₂,
      show (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) = e_g.edge from
        (arrowSquareMap_eval0 _ _ _).trans csR_bot.d₂]
  have hsqR_ev1 : sqR ≫ internalHomEdgeEval₁ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex A.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) = (SSet.Edge.id x).edge from
        (arrowSquareMap_eval1 _ _ _).trans csR_top.d₀]
    rw [← edge_id_yonedaEquiv_fc, Equiv.apply_symm_apply]
  have hw0 : isLeftRoofVertex A W_sat
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerMapOfArrows_fc A sqL sqR hsq_ev0).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isLeftRoofVertex_of_left_edge_fc A W_sat _ w'_e ?_ hw'_sat
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerMapOfArrows_fc A sqL sqR hsq_ev0 ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pushoutCornerMapOfArrows_fc_left]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqL) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_src]
    erw [csL_top.d₂]
    rfl
  have hw1 : isLeftRoofVertex A W_sat
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pushoutCornerMapOfArrows_fc A sqL sqR hsq_ev0).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isLeftRoofVertex_of_left_edge_fc A W_sat _ w_e ?_ hw_sat
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pushoutCornerMapOfArrows_fc A sqL sqR hsq_ev0 ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pushoutCornerMapOfArrows_fc_left]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqL) = _
    rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt]
    erw [csL_bot.d₀]
    rfl
  let eLift_map := overSliceRightRoofEdgeOfArrows_fc A W_sat x sqL sqR hsq_ev0 hsqR_ev1 hw0 hw1
  refine ⟨SSet.yonedaEquiv eLift_map, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_fc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · have hMono : Mono (leftRoofQCatIncl A W_sat).hom := by
        dsimp only [leftRoofQCatIncl, fullSubQCatIncl, ObjectProperty.homMk]; infer_instance
      apply hMono.right_cancellation
      apply (((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
        pushoutCornerShape_isPushout.{1}.op).flip).hom_ext
      · change SSet.stdSimplex.δ (0 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (leftRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj = _
        have hL : eLift_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{1} A.obj = sqL := by
          unfold eLift_map overSliceRightRoofEdgeOfArrows_fc
          dsimp only
          rw [← Category.assoc]
          erw [pullback.lift_snd]
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact pushoutCornerMapOfArrows_fc_left A sqL sqR hsq_ev0
        rw [hL]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt]
        erw [csL_bot.d₀]
        change arrowVertexOfEdge w_e = _
        rw [hwVert]
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      · change SSet.stdSimplex.δ (0 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (leftRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj = _
        have hR : eLift_map ≫ pullback.snd _ _ ≫ (leftRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pushoutCornerRightInclusion.{1} A.obj = sqR := by
          unfold eLift_map overSliceRightRoofEdgeOfArrows_fc
          dsimp only
          rw [← Category.assoc]
          erw [pullback.lift_snd]
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact pushoutCornerMapOfArrows_fc_right A sqL sqR hsq_ev0
        rw [hR]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_fc, arrowSquareMap_tgt]
        erw [csR_bot.d₀]
        change arrowVertexOfEdge f_e = _
        rw [hfVert]
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
  · change (overSliceRightRoofLeftEval A W_sat x).app (op ⦋1⦌) (SSet.yonedaEquiv eLift_map) = s
    rw [← SSet.yonedaEquiv_comp, overSliceRightRoofEdgeOfArrows_fc_leftEval,
      SSet.yonedaEquiv_comp]
    dsimp only [internalHomEdgeEval₁, stdSimplex1Vertex1, sqL]
    rw [arrowSquareMap_eval1]
    exact csL_top.d₀

end UnderSliceAndOverSliceEssSurjAndOreLifts

end FiberwiseClosure
end Infinity
end LeanLCAExactChallenge
