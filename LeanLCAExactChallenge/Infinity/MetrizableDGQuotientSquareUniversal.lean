/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquares

/-!
# Enriched universal properties of cocone, span pushout, and cospan pullback squares

This file advances Stage 4 Obligation B toward `StableSquareCalculus correctedQuotientDGQCat`
beyond single-morphism cofiber squares:

1. **Canonical shift cochains and mapping cocone (`Cone(f)[-1]`)**: degree `-1` and `+1`
   closed shift cochains between `M[-1]` and `M`, the genuine bounded-complex projection
   `dgMappingCoconeFst f : Cone(f)[-1] ⟶ K`, and the quotient-level cocone identities
   (orthogonality, completeness, and nullhomotopy `d(h) = p_K ≫ f`).
2. **Dual (covariant / maps-in) enriched pullback universal property**: for every `f : K ⟶ L`
   and every test object `T`, an explicit cochain isomorphism identifying
   `quotientCoefficientCochainComplex T (Cone(f)[-1])` with the cochain path fiber of `f_*`,
   transported through nonpositive Dold--Kan to a strict simplicial pullback in
   `CorrectedQuotientDGSimplicialCategory` (`correctedQuotientDGMappingCoconeEnrichedHom_isPullback`),
   together with the explicit mapping-cocone fiber square in `correctedQuotientDGQCat` and the
   simultaneous fiber/cofiber representation theorem.
3. **General span pushouts**: for any span `Y ←f-- X --g→ Z`, the explicit pushout square
   with vertex `Cone(biprod.lift f (-g))` in `correctedQuotientDGQCat`, its corner restrictions,
   and its strict simplicial enriched Hom pullback universal property.
4. **General cospan pullbacks**: for any cospan `X --f→ Z ←g-- Y`, the explicit pullback square
   with vertex `Cone(biprod.desc f (-g))[-1]` in `correctedQuotientDGQCat`, its corner
   restrictions, and its strict simplicial enriched Hom pullback universal property.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes
namespace DrinfeldWord

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial CoherentNerveHomotopyInverse QuotientDoldKanMonoidal
open scoped Simplicial ZeroObject

local instance complexCategory_hasBinaryBiproducts' :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-! ### Part 0: Additive precomposition and postcomposition on quotient Hom complexes -/

theorem quotientOriginalMorphismElement_add {K L : ComplexCategory} (f g : K ⟶ L) :
    quotientOriginalMorphismElement (f + g) =
      quotientOriginalMorphismElement f + quotientOriginalMorphismElement g := by
  unfold quotientOriginalMorphismElement
  let cf : (dgHomZModuleCochainComplex K L).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom f.hom
  let cg : (dgHomZModuleCochainComplex K L).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom g.hom
  let cfg : (dgHomZModuleCochainComplex K L).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom (f + g).hom
  have h2 : cfg = cf + cg := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    rfl
  change (originalHomInclusion K L 0).hom (ULift.up cfg) =
    (originalHomInclusion K L 0).hom (ULift.up cf) +
    (originalHomInclusion K L 0).hom (ULift.up cg)
  rw [h2]
  exact map_add (originalHomInclusion K L 0).hom (ULift.up cf) (ULift.up cg)

theorem quotientOriginalMorphismElement_neg {K L : ComplexCategory} (f : K ⟶ L) :
    quotientOriginalMorphismElement (-f) = - quotientOriginalMorphismElement f := by
  have h := quotientOriginalMorphismElement_add f (-f)
  rw [add_neg_cancel, quotientOriginalMorphismElement_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem quotientDGPrecomposition_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    quotientDGPrecomposition T (f + g) =
      quotientDGPrecomposition T f + quotientDGPrecomposition T g := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement (f + g)) α.down) =
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement f) α.down) +
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement g) α.down)
  rw [quotientOriginalMorphismElement_add, map_add, LinearMap.add_apply, map_add]

theorem quotientDGPrecomposition_neg (T : ComplexCategory) {K L : ComplexCategory}
    (f : K ⟶ L) :
    quotientDGPrecomposition T (-f) = - quotientDGPrecomposition T f := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement (-f)) α.down) =
    - (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement f) α.down)
  rw [quotientOriginalMorphismElement_neg, map_neg, LinearMap.neg_apply, map_neg]

/-- Postcomposition linear map on `quotientGradedModule` by a degree-zero quotient element. -/
private def quotientPostcompositionLinearMap'
    (T X Y : ComplexCategory) (n : ℤ) (u : quotientGradedModule X Y 0) :
    quotientGradedModule T X n →ₗ[ℤ] quotientGradedModule T Y n where
  toFun α :=
    (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero n))).hom
      (quotientCompositionMap T X Y n 0 α u)
  map_add' a b := by simp
  map_smul' r a := by
    have h := (quotientCompositionMap T X Y n 0).map_smul r a
    have hu := congrArg (fun f ↦ f u) h
    simp only [RingHom.id_apply] at hu ⊢
    rw [hu]
    have hz : (r • (quotientCompositionMap T X Y n 0 a)) u =
        r • ((quotientCompositionMap T X Y n 0 a) u) := rfl
    rw [hz]
    have h2 := Int.cast_smul_eq_zsmul ℤ r
      ((eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero n))).hom
        ((quotientCompositionMap T X Y n 0 a) u))
    rw [Int.cast_id] at h2
    exact (map_zsmul (eqToHom (congrArg (quotientGradedModule T Y)
      (Int.add_zero n))).hom.toAddMonoidHom r _).trans h2.symm

/-- Postcomposition on `quotientCoefficientCochainComplex` by a closed degree-zero element. -/
def quotientPostcompositionMap
    (T X Y : ComplexCategory)
    (u : quotientGradedModule X Y 0)
    (hu : (quotientTotalDifferential X Y 0).hom u = 0) :
    quotientCoefficientCochainComplex T X ⟶ quotientCoefficientCochainComplex T Y where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientPostcompositionLinearMap' T X Y n u))
  comm' i j hij := by
    cases hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let α0 : quotientGradedModule T X i := α.down
    rw [quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    symm
    change (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero (i + 1)))).hom
        (quotientCompositionMap T X Y (i + 1) 0 ((quotientTotalDifferential T X i).hom α0) u) =
      (quotientTotalDifferential T Y i).hom
        ((eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero i))).hom
          (quotientCompositionMap T X Y i 0 α0 u))
    have hleib := quotientCompositionMap_d T X Y i 0 α0 u
    simp only [hu, map_zero, zero_add, Int.negOnePow_zero, one_smul] at hleib
    have hd_eqToHom : ∀ (a b : ℤ) (hab : a = b),
        quotientTotalDifferential T Y a ≫
          eqToHom (congrArg (quotientGradedModule T Y) (congrArg (· + 1) hab)) =
        eqToHom (congrArg (quotientGradedModule T Y) hab) ≫
          quotientTotalDifferential T Y b := by
      intro a b hab
      subst hab
      simp
    have hcomm := congrArg (fun f ↦ f.hom (quotientCompositionMap T X Y i 0 α0 u))
      (hd_eqToHom (i + 0) i (Int.add_zero i))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    have hcast :
        (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero (i + 1)))).hom
          (quotientCompositionMap T X Y (i + 1) 0 ((quotientTotalDifferential T X i).hom α0) u) =
        (eqToHom (congrArg (quotientGradedModule T Y)
          (show (i + 0) + 1 = i + 1 by omega))).hom
          ((eqToHom (congrArg (quotientGradedModule T Y) (leftLeibnizDegreeEq i 0))).hom
            (quotientCompositionMap T X Y (i + 1) 0
              ((quotientTotalDifferential T X i).hom α0) u)) := by
      have htrans : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c) (x : quotientGradedModule T Y a),
          (eqToHom (congrArg (quotientGradedModule T Y) (hab.trans hbc))).hom x =
            (eqToHom (congrArg (quotientGradedModule T Y) hbc)).hom
              ((eqToHom (congrArg (quotientGradedModule T Y) hab)).hom x) := by
        intro a b c hab hbc x
        subst hab; subst hbc; rfl
      exact htrans _ _ _ (leftLeibnizDegreeEq i 0) (show (i + 0) + 1 = i + 1 by omega) _
    rw [hcast, ← hleib]
    exact hcomm

/-- Postcomposition on `quotientCoefficientCochainComplex` induced by a bounded-complex morphism. -/
def quotientDGPostcomposition
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T K ⟶ quotientCoefficientCochainComplex T L :=
  quotientPostcompositionMap T K L
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem quotientDGPostcomposition_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    quotientDGPostcomposition T (f + g) =
      quotientDGPostcomposition T f + quotientDGPostcomposition T g := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement (f + g))) =
    (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement f)) +
    (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement g))
  rw [quotientOriginalMorphismElement_add, map_add, map_add]

theorem quotientDGPostcomposition_neg (T : ComplexCategory) {K L : ComplexCategory}
    (f : K ⟶ L) :
    quotientDGPostcomposition T (-f) = - quotientDGPostcomposition T f := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement (-f))) =
    - (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement f))
  rw [quotientOriginalMorphismElement_neg, map_neg, map_neg]

/-! ### Part 1: Canonical degree `±1` shift cochains and mapping cocone (`Cone(f)[-1]`) -/

/-- Canonical degree-`(-1)` cochain `M[-1] ⟶ M` given in each degree by the shift identification. -/
def dgShiftFromNegOneCochain (M : ComplexCategory) :
    CochainComplex.HomComplex.Cochain
      (dgEnrichedShiftObject M (-1)).obj M.obj (-1) :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    (M.obj.shiftFunctorObjXIso (-1) p q hpq.symm).hom

/-- Canonical degree-`(+1)` cochain `M ⟶ M[-1]` inverse to `dgShiftFromNegOneCochain M`. -/
def dgShiftToNegOneCochain (M : ComplexCategory) :
    CochainComplex.HomComplex.Cochain
      M.obj (dgEnrichedShiftObject M (-1)).obj 1 :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    (M.obj.shiftFunctorObjXIso (-1) q p (by omega)).inv

@[simp]
theorem dgShiftFromNegOneCochain_v (M : ComplexCategory) (p q : ℤ) (hpq : p + (-1) = q) :
    (dgShiftFromNegOneCochain M).v p q hpq =
      (M.obj.shiftFunctorObjXIso (-1) p q hpq.symm).hom :=
  rfl

@[simp]
theorem dgShiftToNegOneCochain_v (M : ComplexCategory) (p q : ℤ) (hpq : p + 1 = q) :
    (dgShiftToNegOneCochain M).v p q hpq =
      (M.obj.shiftFunctorObjXIso (-1) q p (by omega)).inv :=
  rfl

private lemma shiftNegOne_d_hom (M : ComplexCategory) (p q p' q' : ℤ)
    (hp : p' = p + (-1)) (hq : q' = q + (-1)) :
    M.obj⟦(-1 : ℤ)⟧.d p q ≫
      (M.obj.shiftFunctorObjXIso (-1) q q' hq).hom =
    - ((M.obj.shiftFunctorObjXIso (-1) p p' hp).hom ≫
      M.obj.d p' q') := by
  subst hp
  subst hq
  simp only [CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_neg, Int.negOnePow_one,
    Units.smul_def, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul]
  rw [Preadditive.neg_comp]
  congr 1

private lemma shiftNegOne_d_inv (M : ComplexCategory) (p q p' q' : ℤ)
    (hp : p' = p + (-1)) (hq : q' = q + (-1)) :
    (M.obj.shiftFunctorObjXIso (-1) p p' hp).inv ≫
      M.obj⟦(-1 : ℤ)⟧.d p q =
    - (M.obj.d p' q' ≫
      (M.obj.shiftFunctorObjXIso (-1) q q' hq).inv) := by
  rw [← cancel_mono (M.obj.shiftFunctorObjXIso (-1) q q' hq).hom,
    Category.assoc, shiftNegOne_d_hom M p q p' q' hp hq,
    Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem dgShiftFromNegOneCochain_delta (M : ComplexCategory) :
    CochainComplex.HomComplex.δ (-1) 0 (dgShiftFromNegOneCochain M) = 0 := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.δ_v (-1) 0 (by omega) (dgShiftFromNegOneCochain M)
    p q hpq (q - 1) (p + 1) (by omega) (by omega)]
  simp only [CochainComplex.HomComplex.Cochain.zero_v, Int.negOnePow_zero, one_smul,
    dgShiftFromNegOneCochain_v]
  have hq : q = p := by omega
  subst hq
  rw [shiftNegOne_d_hom M q (q + 1) (q - 1) q (by omega) (by omega)]
  exact add_neg_cancel _

theorem dgShiftToNegOneCochain_delta (M : ComplexCategory) :
    CochainComplex.HomComplex.δ 1 2 (dgShiftToNegOneCochain M) = 0 := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) (dgShiftToNegOneCochain M)
    p q hpq (q - 1) (p + 1) (by omega) (by omega)]
  simp only [CochainComplex.HomComplex.Cochain.zero_v,
    show (2 : ℤ).negOnePow = 1 by decide, one_smul, dgShiftToNegOneCochain_v]
  have hq : q = p + 2 := by omega
  subst hq
  rw [shiftNegOne_d_inv M (p + 2 - 1) (p + 2) p (p + 1) (by omega) (by omega)]
  exact neg_add_cancel _

theorem dgShiftFromNegOneCochain_comp_to (M : ComplexCategory) :
    (dgShiftFromNegOneCochain M).comp (dgShiftToNegOneCochain M) (neg_add_cancel 1) =
      CochainComplex.HomComplex.Cochain.ofHom (𝟙 (dgEnrichedShiftObject M (-1)).obj) := by
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (neg_add_cancel 1)
    p (p - 1) p (by omega) (by omega)]
  simp only [dgShiftFromNegOneCochain_v, dgShiftToNegOneCochain_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Iso.hom_inv_id]

theorem dgShiftToNegOneCochain_comp_from (M : ComplexCategory) :
    (dgShiftToNegOneCochain M).comp (dgShiftFromNegOneCochain M) (add_neg_cancel 1) =
      CochainComplex.HomComplex.Cochain.ofHom (𝟙 M.obj) := by
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_neg_cancel 1)
    p (p + 1) p (by omega) (by omega)]
  simp only [dgShiftToNegOneCochain_v, dgShiftFromNegOneCochain_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Iso.inv_hom_id]

/-- Quotient image of the canonical degree-`(-1)` shift cochain `M[-1] ⟶ M`. -/
def quotientShiftFromNegOne (M : ComplexCategory) :
    quotientGradedModule (dgEnrichedShiftObject M (-1)) M (-1) :=
  quotientOriginalCochainElement (dgShiftFromNegOneCochain M)

/-- Quotient image of the canonical degree-`(+1)` shift cochain `M ⟶ M[-1]`. -/
def quotientShiftToNegOne (M : ComplexCategory) :
    quotientGradedModule M (dgEnrichedShiftObject M (-1)) 1 :=
  quotientOriginalCochainElement (dgShiftToNegOneCochain M)

theorem quotientShiftFromNegOne_d (M : ComplexCategory) :
    (quotientTotalDifferential (dgEnrichedShiftObject M (-1)) M (-1)).hom
      (quotientShiftFromNegOne M) = 0 := by
  unfold quotientShiftFromNegOne
  rw [quotientOriginalCochainElement_d]
  change quotientOriginalCochainElement
    (CochainComplex.HomComplex.δ
      (F := underlyingComplex (dgEnrichedShiftObject M (-1)))
      (G := underlyingComplex M) (-1) 0 (dgShiftFromNegOneCochain M)) = 0
  rw [dgShiftFromNegOneCochain_delta]
  exact quotientOriginalCochainElement_zero _ _ _

theorem quotientShiftToNegOne_d (M : ComplexCategory) :
    (quotientTotalDifferential M (dgEnrichedShiftObject M (-1)) 1).hom
      (quotientShiftToNegOne M) = 0 := by
  unfold quotientShiftToNegOne
  rw [quotientOriginalCochainElement_d]
  change quotientOriginalCochainElement
    (CochainComplex.HomComplex.δ
      (F := underlyingComplex M)
      (G := underlyingComplex (dgEnrichedShiftObject M (-1))) 1 2
      (dgShiftToNegOneCochain M)) = 0
  rw [dgShiftToNegOneCochain_delta]
  exact quotientOriginalCochainElement_zero _ _ _

theorem quotientShiftFromNegOne_comp_to (M : ComplexCategory) :
    (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject M (-1))
        (dgEnrichedShiftObject M (-1))) (neg_add_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientShiftFromNegOne M) (quotientShiftToNegOne M)) =
    quotientIdentityElement (dgEnrichedShiftObject M (-1)) := by
  let uM : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M (-1)) M).X (-1) :=
    dgShiftFromNegOneCochain M
  let vM : (dgHomZModuleCochainComplex M (dgEnrichedShiftObject M (-1))).X 1 :=
    dgShiftToNegOneCochain M
  have hcomp := quotientOriginalCochainElement_comp
    (dgEnrichedShiftObject M (-1)) M (dgEnrichedShiftObject M (-1)) vM uM
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hcast := quotientGradedModule_cast_eq
    (dgEnrichedShiftObject M (-1)) (dgEnrichedShiftObject M (-1))
    (neg_add_cancel (1 : ℤ)) (Int.add_comm (-1 : ℤ) 1)
    (quotientCompose (quotientShiftFromNegOne M) (quotientShiftToNegOne M))
  refine hcast.trans (hcomp.trans ?_)
  let c : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M (-1))
      (dgEnrichedShiftObject M (-1))).X 0 :=
    (dgShiftFromNegOneCochain M).comp (dgShiftToNegOneCochain M) (neg_add_cancel 1)
  change quotientOriginalCochainElement c = _
  dsimp only [c]
  rw [dgShiftFromNegOneCochain_comp_to]
  rfl

theorem quotientShiftToNegOne_comp_from (M : ComplexCategory) :
    (eqToHom (congrArg (quotientGradedModule M M) (add_neg_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientShiftToNegOne M) (quotientShiftFromNegOne M)) =
    quotientIdentityElement M := by
  let uM : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M (-1)) M).X (-1) :=
    dgShiftFromNegOneCochain M
  let vM : (dgHomZModuleCochainComplex M (dgEnrichedShiftObject M (-1))).X 1 :=
    dgShiftToNegOneCochain M
  have hcomp := quotientOriginalCochainElement_comp
    M (dgEnrichedShiftObject M (-1)) M uM vM
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hcast := quotientGradedModule_cast_eq M M
    (add_neg_cancel (1 : ℤ)) (Int.add_comm (1 : ℤ) (-1))
    (quotientCompose (quotientShiftToNegOne M) (quotientShiftFromNegOne M))
  refine hcast.trans (hcomp.trans ?_)
  let c : (dgHomZModuleCochainComplex M M).X 0 :=
    (dgShiftToNegOneCochain M).comp (dgShiftFromNegOneCochain M) (add_neg_cancel 1)
  change quotientOriginalCochainElement c = _
  dsimp only [c]
  rw [dgShiftToNegOneCochain_comp_from]
  rfl

/-- The mapping cocone (shifted mapping cone) `Cone(f)[-1]` in `ComplexCategory`. -/
abbrev dgMappingCoconeObject {K L : ComplexCategory} (f : K ⟶ L) : ComplexCategory :=
  dgEnrichedShiftObject (dgMappingConeObject f) (-1)

private def dgMappingCoconeFstObj {K L : ComplexCategory} (f : K ⟶ L) :
    (dgMappingCoconeObject f).obj ⟶ K.obj where
  f p :=
    ((dgMappingConeObject f).obj.shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
      (CochainComplex.mappingCone.fst
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p - 1) p (by omega)
  comm' p q hpq := by
    simp only [ComplexShape.up_Rel] at hpq
    subst hpq
    have hd := shiftNegOne_d_hom (dgMappingConeObject f) p (p + 1) (p - 1) p
      (by omega) (by omega)
    have hcocycle := CochainComplex.HomComplex.Cocycle.δ_eq_zero
      (CochainComplex.mappingCone.fst
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)) (m := 2)
    have hv := congrArg (fun γ ↦ γ.v (p - 1) (p + 1) (by omega)) hcocycle
    rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) _ (p - 1) (p + 1) (by omega)
      p p (by omega) (by omega)] at hv
    simp only [CochainComplex.HomComplex.Cochain.zero_v,
      show (2 : ℤ).negOnePow = 1 by decide, one_smul] at hv
    have hiso :
        ((dgMappingConeObject f).obj.shiftFunctorObjXIso (-1) (p + 1) (p + 1 - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst
            ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p + 1 - 1) (p + 1)
            (by omega) =
        ((dgMappingConeObject f).obj.shiftFunctorObjXIso (-1) (p + 1) p (by omega)).hom ≫
          (CochainComplex.mappingCone.fst
            ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v p (p + 1)
            (by omega) := by
      have hp1 : p + 1 - 1 = p := by omega
      grind
    change (((dgMappingConeObject f).obj.shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p - 1) p (by omega)) ≫
        K.obj.d p (p + 1) =
      (dgMappingConeObject f).obj⟦(-1 : ℤ)⟧.d p (p + 1) ≫
        (((dgMappingConeObject f).obj.shiftFunctorObjXIso (-1) (p + 1) (p + 1 - 1) (by omega)).hom ≫
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p + 1 - 1) (p + 1) (by omega))
    rw [hiso, ← Category.assoc, hd, Preadditive.neg_comp, Category.assoc]
    have hneg : - ((dgMappingConeObject f).obj.d (p - 1) p ≫
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v p (p + 1) (by omega)) =
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p - 1) p (by omega) ≫
          K.obj.d p (p + 1) :=
      neg_eq_of_add_eq_zero_right ((add_comm _ _).trans hv)
    rw [Category.assoc, ← Preadditive.comp_neg, hneg]

/-- The canonical bounded-complex morphism `Cone(f)[-1] ⟶ K` induced by the degree-`1` cocycle
`CochainComplex.mappingCone.fst`. -/
def dgMappingCoconeFst {K L : ComplexCategory} (f : K ⟶ L) :
    dgMappingCoconeObject f ⟶ K :=
  (boundedCochainComplex MetrizableLCA.{0}).ι.preimage (dgMappingCoconeFstObj f)

theorem quotientOriginalMorphismElement_dgMappingCoconeFst {K L : ComplexCategory} (f : K ⟶ L) :
    quotientOriginalMorphismElement (dgMappingCoconeFst f) =
      (eqToHom (congrArg (quotientGradedModule (dgMappingCoconeObject f) K)
        (neg_add_cancel (1 : ℤ)))).hom
        (quotientCompose
          (quotientShiftFromNegOne (dgMappingConeObject f))
          (quotientConeFst f)) := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  let uC : (dgHomZModuleCochainComplex F C).X (-1) := dgShiftFromNegOneCochain C
  let fstC : (dgHomZModuleCochainComplex C K).X 1 :=
    (CochainComplex.mappingCone.fst
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1
  have hcomp := quotientOriginalCochainElement_comp F C K fstC uC
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hcast := quotientGradedModule_cast_eq F K
    (neg_add_cancel (1 : ℤ)) (Int.add_comm (-1 : ℤ) 1)
    (quotientCompose (quotientShiftFromNegOne C) (quotientConeFst f))
  refine Eq.trans ?_ (hcast.trans hcomp).symm
  unfold quotientOriginalMorphismElement quotientOriginalCochainElement
  congr 2
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (neg_add_cancel 1)
      p (p - 1) p (by omega) (by omega)]
  have hpre := congrArg (fun φ ↦ φ.f p)
    ((boundedCochainComplex MetrizableLCA.{0}).ι.map_preimage
      (X := dgMappingCoconeObject f) (Y := K) (f := dgMappingCoconeFstObj f))
  exact hpre

/-- The degree-`(-1)` quotient nullhomotopy `Cone(f)[-1] ⟶ L` witnessing `dgMappingCoconeFst f ≫ f ~ 0`. -/
def quotientCoconeNullhomotopy {K L : ComplexCategory} (f : K ⟶ L) :
    quotientGradedModule (dgMappingCoconeObject f) L (-1) :=
  - (eqToHom (congrArg (quotientGradedModule (dgMappingCoconeObject f) L)
      (add_zero (-1 : ℤ)))).hom
      (quotientCompose (quotientShiftFromNegOne (dgMappingConeObject f)) (quotientConeSnd f))

/-- The degree-`0` quotient splitting `K ⟶ Cone(f)[-1]` (composite `inl ≫ v_C`). -/
def quotientCoconeInl {K L : ComplexCategory} (f : K ⟶ L) :
    quotientGradedModule K (dgMappingCoconeObject f) 0 :=
  (eqToHom (congrArg (quotientGradedModule K (dgMappingCoconeObject f))
    (neg_add_cancel (1 : ℤ)))).hom
    (quotientCompose (quotientConeInl f) (quotientShiftToNegOne (dgMappingConeObject f)))

/-- The degree-`1` quotient splitting `L ⟶ Cone(f)[-1]` (negated composite `-(inr ≫ v_C)`). -/
def quotientCoconeInr {K L : ComplexCategory} (f : K ⟶ L) :
    quotientGradedModule L (dgMappingCoconeObject f) 1 :=
  - (eqToHom (congrArg (quotientGradedModule L (dgMappingCoconeObject f))
      (Int.zero_add (1 : ℤ)))).hom
      (quotientCompose (quotientConeInr f) (quotientShiftToNegOne (dgMappingConeObject f)))

private theorem quotientCompose_assoc_cast'
    (W X Y Z : ComplexCategory) (p q r qr pq s : ℤ)
    (hqr : q + r = qr) (hpq : p + q = pq)
    (hs1 : p + qr = s) (hs2 : pq + r = s)
    (x : quotientGradedModule W X p)
    (y : quotientGradedModule X Y q)
    (z : quotientGradedModule Y Z r) :
    (eqToHom (congrArg (quotientGradedModule W Z) hs1)).hom
      (quotientCompositionMap W X Z p qr x
        ((eqToHom (congrArg (quotientGradedModule X Z) hqr)).hom
          (quotientCompositionMap X Y Z q r y z))) =
    (eqToHom (congrArg (quotientGradedModule W Z) hs2)).hom
      (quotientCompositionMap W Y Z pq r
        ((eqToHom (congrArg (quotientGradedModule W Y) hpq)).hom
          (quotientCompositionMap W X Y p q x y)) z) := by
  cases hqr
  cases hpq
  cases hs2
  have hassoc := quotientCompositionMap_assoc W X Y Z p q r x y z
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  rw [← hassoc]
  have h :
      (eqToHom (congrArg (quotientGradedModule W Z) hs1)).hom
        ((eqToHom (congrArg (quotientGradedModule W Z) (Int.add_assoc p q r))).hom
          (quotientCompositionMap W Y Z (p + q) r
            (quotientCompositionMap W X Y p q x y) z)) =
      (eqToHom (congrArg (quotientGradedModule W Z) (rfl : (p + q) + r = (p + q) + r))).hom
        (quotientCompositionMap W Y Z (p + q) r
          (quotientCompositionMap W X Y p q x y) z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans]
  rw [h, eqToHom_refl]
  rfl

theorem quotientDGPostcomposition_comp
    (T : ComplexCategory) {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    quotientDGPostcomposition T f ≫ quotientDGPostcomposition T g =
      quotientDGPostcomposition T (f ≫ g) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T L M n 0
        ((eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
          (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement f)))
        (quotientOriginalMorphismElement g)) =
    (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T K M n 0 α.down (quotientOriginalMorphismElement (f ≫ g)))
  rw [← quotientCompose_assoc_cast' T K L M n 0 0 0 n n rfl (Int.add_zero n)
    (Int.add_zero n) (Int.add_zero n)]
  simp only [eqToHom_refl, ModuleCat.hom_id]
  change (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T K M n 0 α.down
        (quotientCompose (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g))) = _
  rw [quotientOriginalMorphismElement_comp]

private theorem quotientTotalDifferential_eqToHom
    (X Y : ComplexCategory) {a b : ℤ} (hab : a = b) :
    quotientTotalDifferential X Y a ≫
      eqToHom (congrArg (quotientGradedModule X Y) (congrArg (· + 1) hab)) =
    eqToHom (congrArg (quotientGradedModule X Y) hab) ≫
      quotientTotalDifferential X Y b := by
  subst hab
  simp

private lemma eqToHom_hom_apply_trans
    {R : Type*} [Ring R] {A B C : ModuleCat R}
    (h1 : A = B) (h2 : B = C) (x : A) :
    (eqToHom h2).hom ((eqToHom h1).hom x) = (eqToHom (h1.trans h2)).hom x := by
  subst h1
  subst h2
  rfl

/-- The boundary of `quotientCoconeNullhomotopy f` is `dgMappingCoconeFst f ≫ f`. -/
theorem quotientCoconeNullhomotopy_d {K L : ComplexCategory} (f : K ⟶ L) :
    (eqToHom (congrArg (quotientGradedModule (dgMappingCoconeObject f) L)
      (neg_add_cancel (1 : ℤ)))).hom
      ((quotientTotalDifferential (dgMappingCoconeObject f) L (-1)).hom
        (quotientCoconeNullhomotopy f)) =
    quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f) := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  unfold quotientCoconeNullhomotopy
  rw [map_neg, map_neg]
  have hcomm := congrArg (fun g ↦ g.hom
      (quotientCompose (quotientShiftFromNegOne C) (quotientConeSnd f)))
    (quotientTotalDifferential_eqToHom F L (add_zero (-1 : ℤ)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm]
  have hleib := quotientCompositionMap_d F C L (-1) 0
    (quotientShiftFromNegOne C) (quotientConeSnd f)
  have hd0 : (quotientTotalDifferential F C (-1)).hom (quotientShiftFromNegOne C) = 0 :=
    quotientShiftFromNegOne_d C
  simp only [hd0, LinearMap.zero_apply, map_zero,
    Int.negOnePow_zero, one_smul, add_zero] at hleib
  change - (eqToHom (congrArg (quotientGradedModule F L) (neg_add_cancel (1 : ℤ)))).hom
      ((eqToHom (congrArg (quotientGradedModule F L) (congrArg (· + 1) (add_zero (-1 : ℤ))))).hom
        ((quotientTotalDifferential F L (-1 + 0)).hom
          (quotientCompositionMap F C L (-1) 0 (quotientShiftFromNegOne C) (quotientConeSnd f)))) = _
  rw [hleib, quotientConeSnd_d]
  simp only [map_neg, neg_neg]
  simp only [eqToHom_hom_apply_trans]
  rw [← quotientOriginalMorphismElement_comp, quotientOriginalMorphismElement_dgMappingCoconeFst]
  have hassoc := quotientCompose_assoc_cast' F C K L (-1) 1 0 (0 + 1) 0 0
    (show (1 : ℤ) + 0 = 0 + 1 by omega) (neg_add_cancel (1 : ℤ))
    (by omega) (add_zero (0 : ℤ))
    (quotientShiftFromNegOne C) (quotientConeFst f) (quotientOriginalMorphismElement f)
  exact hassoc

theorem quotientCoconeInl_comp_fst {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCompose (quotientCoconeInl f)
      (quotientOriginalMorphismElement (dgMappingCoconeFst f)) =
    quotientIdentityElement K := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  rw [quotientOriginalMorphismElement_dgMappingCoconeFst]
  unfold quotientCoconeInl quotientCompose
  have h1 := quotientCompose_assoc_cast' K F C K 0 (-1) 1 0 (-1) 0
    (neg_add_cancel 1) (Int.zero_add (-1)) (add_zero 0) (neg_add_cancel 1)
    ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
      (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
    (quotientShiftFromNegOne C) (quotientConeFst f)
  have h2 := quotientCompose_assoc_cast' K C F C (-1) 1 (-1) 0 0 (-1)
    (add_neg_cancel 1) (neg_add_cancel 1) (add_zero (-1)) (Int.zero_add (-1))
    (quotientConeInl f) (quotientShiftToNegOne C) (quotientShiftFromNegOne C)
  change quotientCompositionMap K F K 0 0
      ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
        (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
      ((eqToHom (congrArg (quotientGradedModule F K) (neg_add_cancel 1))).hom
        (quotientCompositionMap F C K (-1) 1 (quotientShiftFromNegOne C) (quotientConeFst f))) =
    quotientCompositionMap K C K (-1) 1
      ((eqToHom (congrArg (quotientGradedModule K C) (Int.zero_add (-1)))).hom
        (quotientCompositionMap K F C 0 (-1)
          ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
            (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
          (quotientShiftFromNegOne C)))
      (quotientConeFst f) at h1
  have hsf := quotientShiftToNegOne_comp_from C
  unfold quotientCompose at hsf
  rw [h1, ← h2, hsf, quotientCompositionMap_right_unit]
  exact quotientConeInl_comp_fst f

theorem quotientCoconeInr_comp_fst {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCompose (quotientCoconeInr f)
      (quotientOriginalMorphismElement (dgMappingCoconeFst f)) = 0 := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  rw [quotientOriginalMorphismElement_dgMappingCoconeFst]
  unfold quotientCoconeInr quotientCompose
  rw [LinearMap.map_neg, LinearMap.neg_apply]
  have h1 := quotientCompose_assoc_cast' L F C K 1 (-1) 1 0 0 1
    (neg_add_cancel 1) (add_neg_cancel 1) (add_zero 1) (Int.zero_add 1)
    ((eqToHom (congrArg (quotientGradedModule L F) (Int.zero_add 1))).hom
      (quotientCompositionMap L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)))
    (quotientShiftFromNegOne C) (quotientConeFst f)
  have h2 := quotientCompose_assoc_cast' L C F C 0 1 (-1) 0 1 0
    (add_neg_cancel 1) (Int.zero_add 1) (add_zero 0) (add_neg_cancel 1)
    (quotientConeInr f) (quotientShiftToNegOne C) (quotientShiftFromNegOne C)
  change quotientCompositionMap L F K 1 0
      ((eqToHom (congrArg (quotientGradedModule L F) (Int.zero_add 1))).hom
        (quotientCompositionMap L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)))
      ((eqToHom (congrArg (quotientGradedModule F K) (neg_add_cancel 1))).hom
        (quotientCompositionMap F C K (-1) 1 (quotientShiftFromNegOne C) (quotientConeFst f))) =
    quotientCompositionMap L C K 0 1
      ((eqToHom (congrArg (quotientGradedModule L C) (add_neg_cancel 1))).hom
        (quotientCompositionMap L F C 1 (-1)
          ((eqToHom (congrArg (quotientGradedModule L F) (Int.zero_add 1))).hom
            (quotientCompositionMap L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)))
          (quotientShiftFromNegOne C)))
      (quotientConeFst f) at h1
  have hsf := quotientShiftToNegOne_comp_from C
  unfold quotientCompose at hsf
  rw [h1, ← h2, hsf, quotientCompositionMap_right_unit]
  change - (quotientCompose (quotientConeInr f) (quotientConeFst f)) = 0
  rw [quotientConeInr_comp_fst f, neg_zero]

theorem quotientCoconeInl_comp_nullhomotopy {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCompose (quotientCoconeInl f) (quotientCoconeNullhomotopy f) = 0 := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  unfold quotientCoconeInl quotientCoconeNullhomotopy quotientCompose
  rw [map_neg]
  have h1 := quotientCompose_assoc_cast' K F C L 0 (-1) 0 (-1) (-1) (-1)
    (add_zero (-1)) (Int.zero_add (-1)) (Int.zero_add (-1)) (add_zero (-1))
    ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
      (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
    (quotientShiftFromNegOne C) (quotientConeSnd f)
  have h2 := quotientCompose_assoc_cast' K C F C (-1) 1 (-1) 0 0 (-1)
    (add_neg_cancel 1) (neg_add_cancel 1) (add_zero (-1)) (Int.zero_add (-1))
    (quotientConeInl f) (quotientShiftToNegOne C) (quotientShiftFromNegOne C)
  change quotientCompositionMap K F L 0 (-1)
      ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
        (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
      ((eqToHom (congrArg (quotientGradedModule F L) (add_zero (-1)))).hom
        (quotientCompositionMap F C L (-1) 0 (quotientShiftFromNegOne C) (quotientConeSnd f))) =
    quotientCompositionMap K C L (-1) 0
      ((eqToHom (congrArg (quotientGradedModule K C) (Int.zero_add (-1)))).hom
        (quotientCompositionMap K F C 0 (-1)
          ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
            (quotientCompositionMap K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)))
          (quotientShiftFromNegOne C)))
      (quotientConeSnd f) at h1
  have hsf := quotientShiftToNegOne_comp_from C
  unfold quotientCompose at hsf
  rw [h1, ← h2, hsf, quotientCompositionMap_right_unit]
  change - (quotientCompose (quotientConeInl f) (quotientConeSnd f)) = 0
  rw [quotientConeInl_comp_snd f, neg_zero]

theorem quotientCoconeInr_comp_nullhomotopy {K L : ComplexCategory} (f : K ⟶ L) :
    (eqToHom (congrArg (quotientGradedModule L L) (add_neg_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientCoconeInr f) (quotientCoconeNullhomotopy f)) =
    quotientIdentityElement L := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  unfold quotientCoconeInr quotientCoconeNullhomotopy quotientCompose
  simp only [LinearMap.neg_apply, map_neg, neg_neg]
  have h1 := quotientCompose_assoc_cast' L F C L 1 (-1) 0 (-1) 0 0
    (add_zero (-1)) (add_neg_cancel 1) (add_neg_cancel 1) (add_zero 0)
    ((eqToHom (congrArg (quotientGradedModule L F) (Int.zero_add 1))).hom
      (quotientCompositionMap L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)))
    (quotientShiftFromNegOne C) (quotientConeSnd f)
  have h2 := quotientCompose_assoc_cast' L C F C 0 1 (-1) 0 1 0
    (add_neg_cancel 1) (Int.zero_add 1) (add_zero 0) (add_neg_cancel 1)
    (quotientConeInr f) (quotientShiftToNegOne C) (quotientShiftFromNegOne C)
  have hsf := quotientShiftToNegOne_comp_from C
  unfold quotientCompose at hsf
  rw [h1, ← h2, hsf, quotientCompositionMap_right_unit]
  exact quotientConeInr_comp_snd f

theorem quotientCoconeFst_comp_inl_add_nullhomotopy_comp_inr {K L : ComplexCategory} (f : K ⟶ L) :
    (eqToHom (congrArg (quotientGradedModule (dgMappingCoconeObject f) (dgMappingCoconeObject f))
      (add_zero (0 : ℤ)))).hom
      (quotientCompose (quotientOriginalMorphismElement (dgMappingCoconeFst f))
        (quotientCoconeInl f)) +
    (eqToHom (congrArg (quotientGradedModule (dgMappingCoconeObject f) (dgMappingCoconeObject f))
      (neg_add_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientCoconeNullhomotopy f) (quotientCoconeInr f)) =
    quotientIdentityElement (dgMappingCoconeObject f) := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  rw [quotientOriginalMorphismElement_dgMappingCoconeFst]
  unfold quotientCoconeInl quotientCoconeNullhomotopy quotientCoconeInr quotientCompose
  simp only [LinearMap.neg_apply, map_neg, neg_neg]
  have h1 := quotientCompose_assoc_cast' F K C F 0 (-1) 1 0 (-1) 0
    (neg_add_cancel 1) (Int.zero_add (-1)) (add_zero 0) (neg_add_cancel 1)
    ((eqToHom (congrArg (quotientGradedModule F K) (neg_add_cancel 1))).hom
      (quotientCompositionMap F C K (-1) 1 (quotientShiftFromNegOne C) (quotientConeFst f)))
    (quotientConeInl f) (quotientShiftToNegOne C)
  have h1b := quotientCompose_assoc_cast' F C K C (-1) 1 (-1) 0 0 (-1)
    (add_neg_cancel 1) (neg_add_cancel 1) (add_zero (-1)) (Int.zero_add (-1))
    (quotientShiftFromNegOne C) (quotientConeFst f) (quotientConeInl f)
  have h2 := quotientCompose_assoc_cast' F L C F (-1) 0 1 1 (-1) 0
    (Int.zero_add 1) (add_zero (-1)) (neg_add_cancel 1) (neg_add_cancel 1)
    ((eqToHom (congrArg (quotientGradedModule F L) (add_zero (-1)))).hom
      (quotientCompositionMap F C L (-1) 0 (quotientShiftFromNegOne C) (quotientConeSnd f)))
    (quotientConeInr f) (quotientShiftToNegOne C)
  have h2b := quotientCompose_assoc_cast' F C L C (-1) 0 0 0 (-1) (-1)
    (add_zero 0) (add_zero (-1)) (add_zero (-1)) (add_zero (-1))
    (quotientShiftFromNegOne C) (quotientConeSnd f) (quotientConeInr f)
  rw [h1, ← h1b, h2, ← h2b, ← map_add, ← LinearMap.add_apply, ← map_add,
    ← map_add, ← map_add]
  have hid := quotientConeFst_comp_inl_add_snd_comp_inr f
  unfold quotientCompose at hid
  change (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel (1 : ℤ)))).hom
      (quotientCompositionMap F C F (-1) 1
        ((eqToHom (congrArg (quotientGradedModule F C) (add_zero (-1 : ℤ)))).hom
          (quotientCompositionMap F C C (-1) 0 (quotientShiftFromNegOne C)
            ((eqToHom (congrArg (quotientGradedModule C C) (add_neg_cancel 1))).hom
                (quotientCompositionMap C K C 1 (-1) (quotientConeFst f) (quotientConeInl f)) +
              (eqToHom (congrArg (quotientGradedModule C C) (add_zero 0))).hom
                (quotientCompositionMap C L C 0 0 (quotientConeSnd f) (quotientConeInr f)))))
        (quotientShiftToNegOne C)) = _
  rw [hid, quotientCompositionMap_right_unit]
  exact quotientShiftFromNegOne_comp_to C

/-! ### Part 2: Dual (covariant / maps-in) enriched pullback universal property for `Cone(f)[-1]` -/

/-- Nullhomotopy of the composite postcomposition `(dgMappingCoconeFst f)_* ≫ f_*` on
`quotientCoefficientCochainComplex`, given at degree `n` by `· ≫ quotientCoconeNullhomotopy f`. -/
def quotientMappingCoconePostcompositionNullhomotopy
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    Homotopy
      (quotientDGPostcomposition T (dgMappingCoconeFst f) ≫ quotientDGPostcomposition T f)
      0 where
  hom n m :=
    if h : m = n - 1 then
      ModuleCat.ofHom
        (quotientLinearMapChangeScalars
          { toFun := fun α ↦
              (eqToHom (congrArg (quotientGradedModule T L)
                (show n + (-1 : ℤ) = m by omega))).hom
                (quotientCompositionMap T (dgMappingCoconeObject f) L n (-1) α
                  (quotientCoconeNullhomotopy f))
            map_add' := fun a b ↦ by simp
            map_smul' := fun r a ↦ by
              have h1 := (quotientCompositionMap T (dgMappingCoconeObject f) L n (-1)).map_smul r a
              have h2 := congrArg (fun g ↦ g (quotientCoconeNullhomotopy f)) h1
              simp only [RingHom.id_apply] at h2 ⊢
              rw [h2]
              have h3 : (r • (quotientCompositionMap T (dgMappingCoconeObject f) L n (-1) a))
                  (quotientCoconeNullhomotopy f) =
                r • ((quotientCompositionMap T (dgMappingCoconeObject f) L n (-1) a)
                  (quotientCoconeNullhomotopy f)) := rfl
              rw [h3]
              have h4 := Int.cast_smul_eq_zsmul ℤ r
                ((eqToHom (congrArg (quotientGradedModule T L)
                  (show n + (-1 : ℤ) = m by omega))).hom
                  ((quotientCompositionMap T (dgMappingCoconeObject f) L n (-1) a)
                    (quotientCoconeNullhomotopy f)))
              rw [Int.cast_id] at h4
              exact (map_zsmul (eqToHom (congrArg (quotientGradedModule T L)
                (show n + (-1 : ℤ) = m by omega))).hom.toAddMonoidHom r _).trans h4.symm })
    else 0
  zero n m hnm := by
    dsimp [ComplexShape.up] at hnm
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  comm n := by
    have hrel_prev : (ComplexShape.up ℤ).Rel (n - 1) n := by dsimp; omega
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by rfl),
      prevD_eq _ hrel_prev]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let F := dgMappingCoconeObject f
    let α0 : quotientGradedModule T F n := α.down
    have hd_prev : ∀ (m k : ℤ) (hmk : m + 1 = k),
        (quotientCoefficientCochainComplex T L).d m k =
          (quotientCoefficientCochainComplex T L).d m (m + 1) ≫
            eqToHom (congrArg (quotientCoefficientCochainComplex T L).X hmk) := by
      intro m k hmk
      subst hmk
      simp
    have heqToHom_down : ∀ (a b : ℤ) (hab : a = b) (x : (quotientCoefficientCochainComplex T L).X a),
        ((eqToHom (congrArg (quotientCoefficientCochainComplex T L).X hab)).hom x).down =
          (eqToHom (congrArg (quotientGradedModule T L) hab)).hom x.down := by
      intro a b hab x
      subst hab
      rfl
    rw [quotientDGPostcomposition_comp, hd_prev (n - 1) n (by omega),
      quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      HomologicalComplex.zero_f_apply, add_zero]
    split_ifs with h1
    · rw [show ∀ (x y : (quotientCoefficientCochainComplex T L).X n), (x + y).down = x.down + y.down
        from fun _ _ ↦ rfl, heqToHom_down]
      change (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
          (quotientCompositionMap T F L n 0 α0
            (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f))) =
        (eqToHom (congrArg (quotientGradedModule T L) (show (n + 1) + (-1 : ℤ) = n by omega))).hom
          (quotientCompositionMap T F L (n + 1) (-1)
            ((quotientTotalDifferential T F n).hom α0) (quotientCoconeNullhomotopy f)) +
        (eqToHom (congrArg (quotientGradedModule T L) (show (n - 1) + 1 = n by omega))).hom
          ((quotientTotalDifferential T L (n - 1)).hom
            ((eqToHom (congrArg (quotientGradedModule T L) (show n + (-1 : ℤ) = n - 1 by omega))).hom
              (quotientCompositionMap T F L n (-1) α0 (quotientCoconeNullhomotopy f))))
      have hcomm := congrArg (fun g ↦ g.hom
          (quotientCompositionMap T F L n (-1) α0 (quotientCoconeNullhomotopy f)))
        (quotientTotalDifferential_eqToHom T L (show n + (-1 : ℤ) = n - 1 by omega))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      rw [← hcomm]
      have hleib := quotientCompositionMap_d T F L n (-1) α0 (quotientCoconeNullhomotopy f)
      simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
        neg_zsmul, one_zsmul] at hleib
      rw [hleib, map_add, map_add, map_neg, map_neg]
      simp only [eqToHom_hom_apply_trans]
      rw [add_comm
        ((eqToHom (congrArg (quotientGradedModule T L) (show n + (-1 + 1 : ℤ) = n by omega))).hom
          (quotientCompositionMap T F L n (-1 + 1) α0
            ((quotientTotalDifferential F L (-1)).hom (quotientCoconeNullhomotopy f)))),
        ← add_assoc, add_neg_cancel, zero_add]
      rw [← quotientCoconeNullhomotopy_d f]
      have hcast :
          (eqToHom (congrArg (quotientGradedModule F L) (neg_add_cancel (1 : ℤ)))).hom
            ((quotientTotalDifferential F L (-1)).hom (quotientCoconeNullhomotopy f)) =
          (quotientTotalDifferential F L (-1)).hom (quotientCoconeNullhomotopy f) := by
        rfl
      rw [hcast]
      rfl
      · omega
    · exact absurd (show n = (n + 1) - 1 by omega) h1

/-- The cochain path object of `quotientCoefficientCochainComplex T L`. -/
abbrev quotientPostcompositionPathObject (T L : ComplexCategory) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  (quotientCoefficientCochainComplex T L).pathObject

/-- The map `C(T, K) ⟶ C(T, L) × C(T, L)` given by `(f_*, 0)`. -/
def quotientPostcompositionZeroEndpoints
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T K ⟶
      quotientCoefficientCochainComplex T L ⨯ quotientCoefficientCochainComplex T L :=
  Limits.prod.lift (quotientDGPostcomposition T f) 0

/-- The endpoint evaluation map `Path(C(T, L)) ⟶ C(T, L) × C(T, L)`. -/
def quotientPostcompositionPathEndpoints (T L : ComplexCategory) :
    quotientPostcompositionPathObject T L ⟶
      quotientCoefficientCochainComplex T L ⨯ quotientCoefficientCochainComplex T L :=
  Limits.prod.lift
    (HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex T L))
    (HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex T L))

/-- The path-fiber pullback of `quotientDGPostcomposition T f` against `0`. -/
abbrev quotientPostcompositionPathFiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  Limits.pullback (quotientPostcompositionZeroEndpoints T f)
    (quotientPostcompositionPathEndpoints T L)

theorem quotientPostcompositionPathFiber_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
        (quotientPostcompositionPathEndpoints T L))
      (Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
        (quotientPostcompositionPathEndpoints T L))
      (quotientPostcompositionZeroEndpoints T f)
      (quotientPostcompositionPathEndpoints T L) :=
  IsPullback.of_hasPullback _ _

/-- The path-object lift of the quotient mapping-cocone nullhomotopy. -/
def quotientMappingCoconeHomToPathObject
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T (dgMappingCoconeObject f) ⟶
      quotientPostcompositionPathObject T L :=
  HomologicalComplex.pathObject.lift
    (quotientDGPostcomposition T (dgMappingCoconeFst f) ≫ quotientDGPostcomposition T f)
    0
    (quotientMappingCoconePostcompositionNullhomotopy T f)

/-- The canonical comparison morphism from `quotientCoefficientCochainComplex T (Cone(f)[-1])`
to the path-fiber pullback of `f_*`. -/
def quotientMappingCoconeHomToPathFiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T (dgMappingCoconeObject f) ⟶
      quotientPostcompositionPathFiber T f :=
  Limits.pullback.lift
    (quotientDGPostcomposition T (dgMappingCoconeFst f))
    (quotientMappingCoconeHomToPathObject T f)
    (by
      apply Limits.prod.hom_ext
      · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
          quotientMappingCoconeHomToPathObject]
      · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
          quotientMappingCoconeHomToPathObject])

private def quotientPathObjectHomotopyCoord
    (C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ) (n : ℤ) :
    C.pathObject.X n ⟶ C.X (n - 1) := by
  letI : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  exact (HomologicalComplex.cylinder.inlX C.op (n - 1) n (by simp)).unop

private theorem quotientPathObject_lift_homotopyCoord
    {A C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    (f g : A ⟶ C) (h : Homotopy f g) (n : ℤ) :
    (HomologicalComplex.pathObject.lift f g h).f n ≫
        quotientPathObjectHomotopyCoord C n =
      h.hom n (n - 1) := by
  let : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  apply Quiver.Hom.op_inj
  simp [HomologicalComplex.pathObject.lift, quotientPathObjectHomotopyCoord,
    HomologicalComplex.cylinder.inlX, HomologicalComplex.cylinder.desc,
    HomologicalComplex.homotopyCofiber.inlX_desc_f,
    Homotopy.trans, Homotopy.ofEq, Homotopy.equivSubZero]

private theorem quotientPathObject_X_hom_ext'
    (C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ) (n : ℤ)
    {A : ModuleCat.{1} QuotientCoefficientRing} {x y : A ⟶ C.pathObject.X n}
    (hc : x ≫ quotientPathObjectHomotopyCoord C n =
      y ≫ quotientPathObjectHomotopyCoord C n)
    (h₀ : x ≫ (HomologicalComplex.pathObject.π₀ C).f n =
      y ≫ (HomologicalComplex.pathObject.π₀ C).f n)
    (h₁ : x ≫ (HomologicalComplex.pathObject.π₁ C).f n =
      y ≫ (HomologicalComplex.pathObject.π₁ C).f n) :
    x = y := by
  let : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  apply Quiver.Hom.op_inj
  dsimp [HomologicalComplex.pathObject, quotientPathObjectHomotopyCoord] at *
  apply HomologicalComplex.homotopyCofiber.ext_from_X
  · exact congrArg Quiver.Hom.op hc
  · rw [← cancel_epi (HomologicalComplex.biprodXIso C.op C.op n).inv]
    apply Limits.biprod.hom_ext'
    · simp only [HomologicalComplex.inl_biprodXIso_inv_assoc]
      simpa [HomologicalComplex.pathObject.π₀,
          HomologicalComplex.cylinder.ι₀, HomologicalComplex.homotopyCofiber.inr,
          HomologicalComplex.pathObject, Category.assoc] using
        congrArg Quiver.Hom.op h₀
    · simp only [HomologicalComplex.inr_biprodXIso_inv_assoc]
      simpa [HomologicalComplex.pathObject.π₁,
          HomologicalComplex.cylinder.ι₁, HomologicalComplex.homotopyCofiber.inr,
          HomologicalComplex.pathObject, Category.assoc] using
        congrArg Quiver.Hom.op h₁

private def quotientModuleElementHom'
    {M : ModuleCat.{1} QuotientCoefficientRing} (x : M) :
    ModuleCat.of QuotientCoefficientRing QuotientCoefficientRing ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton QuotientCoefficientRing M x)

private theorem quotientModuleElementHom'_injective
    {M : ModuleCat.{1} QuotientCoefficientRing} {x y : M}
    (h : quotientModuleElementHom' x = quotientModuleElementHom' y) : x = y := by
  have h1 := congrArg (fun f ↦ f.hom (1 : QuotientCoefficientRing)) h
  simpa [quotientModuleElementHom'] using h1

private theorem quotientModuleElementHom'_comp
    {M N : ModuleCat.{1} QuotientCoefficientRing} (f : M ⟶ N) (x : M) :
    quotientModuleElementHom' x ≫ f = quotientModuleElementHom' (f.hom x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  simp [quotientModuleElementHom']

/-- Degreewise linear equivalence between `quotientCoefficientCochainComplex T (Cone(f)[-1])`
and the path-fiber pullback of `f_*`. -/
def quotientMappingCoconeHomToPathFiberLinearEquiv
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) (n : ℤ) :
    (quotientCoefficientCochainComplex T (dgMappingCoconeObject f)).X n ≃ₗ[QuotientCoefficientRing]
      (quotientPostcompositionPathFiber T f).X n where
  toFun α := ((quotientMappingCoconeHomToPathFiber T f).f n).hom α
  map_add' α β := ((quotientMappingCoconeHomToPathFiber T f).f n).hom.map_add α β
  map_smul' r α := ((quotientMappingCoconeHomToPathFiber T f).f n).hom.map_smul r α
  invFun x :=
    let β := ((Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
      (quotientPostcompositionPathEndpoints T L)).f n).hom x
    let h := ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
      (quotientPostcompositionPathEndpoints T L)).f n ≫
      quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom x
    ULift.up
      ((eqToHom (congrArg (quotientGradedModule T (dgMappingCoconeObject f))
        (Int.add_zero n))).hom
        (quotientCompose β.down (quotientCoconeInl f)) +
      (eqToHom (congrArg (quotientGradedModule T (dgMappingCoconeObject f))
        (show (n - 1) + 1 = n by omega))).hom
        (quotientCompose h.down (quotientCoconeInr f)))
  left_inv α := by
    apply ULift.down_injective
    let F := dgMappingCoconeObject f
    have hfst_eq :
        ((Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
          (quotientPostcompositionPathEndpoints T L)).f n).hom
            (((quotientMappingCoconeHomToPathFiber T f).f n).hom α) =
        ULift.up ((eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
          (quotientCompose α.down (quotientOriginalMorphismElement (dgMappingCoconeFst f)))) := by
      have h := congrArg (fun z ↦ (z.f n).hom α)
        (Limits.pullback.lift_fst
          (f := quotientPostcompositionZeroEndpoints T f)
          (g := quotientPostcompositionPathEndpoints T L)
          (quotientDGPostcomposition T (dgMappingCoconeFst f))
          (quotientMappingCoconeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]))
      exact h
    have hsnd_eq :
        (((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
          (quotientPostcompositionPathEndpoints T L)).f n ≫
          quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom
            (((quotientMappingCoconeHomToPathFiber T f).f n).hom α)) =
        ULift.up ((eqToHom (congrArg (quotientGradedModule T L)
          (show n + (-1 : ℤ) = n - 1 by omega))).hom
          (quotientCompose α.down (quotientCoconeNullhomotopy f))) := by
      have h := congrArg (fun z ↦ (z.f n ≫
          quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom α)
        (Limits.pullback.lift_snd
          (f := quotientPostcompositionZeroEndpoints T f)
          (g := quotientPostcompositionPathEndpoints T L)
          (quotientDGPostcomposition T (dgMappingCoconeFst f))
          (quotientMappingCoconeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]))
      change ((quotientMappingCoconeHomToPathFiber T f ≫
          Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L)).f n ≫
          quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom α = _
      unfold quotientMappingCoconeHomToPathFiber
      rw [h]
      unfold quotientMappingCoconeHomToPathObject
      rw [quotientPathObject_lift_homotopyCoord]
      unfold quotientMappingCoconePostcompositionNullhomotopy
      dsimp only
      split_ifs with h'
      · rfl
      · exact absurd rfl h'
    dsimp only
    rw [hfst_eq, hsnd_eq]
    have hterm1 := (quotientCompose_assoc_cast' T F K F n 0 0 0 n n
      (add_zero 0) (Int.add_zero n) (Int.add_zero n) (Int.add_zero n)
      α.down (quotientOriginalMorphismElement (dgMappingCoconeFst f)) (quotientCoconeInl f)).symm
    have hterm2 := (quotientCompose_assoc_cast' T F L F n (-1) 1 0 (n - 1) n
      (neg_add_cancel 1) (show n + (-1 : ℤ) = n - 1 by omega)
      (Int.add_zero n) (show (n - 1) + 1 = n by omega)
      α.down (quotientCoconeNullhomotopy f) (quotientCoconeInr f)).symm
    change (eqToHom (congrArg (quotientGradedModule T F) (Int.add_zero n))).hom
        (quotientCompositionMap T K F n 0
          ((eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
            (quotientCompositionMap T F K n 0 α.down
              (quotientOriginalMorphismElement (dgMappingCoconeFst f))))
          (quotientCoconeInl f)) +
      (eqToHom (congrArg (quotientGradedModule T F) (show (n - 1) + 1 = n by omega))).hom
        (quotientCompositionMap T L F (n - 1) 1
          ((eqToHom (congrArg (quotientGradedModule T L) (show n + (-1 : ℤ) = n - 1 by omega))).hom
            (quotientCompositionMap T F L n (-1) α.down (quotientCoconeNullhomotopy f)))
          (quotientCoconeInr f)) = α.down
    rw [hterm1, hterm2, ← map_add, ← map_add]
    have hid := quotientCoconeFst_comp_inl_add_nullhomotopy_comp_inr f
    change (eqToHom (congrArg (quotientGradedModule T F) (Int.add_zero n))).hom
        (quotientCompositionMap T F F n 0 α.down
          ((eqToHom (congrArg (quotientGradedModule F F) (add_zero (0 : ℤ)))).hom
              (quotientCompose (quotientOriginalMorphismElement (dgMappingCoconeFst f))
                (quotientCoconeInl f)) +
            (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel (1 : ℤ)))).hom
              (quotientCompose (quotientCoconeNullhomotopy f) (quotientCoconeInr f)))) = α.down
    rw [hid]
    exact quotientCompositionMap_right_unit T F n α.down
  right_inv x := by
    let F := dgMappingCoconeObject f
    let β := ((Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
      (quotientPostcompositionPathEndpoints T L)).f n).hom x
    let h := ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
      (quotientPostcompositionPathEndpoints T L)).f n ≫
      quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom x
    let β0 : quotientGradedModule T K n := β.down
    let h0 : quotientGradedModule T L (n - 1) := h.down
    let z : (quotientCoefficientCochainComplex T F).X n :=
      ULift.up
        ((eqToHom (congrArg (quotientGradedModule T F) (Int.add_zero n))).hom
          (quotientCompose β0 (quotientCoconeInl f)) +
        (eqToHom (congrArg (quotientGradedModule T F) (show (n - 1) + 1 = n by omega))).hom
          (quotientCompose h0 (quotientCoconeInr f)))
    change ((quotientMappingCoconeHomToPathFiber T f).f n).hom z = x
    apply quotientModuleElementHom'_injective
    let hpb := (quotientPostcompositionPathFiber_isPullback T f).map
      (HomologicalComplex.eval (ModuleCat.{1} QuotientCoefficientRing) (ComplexShape.up ℤ) n)
    have hfst :
        ((Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
          (quotientPostcompositionPathEndpoints T L)).f n).hom
            (((quotientMappingCoconeHomToPathFiber T f).f n).hom z) = β := by
      have hf := congrArg (fun q ↦ (q.f n).hom z)
        (Limits.pullback.lift_fst
          (f := quotientPostcompositionZeroEndpoints T f)
          (g := quotientPostcompositionPathEndpoints T L)
          (quotientDGPostcomposition T (dgMappingCoconeFst f))
          (quotientMappingCoconeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]
            · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                quotientMappingCoconeHomToPathObject]))
      change ((quotientMappingCoconeHomToPathFiber T f ≫
          Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L)).f n).hom z = β
      unfold quotientMappingCoconeHomToPathFiber
      rw [hf]
      apply ULift.down_injective
      change (eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
          (quotientCompositionMap T F K n 0 z.down
            (quotientOriginalMorphismElement (dgMappingCoconeFst f))) = β0
      dsimp only [z]
      rw [map_add, LinearMap.add_apply, map_add]
      dsimp only [quotientCompose]
      rw [← quotientCompose_assoc_cast' T K F K n 0 0 0 n n
          (add_zero 0) (Int.add_zero n) (Int.add_zero n) (Int.add_zero n),
        ← quotientCompose_assoc_cast' T L F K (n - 1) 1 0 1 n n
          (add_zero 1) (show (n - 1) + 1 = n by omega)
          (show (n - 1) + 1 = n by omega) (Int.add_zero n)]
      change (eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
          (quotientCompositionMap T K K n 0 β0
            (quotientCompose (quotientCoconeInl f)
              (quotientOriginalMorphismElement (dgMappingCoconeFst f)))) +
        (eqToHom (congrArg (quotientGradedModule T K) (show (n - 1) + 1 = n by omega))).hom
          (quotientCompositionMap T L K (n - 1) 1 h0
            (quotientCompose (quotientCoconeInr f)
              (quotientOriginalMorphismElement (dgMappingCoconeFst f)))) = β0
      rw [quotientCoconeInl_comp_fst f, quotientCoconeInr_comp_fst f, map_zero, map_zero,
        add_zero]
      exact quotientCompositionMap_right_unit T K n β0
    apply hpb.hom_ext
    · simp only [quotientModuleElementHom'_comp]
      exact congrArg quotientModuleElementHom' hfst
    · simp only [quotientModuleElementHom'_comp]
      apply quotientPathObject_X_hom_ext'
      · rw [quotientModuleElementHom'_comp, quotientModuleElementHom'_comp]
        apply congrArg quotientModuleElementHom'
        have hs := congrArg (fun q ↦ (q.f n ≫
            quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom z)
          (Limits.pullback.lift_snd
            (f := quotientPostcompositionZeroEndpoints T f)
            (g := quotientPostcompositionPathEndpoints T L)
            (quotientDGPostcomposition T (dgMappingCoconeFst f))
            (quotientMappingCoconeHomToPathObject T f)
            (by
              apply Limits.prod.hom_ext
              · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                  quotientMappingCoconeHomToPathObject]
              · simp [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
                  quotientMappingCoconeHomToPathObject]))
        change ((quotientMappingCoconeHomToPathFiber T f ≫
            Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
              (quotientPostcompositionPathEndpoints T L)).f n ≫
            quotientPathObjectHomotopyCoord (quotientCoefficientCochainComplex T L) n).hom z = _
        unfold quotientMappingCoconeHomToPathFiber
        rw [hs]
        unfold quotientMappingCoconeHomToPathObject
        rw [quotientPathObject_lift_homotopyCoord]
        unfold quotientMappingCoconePostcompositionNullhomotopy
        dsimp only
        split_ifs with h'
        · apply ULift.down_injective
          change (eqToHom (congrArg (quotientGradedModule T L)
              (show n + (-1 : ℤ) = n - 1 by omega))).hom
              (quotientCompositionMap T F L n (-1) z.down (quotientCoconeNullhomotopy f)) = h0
          dsimp only [z]
          rw [map_add, LinearMap.add_apply, map_add]
          dsimp only [quotientCompose]
          rw [← quotientCompose_assoc_cast' T K F L n 0 (-1) (-1) n (n - 1)
              (Int.zero_add (-1)) (Int.add_zero n)
              (show n + (-1 : ℤ) = n - 1 by omega) (show n + (-1 : ℤ) = n - 1 by omega),
            ← quotientCompose_assoc_cast' T L F L (n - 1) 1 (-1) 0 n (n - 1)
              (add_neg_cancel 1) (show (n - 1) + 1 = n by omega)
              (Int.add_zero (n - 1)) (show n + (-1 : ℤ) = n - 1 by omega)]
          change (eqToHom (congrArg (quotientGradedModule T L)
              (show n + (-1 : ℤ) = n - 1 by omega))).hom
              (quotientCompositionMap T K L n (-1) β0
                (quotientCompose (quotientCoconeInl f) (quotientCoconeNullhomotopy f))) +
            (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero (n - 1)))).hom
              (quotientCompositionMap T L L (n - 1) 0 h0
                ((eqToHom (congrArg (quotientGradedModule L L) (add_neg_cancel 1))).hom
                  (quotientCompose (quotientCoconeInr f) (quotientCoconeNullhomotopy f)))) = h0
          rw [quotientCoconeInl_comp_nullhomotopy f, quotientCoconeInr_comp_nullhomotopy f,
            map_zero, map_zero, zero_add]
          exact quotientCompositionMap_right_unit T L (n - 1) h0
        · exact absurd rfl h'
      · rw [quotientModuleElementHom'_comp, quotientModuleElementHom'_comp]
        apply congrArg quotientModuleElementHom'
        have hcond :
            Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
                (quotientPostcompositionPathEndpoints T L) ≫
              quotientDGPostcomposition T f =
            Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
                (quotientPostcompositionPathEndpoints T L) ≫
              HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex T L) := by
          have h := congrArg (fun q ↦ q ≫ Limits.prod.fst)
            (Limits.pullback.condition (f := quotientPostcompositionZeroEndpoints T f)
              (g := quotientPostcompositionPathEndpoints T L))
          simpa [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
            Category.assoc] using h
        have hx := congrArg (fun q ↦ (q.f n).hom x) hcond.symm
        have hz := congrArg (fun q ↦ (q.f n).hom (((quotientMappingCoconeHomToPathFiber T f).f n).hom z))
          hcond.symm
        change ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L) ≫
          HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex T L)).f n).hom
            (((quotientMappingCoconeHomToPathFiber T f).f n).hom z) =
          ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L) ≫
          HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex T L)).f n).hom x
        rw [hz, hx]
        change ((quotientDGPostcomposition T f).f n).hom
            (((Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
              (quotientPostcompositionPathEndpoints T L)).f n).hom
                (((quotientMappingCoconeHomToPathFiber T f).f n).hom z)) =
          ((quotientDGPostcomposition T f).f n).hom β
        rw [hfst]
      · rw [quotientModuleElementHom'_comp, quotientModuleElementHom'_comp]
        apply congrArg quotientModuleElementHom'
        have hcond :
            Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
                (quotientPostcompositionPathEndpoints T L) ≫
              HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex T L) = 0 := by
          have h := congrArg (fun q ↦ q ≫ Limits.prod.snd)
            (Limits.pullback.condition (f := quotientPostcompositionZeroEndpoints T f)
              (g := quotientPostcompositionPathEndpoints T L))
          simpa [quotientPostcompositionZeroEndpoints, quotientPostcompositionPathEndpoints,
            Category.assoc] using h.symm
        have hx := congrArg (fun q ↦ (q.f n).hom x) hcond
        have hz := congrArg (fun q ↦ (q.f n).hom (((quotientMappingCoconeHomToPathFiber T f).f n).hom z))
          hcond
        change ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L) ≫
          HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex T L)).f n).hom
            (((quotientMappingCoconeHomToPathFiber T f).f n).hom z) =
          ((Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
            (quotientPostcompositionPathEndpoints T L) ≫
          HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex T L)).f n).hom x
        rw [hz, hx]
        simp

noncomputable instance quotientMappingCoconeHomToPathFiber_isIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsIso (quotientMappingCoconeHomToPathFiber T f) := by
  have : ∀ n : ℤ, IsIso ((quotientMappingCoconeHomToPathFiber T f).f n) := fun n ↦ by
    let e := (quotientMappingCoconeHomToPathFiberLinearEquiv T f n).toModuleIso
    have he : e.hom = (quotientMappingCoconeHomToPathFiber T f).f n := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      simp [e, LinearEquiv.toModuleIso, quotientMappingCoconeHomToPathFiberLinearEquiv]
    rw [← he]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Cochain-level isomorphism identifying `quotientCoefficientCochainComplex T (Cone(f)[-1])`
with the path-fiber pullback of `quotientDGPostcomposition T f`. -/
def quotientMappingCoconePathFiberIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T (dgMappingCoconeObject f) ≅
      quotientPostcompositionPathFiber T f :=
  asIso (quotientMappingCoconeHomToPathFiber T f)

/-- The enriched mapping simplicial set into a mapping cocone `Cone(f)[-1]` in
`CorrectedQuotientDGSimplicialCategory` is isomorphic to the Dold--Kan-transported path fiber. -/
def correctedQuotientDGMappingCoconePathFiberEnrichedHomIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject (dgMappingCoconeObject f)) ≅
      quotientNonpositiveDoldKanSSetFunctor.obj (quotientPostcompositionPathFiber T f) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso (quotientMappingCoconePathFiberIso T f)

def correctedQuotientDGMappingCoconePathFiberFst
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject (dgMappingCoconeObject f)) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientCoefficientCochainComplex T K) :=
  (correctedQuotientDGMappingCoconePathFiberEnrichedHomIso T f).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (quotientPostcompositionZeroEndpoints T f)
        (quotientPostcompositionPathEndpoints T L))

def correctedQuotientDGMappingCoconePathFiberSnd
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject (dgMappingCoconeObject f)) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientPostcompositionPathObject T L) :=
  (correctedQuotientDGMappingCoconePathFiberEnrichedHomIso T f).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (quotientPostcompositionZeroEndpoints T f)
        (quotientPostcompositionPathEndpoints T L))

/-- **Dual (covariant / maps-in) enriched universal property of mapping-cocone squares in
`CorrectedQuotientDGSimplicialCategory`**: for every bounded-complex morphism `f : K ⟶ L` and
test object `T`, the enriched mapping simplicial set `Map(T, Cone(f)[-1])` in the corrected
Drinfeld quotient is the strict pullback of the Dold--Kan-transported cochain path-fiber diagram
`(f_*, 0) : Map(T, K) ⟶ Map(T, L) × Map(T, L)` along
`(π₀, π₁) : Path(Map(T, L)) ⟶ Map(T, L) × Map(T, L)`. -/
theorem correctedQuotientDGMappingCoconeEnrichedHom_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (correctedQuotientDGMappingCoconePathFiberFst T f)
      (correctedQuotientDGMappingCoconePathFiberSnd T f)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionZeroEndpoints T f))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionPathEndpoints T L)) := by
  apply (quotientNonpositiveDoldKanSSet_map_isPullback
    (quotientPostcompositionPathFiber_isPullback T f)).of_iso'
    (correctedQuotientDGMappingCoconePathFiberEnrichedHomIso T f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

/-! ### Part 2B: Mapping-cocone fiber square in `correctedQuotientDGQCat` and simultaneous
fiber/cofiber representation -/

/-- The enriched mapping-space path in `CorrectedQuotientDGSimplicialCategory` from the zero
morphism `0 : Cone(f)[-1] ⟶ L` to the composite `dgMappingCoconeFst f ≫ f`, realized via
Dold--Kan from `quotientCoconeNullhomotopy f`. -/
def correctedQuotientDGMappingCoconeNullhomotopyPath
    {K L : ComplexCategory} (f : K ⟶ L) :
    SSet.Edge
      (SimplicialCategory.homEquiv'
        (correctedQuotientDGObject (dgMappingCoconeObject f))
        (correctedQuotientDGObject L)
        (correctedQuotientDGMorphism (0 : dgMappingCoconeObject f ⟶ L)))
      ((SimplicialCategory.sHomComp
        (correctedQuotientDGObject (dgMappingCoconeObject f))
        (correctedQuotientDGObject K)
        (correctedQuotientDGObject L)).app (op ⦋0⦌)
          (SimplicialCategory.homEquiv'
            (correctedQuotientDGObject (dgMappingCoconeObject f))
            (correctedQuotientDGObject K)
            (correctedQuotientDGMorphism (dgMappingCoconeFst f)),
           SimplicialCategory.homEquiv'
            (correctedQuotientDGObject K) (correctedQuotientDGObject L)
            (correctedQuotientDGMorphism f))) := by
  have htarget :
      quotientOriginalMorphismElement (0 : dgMappingCoconeObject f ⟶ L) +
          quotientDGHomotopyBoundary (dgMappingCoconeObject f) L
            (quotientCoconeNullhomotopy f) =
        quotientCompose
          (quotientOriginalMorphismElement (dgMappingCoconeFst f))
          (quotientOriginalMorphismElement f) := by
    rw [quotientOriginalMorphismElement_zero, zero_add]
    unfold quotientDGHomotopyBoundary
    have hd := quotientCoconeNullhomotopy_d f
    change (quotientTotalDifferential (dgMappingCoconeObject f) L (-1)).hom
      (quotientCoconeNullhomotopy f) =
      quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f) at hd
    rw [hd, quotientOriginalMorphismElement_comp]
  let e := quotientDGHomotopyEdgeTo (dgMappingCoconeObject f) L
    (quotientOriginalMorphismElement (0 : dgMappingCoconeObject f ⟶ L))
    (quotientCompose
      (quotientOriginalMorphismElement (dgMappingCoconeFst f))
      (quotientOriginalMorphismElement f))
    (quotientOriginalMorphismElement_closed (0 : dgMappingCoconeObject f ⟶ L))
    (quotientCompose_closed (dgMappingCoconeObject f) K L
      (quotientOriginalMorphismElement (dgMappingCoconeFst f))
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement_closed (dgMappingCoconeFst f))
      (quotientOriginalMorphismElement_closed f))
    (quotientCoconeNullhomotopy f)
    htarget
  refine SSet.Edge.castEndpoints ?_ ?_ e
  · exact correctedQuotientDGMorphismOfClosed_homEquiv (dgMappingCoconeObject f) L
      (quotientOriginalMorphismElement (0 : dgMappingCoconeObject f ⟶ L))
      (quotientOriginalMorphismElement_closed (0 : dgMappingCoconeObject f ⟶ L))
  · exact correctedQuotientDG_homEquiv_comp (dgMappingCoconeObject f) K L
      (quotientOriginalMorphismElement (dgMappingCoconeFst f))
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement_closed (dgMappingCoconeFst f))
      (quotientOriginalMorphismElement_closed f)

/-- Upper coherent triangle data `Cone(f)[-1] --fst--> K --f--> L` with long edge
`0 : Cone(f)[-1] ⟶ L` in `CorrectedQuotientDGSimplicialCategory`. -/
def correctedQuotientDGMappingCoconeUpperTriangleData
    {K L : ComplexCategory} (f : K ⟶ L) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject (dgMappingCoconeObject f)
  X₁ := correctedQuotientDGObject K
  X₂ := correctedQuotientDGObject L
  f₀₁ := correctedQuotientDGMorphism (dgMappingCoconeFst f)
  f₁₂ := correctedQuotientDGMorphism f
  f₀₂ := correctedQuotientDGMorphism (0 : dgMappingCoconeObject f ⟶ L)
  path := correctedQuotientDGMappingCoconeNullhomotopyPath f

/-- The upper coherent `2`-simplex of the mapping-cocone fiber square in
`correctedQuotientDGQCat`. -/
def correctedQuotientDGMappingCoconeUpperSimplex {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingCoconeUpperTriangleData f)

theorem correctedQuotientDGMappingCoconeUpperSimplex_delta_one
    {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGQCat.obj.δ (1 : Fin 3)
        (correctedQuotientDGMappingCoconeUpperSimplex f) =
      TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphism (0 : dgMappingCoconeObject f ⟶ L)) :=
  TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingCoconeUpperTriangleData f)

/-- The explicit mapping-cocone fiber square diagram `SquareShape ⟶ correctedQuotientDGQCat.obj`
for any bounded-complex morphism `f : K ⟶ L`:
```
Cone(f)[-1] --fst--> K
     |               |
     0               f
     v               v
     0 ------0-----> L
```
-/
def correctedQuotientDGMappingCoconeSquareDiagram {K L : ComplexCategory} (f : K ⟶ L) :
    SquareShape.{1} ⟶ correctedQuotientDGQCat.obj :=
  squareDiagramOfTriangles
    (correctedQuotientDGMappingCoconeUpperSimplex f)
    (correctedQuotientDGZeroFactorSimplex (dgMappingCoconeObject f) L)
    ((correctedQuotientDGMappingCoconeUpperSimplex_delta_one f).trans
      (correctedQuotientDGZeroFactorSimplex_delta_one (dgMappingCoconeObject f) L).symm)

/-- The explicit mapping-cocone fiber square as a vertex of the square functor quasicategory
`functorQCat SquareShape correctedQuotientDGQCat _`. -/
def correctedQuotientDGMappingCoconeSquare {K L : ComplexCategory} (f : K ⟶ L) :
    (functorQCat SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  squareVertexOfTriangles correctedQuotientDGQCat
    (correctedQuotientDGMappingCoconeUpperSimplex f)
    (correctedQuotientDGZeroFactorSimplex (dgMappingCoconeObject f) L)
    ((correctedQuotientDGMappingCoconeUpperSimplex_delta_one f).trans
      (correctedQuotientDGZeroFactorSimplex_delta_one (dgMappingCoconeObject f) L).symm)

theorem correctedQuotientDGMappingCoconeSquare_pullback_left
    {K L : ComplexCategory} (f : K ⟶ L) :
    pullbackCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingCoconeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism f)) := by
  rw [correctedQuotientDGMappingCoconeSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingCoconeUpperTriangleData f)

theorem correctedQuotientDGMappingCoconeSquare_pullback_right
    {K L : ComplexCategory} (f : K ⟶ L) :
    pullbackCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingCoconeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (0 : (0 : ComplexCategory) ⟶ L))) := by
  rw [correctedQuotientDGMappingCoconeSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData (dgMappingCoconeObject f) L)

theorem correctedQuotientDGMappingCoconeSquare_pushout_left
    {K L : ComplexCategory} (f : K ⟶ L) :
    pushoutCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingCoconeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgMappingCoconeFst f))) := by
  rw [correctedQuotientDGMappingCoconeSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingCoconeUpperTriangleData f)

theorem correctedQuotientDGMappingCoconeSquare_pushout_right
    {K L : ComplexCategory} (f : K ⟶ L) :
    pushoutCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingCoconeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (0 : dgMappingCoconeObject f ⟶ (0 : ComplexCategory)))) := by
  rw [correctedQuotientDGMappingCoconeSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData (dgMappingCoconeObject f) L)

/-- Canonical degree-`(+1)` shift cochain `M[+1] ⟶ M`. -/
def dgShiftFromPosOneCochain (M : ComplexCategory) :
    CochainComplex.HomComplex.Cochain (dgEnrichedShiftObject M 1).obj M.obj 1 :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    (M.obj.shiftFunctorObjXIso 1 p q (by omega)).hom

@[simp]
theorem dgShiftFromPosOneCochain_v (M : ComplexCategory) (p q : ℤ) (hpq : p + 1 = q) :
    (dgShiftFromPosOneCochain M).v p q hpq =
      (M.obj.shiftFunctorObjXIso 1 p q (by omega)).hom :=
  rfl

/-- Canonical degree-`(-1)` shift cochain `M ⟶ M[+1]`. -/
def dgShiftToPosOneCochain (M : ComplexCategory) :
    CochainComplex.HomComplex.Cochain M.obj (dgEnrichedShiftObject M 1).obj (-1) :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    (M.obj.shiftFunctorObjXIso 1 q p (by omega)).inv

@[simp]
theorem dgShiftToPosOneCochain_v (M : ComplexCategory) (p q : ℤ) (hpq : p + (-1) = q) :
    (dgShiftToPosOneCochain M).v p q hpq =
      (M.obj.shiftFunctorObjXIso 1 q p (by omega)).inv :=
  rfl

private lemma shiftPosOne_d_hom (M : ComplexCategory) (p q p' q' : ℤ)
    (hp : p' = p + 1) (hq : q' = q + 1) :
    M.obj⟦(1 : ℤ)⟧.d p q ≫ (M.obj.shiftFunctorObjXIso 1 q q' hq).hom =
      - ((M.obj.shiftFunctorObjXIso 1 p p' hp).hom ≫ M.obj.d p' q') := by
  subst hp
  subst hq
  simp only [CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_one,
    Units.smul_def, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul]
  rw [Preadditive.neg_comp]
  congr 1

private lemma shiftPosOne_d_inv (M : ComplexCategory) (p q p' q' : ℤ)
    (hp : p' = p + 1) (hq : q' = q + 1) :
    (M.obj.shiftFunctorObjXIso 1 p p' hp).inv ≫ M.obj⟦(1 : ℤ)⟧.d p q =
      - (M.obj.d p' q' ≫ (M.obj.shiftFunctorObjXIso 1 q q' hq).inv) := by
  rw [← cancel_mono (M.obj.shiftFunctorObjXIso 1 q q' hq).hom,
    Category.assoc, shiftPosOne_d_hom M p q p' q' hp hq,
    Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem dgShiftFromPosOneCochain_delta (M : ComplexCategory) :
    CochainComplex.HomComplex.δ 1 2 (dgShiftFromPosOneCochain M) = 0 := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hq : q = p + 2 := by omega
  subst hq
  rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) (dgShiftFromPosOneCochain M)
    p (p + 2) hpq (p + 1) (p + 1) (by omega) (by omega)]
  simp only [CochainComplex.HomComplex.Cochain.zero_v,
    show (2 : ℤ).negOnePow = 1 by decide, one_smul, dgShiftFromPosOneCochain_v]
  rw [shiftPosOne_d_hom M p (p + 1) (p + 1) (p + 2) (by omega) (by omega)]
  rw [add_neg_cancel]

theorem dgShiftToPosOneCochain_delta (M : ComplexCategory) :
    CochainComplex.HomComplex.δ (-1) 0 (dgShiftToPosOneCochain M) = 0 := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.δ_v (-1) 0 (by omega) (dgShiftToPosOneCochain M)
    p q hpq (q - 1) (p + 1) (by omega) (by omega)]
  simp only [CochainComplex.HomComplex.Cochain.zero_v, Int.negOnePow_zero, one_smul,
    dgShiftToPosOneCochain_v]
  have hq : q = p := by omega
  subst hq
  rw [shiftPosOne_d_inv M (q - 1) q q (q + 1) (by omega) (by omega)]
  exact neg_add_cancel _

theorem dgShiftFromPosOneCochain_comp_to (M : ComplexCategory) :
    (dgShiftFromPosOneCochain M).comp (dgShiftToPosOneCochain M) (add_neg_cancel 1) =
      CochainComplex.HomComplex.Cochain.ofHom (𝟙 (dgEnrichedShiftObject M 1).obj) := by
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_neg_cancel 1)
    p (p + 1) p (by omega) (by omega)]
  change (M.obj.shiftFunctorObjXIso 1 p (p + 1) (by omega)).hom ≫
    (M.obj.shiftFunctorObjXIso 1 p (p + 1) (by omega)).inv = 𝟙 _
  exact Iso.hom_inv_id _

theorem dgShiftToPosOneCochain_comp_from (M : ComplexCategory) :
    (dgShiftToPosOneCochain M).comp (dgShiftFromPosOneCochain M) (neg_add_cancel 1) =
      CochainComplex.HomComplex.Cochain.ofHom (𝟙 M.obj) := by
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (neg_add_cancel 1)
    p (p - 1) p (by omega) (by omega)]
  change (M.obj.shiftFunctorObjXIso 1 (p - 1) p (by omega)).inv ≫
    (M.obj.shiftFunctorObjXIso 1 (p - 1) p (by omega)).hom = 𝟙 _
  exact Iso.inv_hom_id _

def quotientShiftFromPosOne (M : ComplexCategory) :
    quotientGradedModule (dgEnrichedShiftObject M 1) M 1 :=
  quotientOriginalCochainElement (dgShiftFromPosOneCochain M)

def quotientShiftToPosOne (M : ComplexCategory) :
    quotientGradedModule M (dgEnrichedShiftObject M 1) (-1) :=
  quotientOriginalCochainElement (dgShiftToPosOneCochain M)

theorem quotientShiftFromPosOne_d (M : ComplexCategory) :
    (quotientTotalDifferential (dgEnrichedShiftObject M 1) M 1).hom
      (quotientShiftFromPosOne M) = 0 := by
  unfold quotientShiftFromPosOne
  rw [quotientOriginalCochainElement_d]
  change quotientOriginalCochainElement
    (CochainComplex.HomComplex.δ
      (F := underlyingComplex (dgEnrichedShiftObject M 1))
      (G := underlyingComplex M) 1 2 (dgShiftFromPosOneCochain M)) = 0
  rw [dgShiftFromPosOneCochain_delta]
  exact quotientOriginalCochainElement_zero _ _ _

theorem quotientShiftToPosOne_d (M : ComplexCategory) :
    (quotientTotalDifferential M (dgEnrichedShiftObject M 1) (-1)).hom
      (quotientShiftToPosOne M) = 0 := by
  unfold quotientShiftToPosOne
  rw [quotientOriginalCochainElement_d]
  change quotientOriginalCochainElement
    (CochainComplex.HomComplex.δ
      (F := underlyingComplex M)
      (G := underlyingComplex (dgEnrichedShiftObject M 1)) (-1) 0
      (dgShiftToPosOneCochain M)) = 0
  rw [dgShiftToPosOneCochain_delta]
  exact quotientOriginalCochainElement_zero _ _ _

theorem quotientShiftFromPosOne_comp_to (M : ComplexCategory) :
    (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject M 1)
        (dgEnrichedShiftObject M 1)) (add_neg_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientShiftFromPosOne M) (quotientShiftToPosOne M)) =
    quotientIdentityElement (dgEnrichedShiftObject M 1) := by
  let uM : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M 1) M).X 1 :=
    dgShiftFromPosOneCochain M
  let vM : (dgHomZModuleCochainComplex M (dgEnrichedShiftObject M 1)).X (-1) :=
    dgShiftToPosOneCochain M
  have hcomp := quotientOriginalCochainElement_comp
    (dgEnrichedShiftObject M 1) M (dgEnrichedShiftObject M 1) vM uM
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hcast := quotientGradedModule_cast_eq
    (dgEnrichedShiftObject M 1) (dgEnrichedShiftObject M 1)
    (add_neg_cancel (1 : ℤ)) (Int.add_comm (1 : ℤ) (-1))
    (quotientCompose (quotientShiftFromPosOne M) (quotientShiftToPosOne M))
  refine hcast.trans (hcomp.trans ?_)
  let c : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M 1)
      (dgEnrichedShiftObject M 1)).X 0 :=
    (dgShiftFromPosOneCochain M).comp (dgShiftToPosOneCochain M) (add_neg_cancel 1)
  change quotientOriginalCochainElement c = _
  dsimp only [c]
  rw [dgShiftFromPosOneCochain_comp_to]
  rfl

theorem quotientShiftToPosOne_comp_from (M : ComplexCategory) :
    (eqToHom (congrArg (quotientGradedModule M M) (neg_add_cancel (1 : ℤ)))).hom
      (quotientCompose (quotientShiftToPosOne M) (quotientShiftFromPosOne M)) =
    quotientIdentityElement M := by
  let uM : (dgHomZModuleCochainComplex (dgEnrichedShiftObject M 1) M).X 1 :=
    dgShiftFromPosOneCochain M
  let vM : (dgHomZModuleCochainComplex M (dgEnrichedShiftObject M 1)).X (-1) :=
    dgShiftToPosOneCochain M
  have hcomp := quotientOriginalCochainElement_comp
    M (dgEnrichedShiftObject M 1) M uM vM
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hcast := quotientGradedModule_cast_eq M M
    (neg_add_cancel (1 : ℤ)) (Int.add_comm (-1 : ℤ) 1)
    (quotientCompose (quotientShiftToPosOne M) (quotientShiftFromPosOne M))
  refine hcast.trans (hcomp.trans ?_)
  let c : (dgHomZModuleCochainComplex M M).X 0 :=
    (dgShiftToPosOneCochain M).comp (dgShiftFromPosOneCochain M) (neg_add_cancel 1)
  change quotientOriginalCochainElement c = _
  dsimp only [c]
  rw [dgShiftToPosOneCochain_comp_from]
  rfl

private lemma linearMap_zsmul_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (r : ℤ) (f : M →ₗ[ℤ] N) (x : M) : (r • f) x = r • f x := rfl

private lemma quotientCompositionMap_eqToHom_left
    (W X Y : ComplexCategory) {a b : ℤ} (c : ℤ) (hab : a = b)
    (x : quotientGradedModule W X a) (y : quotientGradedModule X Y c) :
    quotientCompositionMap W X Y b c
      ((eqToHom (congrArg (quotientGradedModule W X) hab)).hom x) y =
    (eqToHom (congrArg (quotientGradedModule W Y) (congrArg (· + c) hab))).hom
      (quotientCompositionMap W X Y a c x y) := by
  subst hab
  rfl

private def quotientShiftNegOneLeftToRightPosOneLinearMap (X Y : ComplexCategory) (n : ℤ) :
    quotientGradedModule (dgEnrichedShiftObject X (-1)) Y n →ₗ[ℤ]
      quotientGradedModule X (dgEnrichedShiftObject Y 1) n where
  toFun α :=
    n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule X (dgEnrichedShiftObject Y 1))
        (show (1 + n) + (-1 : ℤ) = n by omega))).hom
        (quotientCompose
          (quotientCompose (quotientShiftToNegOne X) α)
          (quotientShiftToPosOne Y))
  map_add' α β := by
    simp only [quotientCompose, map_add, LinearMap.add_apply]
    rw [Units.smul_def, zsmul_add, ← Units.smul_def, ← Units.smul_def]
  map_smul' r α := by
    simp only [RingHom.id_apply, quotientCompose]
    rw [LinearMap.map_smul, LinearMap.map_smul]
    have hz : (r • quotientCompositionMap X Y (dgEnrichedShiftObject Y 1) (1 + n) (-1)
        (quotientCompositionMap X (dgEnrichedShiftObject X (-1)) Y 1 n
          (quotientShiftToNegOne X) α)) (quotientShiftToPosOne Y) =
      r • (quotientCompositionMap X Y (dgEnrichedShiftObject Y 1) (1 + n) (-1)
        (quotientCompositionMap X (dgEnrichedShiftObject X (-1)) Y 1 n
          (quotientShiftToNegOne X) α) (quotientShiftToPosOne Y)) := rfl
    rw [hz, map_zsmul, Units.smul_def, Units.smul_def]
    have h2 := Int.cast_smul_eq_zsmul ℤ r
      ((n.negOnePow : ℤ) •
        (eqToHom (congrArg (quotientGradedModule X (dgEnrichedShiftObject Y 1))
          (show (1 + n) + (-1 : ℤ) = n by omega))).hom
          (quotientCompositionMap X Y (dgEnrichedShiftObject Y 1) (1 + n) (-1)
            (quotientCompositionMap X (dgEnrichedShiftObject X (-1)) Y 1 n
              (quotientShiftToNegOne X) α)
            (quotientShiftToPosOne Y)))
    rw [Int.cast_id] at h2
    rw [h2, smul_smul, smul_smul, mul_comm]

/-- Degree-`n` cochain shift adjunction map `C(X[-1], Y)^n ⟶ C(X, Y[+1])^n` given by
`α ↦ (-1)^n • (v_X ∘ α ∘ u_Y^+)`. -/
def quotientShiftNegOneLeftToRightPosOneHom (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1)) Y ⟶
      quotientCoefficientCochainComplex X (dgEnrichedShiftObject Y 1) where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientShiftNegOneLeftToRightPosOneLinearMap X Y n))
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y 1
    let α0 : quotientGradedModule X' Y n := α.down
    change (quotientTotalDifferential X Y' n).hom
        (n.negOnePow •
          (eqToHom (congrArg (quotientGradedModule X Y')
            (show (1 + n) + (-1 : ℤ) = n by omega))).hom
            (quotientCompositionMap X Y Y' (1 + n) (-1)
              (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
              (quotientShiftToPosOne Y))) =
      (n + 1).negOnePow •
        (eqToHom (congrArg (quotientGradedModule X Y')
          (show (1 + (n + 1)) + (-1 : ℤ) = n + 1 by omega))).hom
          (quotientCompositionMap X Y Y' (1 + (n + 1)) (-1)
            (quotientCompositionMap X X' Y 1 (n + 1) (quotientShiftToNegOne X)
              ((quotientTotalDifferential X' Y n).hom α0))
            (quotientShiftToPosOne Y))
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    have hcomm := congrArg (fun g ↦ g.hom
        (quotientCompositionMap X Y Y' (1 + n) (-1)
          (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
          (quotientShiftToPosOne Y)))
      (quotientTotalDifferential_eqToHom X Y' (show (1 + n) + (-1 : ℤ) = n by omega))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    have hleib1 := quotientCompositionMap_d X Y Y' (1 + n) (-1)
      (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
      (quotientShiftToPosOne Y)
    rw [quotientShiftToPosOne_d Y, map_zero, map_zero, zero_add] at hleib1
    have hleib2 := quotientCompositionMap_d X X' Y 1 n (quotientShiftToNegOne X) α0
    rw [quotientShiftToNegOne_d X, LinearMap.map_zero, LinearMap.zero_apply,
      map_zero, Units.smul_def, zsmul_zero, add_zero] at hleib2
    rw [hleib1, hleib2, Units.smul_def, Units.smul_def, map_zsmul, ← Units.smul_def,
      ← Units.smul_def, smul_smul]
    have hsign : n.negOnePow * (-1 : ℤ).negOnePow = (n + 1).negOnePow := by
      rw [Int.negOnePow_add, Int.negOnePow_neg]
    rw [hsign]
    congr 1
    rw [quotientCompositionMap_eqToHom_left]
    simp only [eqToHom_hom_apply_trans]
    omega

private def quotientShiftRightPosOneToNegOneLeftLinearMap (X Y : ComplexCategory) (n : ℤ) :
    quotientGradedModule X (dgEnrichedShiftObject Y 1) n →ₗ[ℤ]
      quotientGradedModule (dgEnrichedShiftObject X (-1)) Y n where
  toFun β :=
    n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject X (-1)) Y)
        (show (-1 + n) + 1 = n by omega))).hom
        (quotientCompose
          (quotientCompose (quotientShiftFromNegOne X) β)
          (quotientShiftFromPosOne Y))
  map_add' α β := by
    simp only [quotientCompose, map_add, LinearMap.add_apply]
    rw [Units.smul_def, zsmul_add, ← Units.smul_def, ← Units.smul_def]
  map_smul' r β := by
    simp only [RingHom.id_apply, quotientCompose]
    rw [LinearMap.map_smul, LinearMap.map_smul]
    have hz : (r • quotientCompositionMap (dgEnrichedShiftObject X (-1))
        (dgEnrichedShiftObject Y 1) Y (-1 + n) 1
        (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X (dgEnrichedShiftObject Y 1) (-1) n
          (quotientShiftFromNegOne X) β)) (quotientShiftFromPosOne Y) =
      r • (quotientCompositionMap (dgEnrichedShiftObject X (-1))
        (dgEnrichedShiftObject Y 1) Y (-1 + n) 1
        (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X (dgEnrichedShiftObject Y 1) (-1) n
          (quotientShiftFromNegOne X) β) (quotientShiftFromPosOne Y)) := rfl
    rw [hz, map_zsmul, Units.smul_def, Units.smul_def]
    have h2 := Int.cast_smul_eq_zsmul ℤ r
      ((n.negOnePow : ℤ) •
        (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject X (-1)) Y)
          (show (-1 + n) + 1 = n by omega))).hom
          (quotientCompositionMap (dgEnrichedShiftObject X (-1))
            (dgEnrichedShiftObject Y 1) Y (-1 + n) 1
            (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X
              (dgEnrichedShiftObject Y 1) (-1) n
              (quotientShiftFromNegOne X) β)
            (quotientShiftFromPosOne Y)))
    rw [Int.cast_id] at h2
    rw [h2, smul_smul, smul_smul, mul_comm]

/-- Inverse degree-`n` cochain shift adjunction map `C(X, Y[+1])^n ⟶ C(X[-1], Y)^n` given by
`β ↦ (-1)^n • (u_X ∘ β ∘ v_Y^+)`. -/
def quotientShiftRightPosOneToNegOneLeftHom (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex X (dgEnrichedShiftObject Y 1) ⟶
      quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1)) Y where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientShiftRightPosOneToNegOneLeftLinearMap X Y n))
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y 1
    let β0 : quotientGradedModule X Y' n := β.down
    change (quotientTotalDifferential X' Y n).hom
        (n.negOnePow •
          (eqToHom (congrArg (quotientGradedModule X' Y)
            (show (-1 + n) + 1 = n by omega))).hom
            (quotientCompositionMap X' Y' Y (-1 + n) 1
              (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
              (quotientShiftFromPosOne Y))) =
      (n + 1).negOnePow •
        (eqToHom (congrArg (quotientGradedModule X' Y)
          (show (-1 + (n + 1)) + 1 = n + 1 by omega))).hom
          (quotientCompositionMap X' Y' Y (-1 + (n + 1)) 1
            (quotientCompositionMap X' X Y' (-1) (n + 1) (quotientShiftFromNegOne X)
              ((quotientTotalDifferential X Y' n).hom β0))
            (quotientShiftFromPosOne Y))
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    have hcomm := congrArg (fun g ↦ g.hom
        (quotientCompositionMap X' Y' Y (-1 + n) 1
          (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
          (quotientShiftFromPosOne Y)))
      (quotientTotalDifferential_eqToHom X' Y (show (-1 + n) + 1 = n by omega))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    have hleib1 := quotientCompositionMap_d X' Y' Y (-1 + n) 1
      (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
      (quotientShiftFromPosOne Y)
    rw [quotientShiftFromPosOne_d Y, map_zero, map_zero, zero_add] at hleib1
    have hleib2 := quotientCompositionMap_d X' X Y' (-1) n (quotientShiftFromNegOne X) β0
    rw [quotientShiftFromNegOne_d X, LinearMap.map_zero, LinearMap.zero_apply,
      map_zero, Units.smul_def, zsmul_zero, add_zero] at hleib2
    rw [hleib1, hleib2, Units.smul_def, Units.smul_def, map_zsmul, ← Units.smul_def,
      ← Units.smul_def, smul_smul]
    have hsign : n.negOnePow * (1 : ℤ).negOnePow = (n + 1).negOnePow := by
      rw [Int.negOnePow_add]
    rw [hsign]
    congr 1
    rw [quotientCompositionMap_eqToHom_left]
    simp only [eqToHom_hom_apply_trans]
    omega

/-- Cochain-level shift adjunction isomorphism
`quotientCoefficientCochainComplex (X[-1]) Y ≅ quotientCoefficientCochainComplex X (Y[+1])`. -/
def quotientShiftNegOneLeftIsoRightPosOne (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1)) Y ≅
      quotientCoefficientCochainComplex X (dgEnrichedShiftObject Y 1) where
  hom := quotientShiftNegOneLeftToRightPosOneHom X Y
  inv := quotientShiftRightPosOneToNegOneLeftHom X Y
  hom_inv_id := by
    ext n α
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y 1
    let α0 : quotientGradedModule X' Y n := α.down
    change n.negOnePow •
        (eqToHom (congrArg (quotientGradedModule X' Y) (show (-1 + n) + 1 = n by omega))).hom
          (quotientCompositionMap X' Y' Y (-1 + n) 1
            (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X)
              (n.negOnePow •
                (eqToHom (congrArg (quotientGradedModule X Y')
                  (show (1 + n) + (-1 : ℤ) = n by omega))).hom
                  (quotientCompositionMap X Y Y' (1 + n) (-1)
                    (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
                    (quotientShiftToPosOne Y))))
            (quotientShiftFromPosOne Y)) = α0
    simp only [Units.smul_def, map_zsmul]
    let ev : (quotientGradedModule Y' Y 1 →ₗ[ℤ] quotientGradedModule X' Y (-1 + n + 1)) →+
        quotientGradedModule X' Y (-1 + n + 1) :=
      { toFun := fun g ↦ g (quotientShiftFromPosOne Y),
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hz := ev.map_zsmul (n.negOnePow : ℤ)
      (quotientCompositionMap X' Y' Y (-1 + n) 1
        (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X)
          ((eqToHom (congrArg (quotientGradedModule X Y')
            (show (1 + n) + (-1 : ℤ) = n by omega))).hom
            (quotientCompositionMap X Y Y' (1 + n) (-1)
              (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
              (quotientShiftToPosOne Y)))))
    dsimp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hz
    have hsq : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
      rcases Int.units_eq_one_or n.negOnePow with h | h <;> simp [h]
    rw [hz, map_zsmul, smul_smul, hsq, one_zsmul]
    have h1 := quotientCompose_assoc_cast' X' X Y' Y (-1) n 1 (n + 1) (-1 + n) n
      rfl rfl (show -1 + (n + 1) = n by omega) (show (-1 + n) + 1 = n by omega)
      (quotientShiftFromNegOne X)
      ((eqToHom (congrArg (quotientGradedModule X Y')
        (show (1 + n) + (-1 : ℤ) = n by omega))).hom
        (quotientCompositionMap X Y Y' (1 + n) (-1)
          (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
          (quotientShiftToPosOne Y)))
      (quotientShiftFromPosOne Y)
    simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] at h1
    rw [← h1]
    have h2 := quotientCompose_assoc_cast' X Y Y' Y (1 + n) (-1) 1 0 n (1 + n)
      (neg_add_cancel 1) (show (1 + n) + (-1 : ℤ) = n by omega)
      (add_zero (1 + n)) (show n + 1 = 1 + n by omega)
      (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
      (quotientShiftToPosOne Y) (quotientShiftFromPosOne Y)
    have h2' :
        quotientCompositionMap X Y' Y n 1
          ((eqToHom (congrArg (quotientGradedModule X Y')
            (show (1 + n) + (-1 : ℤ) = n by omega))).hom
            (quotientCompositionMap X Y Y' (1 + n) (-1)
              (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
              (quotientShiftToPosOne Y)))
          (quotientShiftFromPosOne Y) =
        (eqToHom (congrArg (quotientGradedModule X Y) (show 1 + n = n + 1 by omega))).hom
          (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0) := by
      have hcast := congrArg (fun z ↦
        (eqToHom (congrArg (quotientGradedModule X Y) (show 1 + n = n + 1 by omega))).hom z) h2
      have hunit :
          (eqToHom (congrArg (quotientGradedModule X Y) (add_zero (1 + n)))).hom
            (quotientCompositionMap X Y Y (1 + n) 0
              (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
              ((eqToHom (congrArg (quotientGradedModule Y Y) (neg_add_cancel 1))).hom
                (quotientCompositionMap Y Y' Y (-1) 1
                  (quotientShiftToPosOne Y) (quotientShiftFromPosOne Y)))) =
          quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0 := by
        change (eqToHom (congrArg (quotientGradedModule X Y) (add_zero (1 + n)))).hom
          (quotientCompositionMap X Y Y (1 + n) 0
            (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X) α0)
            ((eqToHom (congrArg (quotientGradedModule Y Y) (neg_add_cancel 1))).hom
              (quotientCompose (quotientShiftToPosOne Y) (quotientShiftFromPosOne Y)))) = _
        rw [quotientShiftToPosOne_comp_from Y]
        exact quotientCompositionMap_right_unit X Y (1 + n) _
      rw [hunit] at hcast
      rw [eqToHom_hom_apply_trans] at hcast
      exact hcast.symm
    rw [h2']
    have h3 := quotientCompose_assoc_cast' X' X X' Y (-1) 1 n (n + 1) 0 n
      (show 1 + n = n + 1 by omega) (neg_add_cancel 1)
      (show -1 + (n + 1) = n by omega) (Int.zero_add n)
      (quotientShiftFromNegOne X) (quotientShiftToNegOne X) α0
    rw [h3]
    change (eqToHom (congrArg (quotientGradedModule X' Y) (Int.zero_add n))).hom
      (quotientCompositionMap X' X' Y 0 n
        ((eqToHom (congrArg (quotientGradedModule X' X') (neg_add_cancel 1))).hom
          (quotientCompose (quotientShiftFromNegOne X) (quotientShiftToNegOne X))) α0) = α0
    rw [quotientShiftFromNegOne_comp_to X]
    exact quotientCompositionMap_left_unit X' Y n α0
  inv_hom_id := by
    ext n β
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y 1
    let β0 : quotientGradedModule X Y' n := β.down
    change n.negOnePow •
        (eqToHom (congrArg (quotientGradedModule X Y') (show (1 + n) + (-1 : ℤ) = n by omega))).hom
          (quotientCompositionMap X Y Y' (1 + n) (-1)
            (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X)
              (n.negOnePow •
                (eqToHom (congrArg (quotientGradedModule X' Y)
                  (show (-1 + n) + 1 = n by omega))).hom
                  (quotientCompositionMap X' Y' Y (-1 + n) 1
                    (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
                    (quotientShiftFromPosOne Y))))
            (quotientShiftToPosOne Y)) = β0
    simp only [Units.smul_def, map_zsmul]
    let ev : (quotientGradedModule Y Y' (-1) →ₗ[ℤ] quotientGradedModule X Y' (1 + n + -1)) →+
        quotientGradedModule X Y' (1 + n + -1) :=
      { toFun := fun g ↦ g (quotientShiftToPosOne Y),
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hz := ev.map_zsmul (n.negOnePow : ℤ)
      (quotientCompositionMap X Y Y' (1 + n) (-1)
        (quotientCompositionMap X X' Y 1 n (quotientShiftToNegOne X)
          ((eqToHom (congrArg (quotientGradedModule X' Y)
            (show (-1 + n) + 1 = n by omega))).hom
            (quotientCompositionMap X' Y' Y (-1 + n) 1
              (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
              (quotientShiftFromPosOne Y)))))
    dsimp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hz
    have hsq : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
      rcases Int.units_eq_one_or n.negOnePow with h | h <;> simp [h]
    rw [hz, map_zsmul, smul_smul, hsq, one_zsmul]
    have h1 := quotientCompose_assoc_cast' X X' Y Y' 1 n (-1) (n + (-1)) (1 + n) n
      rfl rfl (show 1 + (n + (-1)) = n by omega) (show (1 + n) + (-1 : ℤ) = n by omega)
      (quotientShiftToNegOne X)
      ((eqToHom (congrArg (quotientGradedModule X' Y)
        (show (-1 + n) + 1 = n by omega))).hom
        (quotientCompositionMap X' Y' Y (-1 + n) 1
          (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
          (quotientShiftFromPosOne Y)))
      (quotientShiftToPosOne Y)
    simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] at h1
    rw [← h1]
    have h2 := quotientCompose_assoc_cast' X' Y' Y Y' (-1 + n) 1 (-1) 0 n (-1 + n)
      (add_neg_cancel 1) (show (-1 + n) + 1 = n by omega)
      (add_zero (-1 + n)) (show n + (-1) = -1 + n by omega)
      (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
      (quotientShiftFromPosOne Y) (quotientShiftToPosOne Y)
    have h2' :
        quotientCompositionMap X' Y Y' n (-1)
          ((eqToHom (congrArg (quotientGradedModule X' Y)
            (show (-1 + n) + 1 = n by omega))).hom
            (quotientCompositionMap X' Y' Y (-1 + n) 1
              (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
              (quotientShiftFromPosOne Y)))
          (quotientShiftToPosOne Y) =
        (eqToHom (congrArg (quotientGradedModule X' Y') (show -1 + n = n + (-1) by omega))).hom
          (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0) := by
      have hcast := congrArg (fun z ↦
        (eqToHom (congrArg (quotientGradedModule X' Y')
          (show -1 + n = n + (-1) by omega))).hom z) h2
      have hunit :
          (eqToHom (congrArg (quotientGradedModule X' Y') (add_zero (-1 + n)))).hom
            (quotientCompositionMap X' Y' Y' (-1 + n) 0
              (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
              ((eqToHom (congrArg (quotientGradedModule Y' Y') (add_neg_cancel 1))).hom
                (quotientCompositionMap Y' Y Y' 1 (-1)
                  (quotientShiftFromPosOne Y) (quotientShiftToPosOne Y)))) =
          quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0 := by
        change (eqToHom (congrArg (quotientGradedModule X' Y') (add_zero (-1 + n)))).hom
          (quotientCompositionMap X' Y' Y' (-1 + n) 0
            (quotientCompositionMap X' X Y' (-1) n (quotientShiftFromNegOne X) β0)
            ((eqToHom (congrArg (quotientGradedModule Y' Y') (add_neg_cancel 1))).hom
              (quotientCompose (quotientShiftFromPosOne Y) (quotientShiftToPosOne Y)))) = _
        rw [quotientShiftFromPosOne_comp_to Y]
        exact quotientCompositionMap_right_unit X' Y' (-1 + n) _
      rw [hunit] at hcast
      rw [eqToHom_hom_apply_trans] at hcast
      exact hcast.symm
    rw [h2']
    have h3 := quotientCompose_assoc_cast' X X' X Y' 1 (-1) n (n + (-1)) 0 n
      (show -1 + n = n + (-1) by omega) (add_neg_cancel 1)
      (show 1 + (n + (-1)) = n by omega) (Int.zero_add n)
      (quotientShiftToNegOne X) (quotientShiftFromNegOne X) β0
    rw [h3]
    change (eqToHom (congrArg (quotientGradedModule X Y') (Int.zero_add n))).hom
      (quotientCompositionMap X X Y' 0 n
        ((eqToHom (congrArg (quotientGradedModule X X) (add_neg_cancel 1))).hom
          (quotientCompose (quotientShiftToNegOne X) (quotientShiftFromNegOne X))) β0) = β0
    rw [quotientShiftToNegOne_comp_from X]
    exact quotientCompositionMap_left_unit X Y' n β0

/-- Enriched shift adjunction isomorphism in `CorrectedQuotientDGSimplicialCategory`:
`Map(X[-1], Y) ≅ Map(X, Y[+1])`. -/
def correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (X Y : ComplexCategory) :
    (correctedQuotientDGObject (dgEnrichedShiftObject X (-1)) ⟶[SSet]
      correctedQuotientDGObject Y) ≅
    (correctedQuotientDGObject X ⟶[SSet]
      correctedQuotientDGObject (dgEnrichedShiftObject Y 1)) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso
    (quotientShiftNegOneLeftIsoRightPosOne X Y)

/-- **Simultaneous fiber/cofiber representation (chain/enriched-level core of stability)**:
for every bounded-complex morphism `f : K ⟶ L` and every test object `T`, the single shifted
mapping cone `Cone(f)[-1]` simultaneously represents:
1. the homotopy fiber (pullback) of `f_* : Map(T, K) ⟶ Map(T, L)` via maps-in `Map(T, Cone(f)[-1])`,
   and
2. the homotopy cofiber (pushout) of `f* : Map(L, T[+1]) ⟶ Map(K, T[+1])` via maps-out
   `Map(Cone(f)[-1], T) ≅ Map(Cone(f), T[+1])`. -/
theorem correctedQuotientDGMappingCocone_simultaneousFiberCofiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (correctedQuotientDGMappingCoconePathFiberFst T f)
      (correctedQuotientDGMappingCoconePathFiberSnd T f)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionZeroEndpoints T f))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionPathEndpoints T L)) ∧
    IsPullback
      ((correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T).hom ≫
        correctedQuotientDGMappingConePathFiberFst (dgEnrichedShiftObject T 1) f)
      ((correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T).hom ≫
        correctedQuotientDGMappingConePathFiberSnd (dgEnrichedShiftObject T 1) f)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionZeroEndpoints (dgEnrichedShiftObject T 1) f))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionPathEndpoints (dgEnrichedShiftObject T 1) K)) := by
  refine ⟨correctedQuotientDGMappingCoconeEnrichedHom_isPullback T f, ?_⟩
  apply (correctedQuotientDGMappingConeEnrichedHom_isPullback
    (dgEnrichedShiftObject T 1) f).of_iso'
    (correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

/-! ### Part 3: General Span Pushouts (`Cone(biprod.lift f (-g))`) and Universal Property -/

theorem quotientDGPrecomposition_id (T K : ComplexCategory) :
    quotientDGPrecomposition T (𝟙 K) = 𝟙 (quotientCoefficientCochainComplex K T) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
    (quotientCompositionMap K K T 0 n (quotientIdentityElement K) α.down) = α.down
  exact quotientCompositionMap_left_unit K T n α.down

theorem quotientDGPostcomposition_id (T K : ComplexCategory) :
    quotientDGPostcomposition T (𝟙 K) = 𝟙 (quotientCoefficientCochainComplex T K) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
    (quotientCompositionMap T K K n 0 α.down (quotientIdentityElement K)) = α.down
  exact quotientCompositionMap_right_unit T K n α.down

/-- General additive cochain path-pullback bridge: for any cochain maps `φ ψ : A ⟶ B`, the path
fiber of `φ - ψ` (i.e. pullback of `(φ - ψ, 0)` along `(π₀, π₁)`) is canonically isomorphic to
the path pullback of `(φ, ψ)` along `(π₀, π₁)` by adding the constant path at `ψ`. -/
def cochainPathFiberSubIsoPathPullback
    {A B : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    (φ ψ : A ⟶ B) :
    Limits.pullback (Limits.prod.lift (φ - ψ) 0)
        (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
          (HomologicalComplex.pathObject.π₁ B)) ≅
      Limits.pullback (Limits.prod.lift φ ψ)
        (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
          (HomologicalComplex.pathObject.π₁ B)) where
  hom :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _ + Limits.pullback.fst _ _ ≫ ψ ≫ HomologicalComplex.pathObject.ι B)
      (by
        have h0 : Limits.pullback.snd (Limits.prod.lift (φ - ψ) 0)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫
              HomologicalComplex.pathObject.π₀ B =
            Limits.pullback.fst (Limits.prod.lift (φ - ψ) 0)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫ (φ - ψ) := by
          have hc := congrArg (fun q ↦ q ≫ Limits.prod.fst)
            (Limits.pullback.condition (f := Limits.prod.lift (φ - ψ) 0)
              (g := Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)))
          simpa [Category.assoc] using hc.symm
        have h1 : Limits.pullback.snd (Limits.prod.lift (φ - ψ) 0)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫
              HomologicalComplex.pathObject.π₁ B = 0 := by
          have hc := congrArg (fun q ↦ q ≫ Limits.prod.snd)
            (Limits.pullback.condition (f := Limits.prod.lift (φ - ψ) 0)
              (g := Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)))
          simpa [Category.assoc] using hc.symm
        have hι0 : HomologicalComplex.pathObject.ι B ≫ HomologicalComplex.pathObject.π₀ B = 𝟙 B :=
          (HomologicalComplex.prepathObject B).ι_p₀
        have hι1 : HomologicalComplex.pathObject.ι B ≫ HomologicalComplex.pathObject.π₁ B = 𝟙 B :=
          (HomologicalComplex.prepathObject B).ι_p₁
        apply Limits.prod.hom_ext
        · simp only [Category.assoc, Limits.prod.lift_fst, Preadditive.add_comp,
            hι0, Category.comp_id, h0, Preadditive.comp_sub, sub_add_cancel]
        · simp only [Category.assoc, Limits.prod.lift_snd, Preadditive.add_comp,
            hι1, Category.comp_id, h1, zero_add])
  inv :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _ - Limits.pullback.fst _ _ ≫ ψ ≫ HomologicalComplex.pathObject.ι B)
      (by
        have h0 : Limits.pullback.snd (Limits.prod.lift φ ψ)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫
              HomologicalComplex.pathObject.π₀ B =
            Limits.pullback.fst (Limits.prod.lift φ ψ)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫ φ := by
          have hc := congrArg (fun q ↦ q ≫ Limits.prod.fst)
            (Limits.pullback.condition (f := Limits.prod.lift φ ψ)
              (g := Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)))
          simpa [Category.assoc] using hc.symm
        have h1 : Limits.pullback.snd (Limits.prod.lift φ ψ)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫
              HomologicalComplex.pathObject.π₁ B =
            Limits.pullback.fst (Limits.prod.lift φ ψ)
              (Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)) ≫ ψ := by
          have hc := congrArg (fun q ↦ q ≫ Limits.prod.snd)
            (Limits.pullback.condition (f := Limits.prod.lift φ ψ)
              (g := Limits.prod.lift (HomologicalComplex.pathObject.π₀ B)
                (HomologicalComplex.pathObject.π₁ B)))
          simpa [Category.assoc] using hc.symm
        have hι0 : HomologicalComplex.pathObject.ι B ≫ HomologicalComplex.pathObject.π₀ B = 𝟙 B :=
          (HomologicalComplex.prepathObject B).ι_p₀
        have hι1 : HomologicalComplex.pathObject.ι B ≫ HomologicalComplex.pathObject.π₁ B = 𝟙 B :=
          (HomologicalComplex.prepathObject B).ι_p₁
        apply Limits.prod.hom_ext
        · simp only [Category.assoc, Limits.prod.lift_fst, Preadditive.sub_comp,
            hι0, Category.comp_id, h0, Preadditive.comp_sub]
        · simp only [Category.assoc, Limits.prod.lift_snd, Preadditive.sub_comp,
            hι1, Category.comp_id, h1, sub_self, Limits.comp_zero])
  hom_inv_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp [Preadditive.comp_sub, add_sub_cancel_right]
  inv_hom_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp [Preadditive.comp_add, sub_add_cancel]

/-- Contravariant biproduct splitting of quotient coefficient cochain complexes:
`C(Y ⊞ Z, T) ≅ C(Y, T) ⨯ C(Z, T)`. -/
def quotientBiprodPrecompositionIso (Y Z T : ComplexCategory) :
    quotientCoefficientCochainComplex (Limits.biprod Y Z) T ≅
      quotientCoefficientCochainComplex Y T ⨯ quotientCoefficientCochainComplex Z T where
  hom :=
    Limits.prod.lift
      (quotientDGPrecomposition T (Limits.biprod.inl : Y ⟶ Limits.biprod Y Z))
      (quotientDGPrecomposition T (Limits.biprod.inr : Z ⟶ Limits.biprod Y Z))
  inv :=
    Limits.prod.fst ≫ quotientDGPrecomposition T (Limits.biprod.fst : Limits.biprod Y Z ⟶ Y) +
      Limits.prod.snd ≫ quotientDGPrecomposition T (Limits.biprod.snd : Limits.biprod Y Z ⟶ Z)
  hom_inv_id := by
    rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      quotientDGPrecomposition_comp, quotientDGPrecomposition_comp,
      ← quotientDGPrecomposition_add, Limits.biprod.total, quotientDGPrecomposition_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_fst,
        quotientDGPrecomposition_comp,
        Limits.biprod.inl_fst, Limits.biprod.inl_snd,
        quotientDGPrecomposition_id, Category.comp_id, Category.id_comp]
      have hz : quotientDGPrecomposition T (0 : Y ⟶ Z) = 0 := by
        ext n α
        apply ULift.down_injective
        change (eqToHom (congrArg (quotientGradedModule Y T) (Int.zero_add n))).hom
          (quotientCompositionMap Y Z T 0 n (quotientOriginalMorphismElement (0 : Y ⟶ Z)) α.down) = 0
        rw [quotientOriginalMorphismElement_zero, map_zero, LinearMap.zero_apply, map_zero]
      rw [hz, Limits.comp_zero, add_zero]
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_snd,
        quotientDGPrecomposition_comp,
        Limits.biprod.inr_fst, Limits.biprod.inr_snd,
        quotientDGPrecomposition_id, Category.comp_id, Category.id_comp]
      have hz : quotientDGPrecomposition T (0 : Z ⟶ Y) = 0 := by
        ext n α
        apply ULift.down_injective
        change (eqToHom (congrArg (quotientGradedModule Z T) (Int.zero_add n))).hom
          (quotientCompositionMap Z Y T 0 n (quotientOriginalMorphismElement (0 : Z ⟶ Y)) α.down) = 0
        rw [quotientOriginalMorphismElement_zero, map_zero, LinearMap.zero_apply, map_zero]
      rw [hz, Limits.comp_zero, zero_add]

/-- The morphism `biprod.lift f (-g) : X ⟶ Y ⊞ Z` whose mapping cone computes the pushout of
the span `Y ←f-- X --g→ Z`. -/
def dgSpanPushoutMorphism {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    X ⟶ Limits.biprod Y Z :=
  Limits.biprod.lift f (-g)

/-- The pushout object `Cone(biprod.lift f (-g))` of a span `Y ←f-- X --g→ Z`. -/
abbrev dgSpanPushoutObject {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    ComplexCategory :=
  dgMappingConeObject (dgSpanPushoutMorphism f g)

/-- Left leg `Y ⟶ P` of the span pushout square. -/
def dgSpanPushoutInl {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    Y ⟶ dgSpanPushoutObject f g :=
  Limits.biprod.inl ≫ dgMappingConeInr (dgSpanPushoutMorphism f g)

/-- Right leg `Z ⟶ P` of the span pushout square. -/
def dgSpanPushoutInr {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    Z ⟶ dgSpanPushoutObject f g :=
  Limits.biprod.inr ≫ dgMappingConeInr (dgSpanPushoutMorphism f g)

theorem dgSpanPushoutMorphism_comp_inr {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    dgSpanPushoutMorphism f g ≫ dgMappingConeInr (dgSpanPushoutMorphism f g) =
      f ≫ dgSpanPushoutInl f g - g ≫ dgSpanPushoutInr f g := by
  have hdecomp : dgSpanPushoutMorphism f g = f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr := by
    unfold dgSpanPushoutMorphism
    calc Limits.biprod.lift f (-g)
        = Limits.biprod.lift f (-g) ≫ 𝟙 (Limits.biprod Y Z) := (Category.comp_id _).symm
      _ = Limits.biprod.lift f (-g) ≫
            (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr) := by
          rw [Limits.biprod.total]
      _ = (Limits.biprod.lift f (-g) ≫ Limits.biprod.fst) ≫ Limits.biprod.inl +
            (Limits.biprod.lift f (-g) ≫ Limits.biprod.snd) ≫ Limits.biprod.inr := by
          rw [Preadditive.comp_add, Category.assoc, Category.assoc]
      _ = f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr := by
          rw [Limits.biprod.lift_fst, Limits.biprod.lift_snd, Preadditive.neg_comp, sub_eq_add_neg]
  calc dgSpanPushoutMorphism f g ≫ dgMappingConeInr (dgSpanPushoutMorphism f g)
      = (f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr) ≫
          dgMappingConeInr (dgSpanPushoutMorphism f g) := by
        exact congrArg (· ≫ dgMappingConeInr (dgSpanPushoutMorphism f g)) hdecomp
    _ = f ≫ dgSpanPushoutInl f g - g ≫ dgSpanPushoutInr f g := by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc]
        rfl

/-- Enriched mapping-space homotopy witnessing `g ≫ inr ~ f ≫ inl` in
`CorrectedQuotientDGSimplicialCategory`, realized via Dold--Kan from
`quotientConeInl (dgSpanPushoutMorphism f g)`. -/
def correctedQuotientDGSpanPushoutHomotopyPath
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    SSet.Edge
      (SimplicialCategory.homEquiv'
        (correctedQuotientDGObject X)
        (correctedQuotientDGObject (dgSpanPushoutObject f g))
        (correctedQuotientDGMorphism (g ≫ dgSpanPushoutInr f g)))
      ((SimplicialCategory.sHomComp
        (correctedQuotientDGObject X)
        (correctedQuotientDGObject Y)
        (correctedQuotientDGObject (dgSpanPushoutObject f g))).app (op ⦋0⦌)
          (SimplicialCategory.homEquiv'
            (correctedQuotientDGObject X) (correctedQuotientDGObject Y)
            (correctedQuotientDGMorphism f),
           SimplicialCategory.homEquiv'
            (correctedQuotientDGObject Y) (correctedQuotientDGObject (dgSpanPushoutObject f g))
            (correctedQuotientDGMorphism (dgSpanPushoutInl f g)))) := by
  have htarget :
      quotientOriginalMorphismElement (g ≫ dgSpanPushoutInr f g) +
          quotientDGHomotopyBoundary X (dgSpanPushoutObject f g)
            (quotientConeInl (dgSpanPushoutMorphism f g)) =
        quotientCompose (quotientOriginalMorphismElement f)
          (quotientOriginalMorphismElement (dgSpanPushoutInl f g)) := by
    unfold quotientDGHomotopyBoundary
    rw [quotientConeInl_d]
    have hcast := quotientGradedModule_cast_eq X (dgSpanPushoutObject f g)
      (show (0 : ℤ) + 0 = -1 + 1 by omega) rfl
      (quotientCompose (quotientOriginalMorphismElement (dgSpanPushoutMorphism f g))
        (quotientConeInr (dgSpanPushoutMorphism f g)))
    have h1 :
        (eqToHom (congrArg (quotientGradedModule X (dgSpanPushoutObject f g))
          (show (0 : ℤ) + 0 = -1 + 1 by omega))).hom
          (quotientCompose (quotientOriginalMorphismElement (dgSpanPushoutMorphism f g))
            (quotientConeInr (dgSpanPushoutMorphism f g))) =
        quotientOriginalMorphismElement
          (dgSpanPushoutMorphism f g ≫ dgMappingConeInr (dgSpanPushoutMorphism f g)) := by
      rw [hcast]
      exact quotientOriginalMorphismElement_comp _ _
    rw [h1, dgSpanPushoutMorphism_comp_inr, sub_eq_add_neg,
      quotientOriginalMorphismElement_add, quotientOriginalMorphismElement_neg,
      add_comm (quotientOriginalMorphismElement (f ≫ dgSpanPushoutInl f g)),
      ← add_assoc, add_neg_cancel, zero_add, quotientOriginalMorphismElement_comp]
  let e := quotientDGHomotopyEdgeTo X (dgSpanPushoutObject f g)
    (quotientOriginalMorphismElement (g ≫ dgSpanPushoutInr f g))
    (quotientCompose (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgSpanPushoutInl f g)))
    (quotientOriginalMorphismElement_closed (g ≫ dgSpanPushoutInr f g))
    (quotientCompose_closed X Y (dgSpanPushoutObject f g)
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgSpanPushoutInl f g))
      (quotientOriginalMorphismElement_closed f)
      (quotientOriginalMorphismElement_closed (dgSpanPushoutInl f g)))
    (quotientConeInl (dgSpanPushoutMorphism f g))
    htarget
  refine SSet.Edge.castEndpoints ?_ ?_ e
  · exact correctedQuotientDGMorphismOfClosed_homEquiv X (dgSpanPushoutObject f g)
      (quotientOriginalMorphismElement (g ≫ dgSpanPushoutInr f g))
      (quotientOriginalMorphismElement_closed (g ≫ dgSpanPushoutInr f g))
  · exact correctedQuotientDG_homEquiv_comp X Y (dgSpanPushoutObject f g)
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgSpanPushoutInl f g))
      (quotientOriginalMorphismElement_closed f)
      (quotientOriginalMorphismElement_closed (dgSpanPushoutInl f g))

/-- Strict composition triangle data `A --u--> B --v--> C` with long edge `u ≫ v` in
`CorrectedQuotientDGSimplicialCategory`. -/
def correctedQuotientDGCompTriangleData
    {A B C : ComplexCategory} (u : A ⟶ B) (v : B ⟶ C) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject A
  X₁ := correctedQuotientDGObject B
  X₂ := correctedQuotientDGObject C
  f₀₁ := correctedQuotientDGMorphism u
  f₁₂ := correctedQuotientDGMorphism v
  f₀₂ := correctedQuotientDGMorphism (u ≫ v)
  path := by
    refine SSet.Edge.castEndpoints rfl ?_ (SSet.Edge.id _)
    have h1 := correctedQuotientDG_homEquiv_comp A B C
      (quotientOriginalMorphismElement u)
      (quotientOriginalMorphismElement v)
      (quotientOriginalMorphismElement_closed u)
      (quotientOriginalMorphismElement_closed v)
    have h2 := correctedQuotientDGMorphismOfClosed_homEquiv A C
      (quotientOriginalMorphismElement (u ≫ v))
      (quotientOriginalMorphismElement_closed (u ≫ v))
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    exact quotientOriginalMorphismElement_comp u v

/-- Upper coherent triangle data `X --f--> Y --inl--> P` with long edge `g ≫ inr` for the
general span pushout square. -/
def correctedQuotientDGSpanPushoutUpperTriangleData
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject X
  X₁ := correctedQuotientDGObject Y
  X₂ := correctedQuotientDGObject (dgSpanPushoutObject f g)
  f₀₁ := correctedQuotientDGMorphism f
  f₁₂ := correctedQuotientDGMorphism (dgSpanPushoutInl f g)
  f₀₂ := correctedQuotientDGMorphism (g ≫ dgSpanPushoutInr f g)
  path := correctedQuotientDGSpanPushoutHomotopyPath f g

def correctedQuotientDGSpanPushoutUpperSimplex
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGSpanPushoutUpperTriangleData f g)

def correctedQuotientDGSpanPushoutLowerSimplex
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData g (dgSpanPushoutInr f g))

/-- Explicit general span pushout square diagram `SquareShape ⟶ correctedQuotientDGQCat.obj`
for any span `Y ←f-- X --g→ Z`:
```
X --f--> Y
|        |
g      inl
v        v
Z -inr-> Cone(biprod.lift f (-g))
```
-/
def correctedQuotientDGSpanPushoutSquareDiagram
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    SquareShape.{1} ⟶ correctedQuotientDGQCat.obj :=
  squareDiagramOfTriangles
    (correctedQuotientDGSpanPushoutUpperSimplex f g)
    (correctedQuotientDGSpanPushoutLowerSimplex f g)
    ((TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGSpanPushoutUpperTriangleData f g)).trans
      (TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCompTriangleData g (dgSpanPushoutInr f g))).symm)

/-- Explicit general span pushout square as a vertex of
`functorQCat SquareShape correctedQuotientDGQCat _`. -/
def correctedQuotientDGSpanPushoutSquare
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (functorQCat SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  squareVertexOfTriangles correctedQuotientDGQCat
    (correctedQuotientDGSpanPushoutUpperSimplex f g)
    (correctedQuotientDGSpanPushoutLowerSimplex f g)
    ((TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGSpanPushoutUpperTriangleData f g)).trans
      (TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCompTriangleData g (dgSpanPushoutInr f g))).symm)

theorem correctedQuotientDGSpanPushoutSquare_pushout_left
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    pushoutCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGSpanPushoutSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism f)) := by
  rw [correctedQuotientDGSpanPushoutSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGSpanPushoutUpperTriangleData f g)

theorem correctedQuotientDGSpanPushoutSquare_pushout_right
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    pushoutCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGSpanPushoutSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism g)) := by
  rw [correctedQuotientDGSpanPushoutSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData g (dgSpanPushoutInr f g))

theorem correctedQuotientDGSpanPushoutSquare_pullback_left
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    pullbackCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGSpanPushoutSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgSpanPushoutInl f g))) := by
  rw [correctedQuotientDGSpanPushoutSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGSpanPushoutUpperTriangleData f g)

theorem correctedQuotientDGSpanPushoutSquare_pullback_right
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    pullbackCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGSpanPushoutSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgSpanPushoutInr f g))) := by
  rw [correctedQuotientDGSpanPushoutSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData g (dgSpanPushoutInr f g))

/-- The span precomposition endpoint map `(f*, g*) : C(Y, T) ⨯ C(Z, T) ⟶ C(X, T) ⨯ C(X, T)`. -/
def quotientSpanPrecompositionEndpoints
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    quotientCoefficientCochainComplex Y T ⨯ quotientCoefficientCochainComplex Z T ⟶
      quotientCoefficientCochainComplex X T ⨯ quotientCoefficientCochainComplex X T :=
  Limits.prod.lift
    (Limits.prod.fst ≫ quotientDGPrecomposition T f)
    (Limits.prod.snd ≫ quotientDGPrecomposition T g)

/-- The cochain homotopy pullback of `f* : C(Y, T) ⟶ C(X, T)` and `g* : C(Z, T) ⟶ C(X, T)`. -/
abbrev quotientSpanPrecompositionPathPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  Limits.pullback
    (quotientSpanPrecompositionEndpoints T f g)
    (quotientPrecompositionPathEndpoints T X)

theorem quotientSpanPrecompositionPathPullback_isPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (Limits.pullback.fst (quotientSpanPrecompositionEndpoints T f g)
        (quotientPrecompositionPathEndpoints T X))
      (Limits.pullback.snd (quotientSpanPrecompositionEndpoints T f g)
        (quotientPrecompositionPathEndpoints T X))
      (quotientSpanPrecompositionEndpoints T f g)
      (quotientPrecompositionPathEndpoints T X) :=
  IsPullback.of_hasPullback _ _

/-- Cochain-level isomorphism identifying `C(Cone(biprod.lift f (-g)), T)` with the path pullback
of `(f*, g*)`. -/
def quotientSpanPushoutPathPullbackIso
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    quotientCoefficientCochainComplex (dgSpanPushoutObject f g) T ≅
      quotientSpanPrecompositionPathPullback T f g := by
  let eBiprod := quotientBiprodPrecompositionIso Y Z T
  let φ : quotientCoefficientCochainComplex Y T ⨯ quotientCoefficientCochainComplex Z T ⟶
      quotientCoefficientCochainComplex X T :=
    Limits.prod.fst ≫ quotientDGPrecomposition T f
  let ψ : quotientCoefficientCochainComplex Y T ⨯ quotientCoefficientCochainComplex Z T ⟶
      quotientCoefficientCochainComplex X T :=
    Limits.prod.snd ≫ quotientDGPrecomposition T g
  have hdiff :
      eBiprod.hom ≫ (φ - ψ) = quotientDGPrecomposition T (dgSpanPushoutMorphism f g) := by
    dsimp only [eBiprod, quotientBiprodPrecompositionIso, φ, ψ]
    rw [Preadditive.comp_sub, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      quotientDGPrecomposition_comp, quotientDGPrecomposition_comp,
      sub_eq_add_neg, ← quotientDGPrecomposition_neg, ← quotientDGPrecomposition_add]
    congr 1
    have hdecomp : Limits.biprod.lift f (-g) = f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr := by
      calc Limits.biprod.lift f (-g)
          = Limits.biprod.lift f (-g) ≫ 𝟙 (Limits.biprod Y Z) := (Category.comp_id _).symm
        _ = Limits.biprod.lift f (-g) ≫
              (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr) := by
            rw [Limits.biprod.total]
        _ = (Limits.biprod.lift f (-g) ≫ Limits.biprod.fst) ≫ Limits.biprod.inl +
              (Limits.biprod.lift f (-g) ≫ Limits.biprod.snd) ≫ Limits.biprod.inr := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr := by
            rw [Limits.biprod.lift_fst, Limits.biprod.lift_snd, Preadditive.neg_comp, sub_eq_add_neg]
    rw [dgSpanPushoutMorphism, hdecomp, sub_eq_add_neg]
  have hzero :
      eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0 =
        quotientPrecompositionZeroEndpoints T (dgSpanPushoutMorphism f g) := by
    apply Limits.prod.hom_ext
    · simp [quotientPrecompositionZeroEndpoints, hdiff]
    · simp [quotientPrecompositionZeroEndpoints]
  let e1Hom : Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
      (quotientPrecompositionPathEndpoints T X) ⟶
      Limits.pullback (Limits.prod.lift (φ - ψ) 0)
        (quotientPrecompositionPathEndpoints T X) :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ eBiprod.hom)
      (Limits.pullback.snd _ _)
      (by rw [Category.assoc]; exact Limits.pullback.condition)
  let e1Inv : Limits.pullback (Limits.prod.lift (φ - ψ) 0)
      (quotientPrecompositionPathEndpoints T X) ⟶
      Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
        (quotientPrecompositionPathEndpoints T X) :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ eBiprod.inv)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, ← Category.assoc eBiprod.inv, eBiprod.inv_hom_id, Category.id_comp]
        exact Limits.pullback.condition)
  let e1Iso : Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
      (quotientPrecompositionPathEndpoints T X) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0)
        (quotientPrecompositionPathEndpoints T X) :=
    { hom := e1Hom
      inv := e1Inv
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp [e1Hom, e1Inv, Category.assoc]
        · simp [e1Hom, e1Inv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp [e1Hom, e1Inv, Category.assoc]
        · simp [e1Hom, e1Inv] }
  let e1 : quotientPrecompositionPathFiber T (dgSpanPushoutMorphism f g) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0) (quotientPrecompositionPathEndpoints T X) :=
    Limits.pullback.congrHom hzero.symm rfl ≪≫ e1Iso
  exact quotientMappingConePathFiberIso T (dgSpanPushoutMorphism f g) ≪≫
    e1 ≪≫ cochainPathFiberSubIsoPathPullback φ ψ

/-- Enriched mapping simplicial set out of the span pushout `Cone(biprod.lift f (-g))` is
isomorphic to the Dold--Kan-transported path pullback of `(f*, g*)`. -/
def correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (correctedQuotientDGObject (dgSpanPushoutObject f g) ⟶[SSet] correctedQuotientDGObject T) ≅
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientSpanPrecompositionPathPullback T f g) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso (quotientSpanPushoutPathPullbackIso T f g)

def correctedQuotientDGSpanPushoutPathPullbackFst
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (correctedQuotientDGObject (dgSpanPushoutObject f g) ⟶[SSet] correctedQuotientDGObject T) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientCoefficientCochainComplex Y T ⨯ quotientCoefficientCochainComplex Z T) :=
  (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (quotientSpanPrecompositionEndpoints T f g)
        (quotientPrecompositionPathEndpoints T X))

def correctedQuotientDGSpanPushoutPathPullbackSnd
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (correctedQuotientDGObject (dgSpanPushoutObject f g) ⟶[SSet] correctedQuotientDGObject T) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientPrecompositionPathObject T X) :=
  (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (quotientSpanPrecompositionEndpoints T f g)
        (quotientPrecompositionPathEndpoints T X))

/-- **Enriched universal property of general span pushout squares in
`CorrectedQuotientDGSimplicialCategory`**: for any span `Y ←f-- X --g→ Z` and test object `T`,
the enriched mapping simplicial set `Map(Cone(biprod.lift f (-g)), T)` is the strict simplicial
pullback of the Dold--Kan-transported cochain path-pullback diagram
`(f*, g*) : Map(Y, T) × Map(Z, T) ⟶ Map(X, T) × Map(X, T)` along
`(π₀, π₁) : Path(Map(X, T)) ⟶ Map(X, T) × Map(X, T)`. -/
theorem correctedQuotientDGSpanPushoutEnrichedHom_isPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (correctedQuotientDGSpanPushoutPathPullbackFst T f g)
      (correctedQuotientDGSpanPushoutPathPullbackSnd T f g)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientSpanPrecompositionEndpoints T f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionPathEndpoints T X)) := by
  apply (quotientNonpositiveDoldKanSSet_map_isPullback
    (quotientSpanPrecompositionPathPullback_isPullback T f g)).of_iso'
    (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

/-! ### Part 4: General Cospan Pullbacks (`Cone(biprod.desc f (-g))[-1]`) and Universal Property -/

/-- Covariant biproduct splitting of quotient coefficient cochain complexes:
`C(T, X ⊞ Y) ≅ C(T, X) ⨯ C(T, Y)`. -/
def quotientBiprodPostcompositionIso (T X Y : ComplexCategory) :
    quotientCoefficientCochainComplex T (Limits.biprod X Y) ≅
      quotientCoefficientCochainComplex T X ⨯ quotientCoefficientCochainComplex T Y where
  hom :=
    Limits.prod.lift
      (quotientDGPostcomposition T (Limits.biprod.fst : Limits.biprod X Y ⟶ X))
      (quotientDGPostcomposition T (Limits.biprod.snd : Limits.biprod X Y ⟶ Y))
  inv :=
    Limits.prod.fst ≫ quotientDGPostcomposition T (Limits.biprod.inl : X ⟶ Limits.biprod X Y) +
      Limits.prod.snd ≫ quotientDGPostcomposition T (Limits.biprod.inr : Y ⟶ Limits.biprod X Y)
  hom_inv_id := by
    rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      quotientDGPostcomposition_comp, quotientDGPostcomposition_comp,
      ← quotientDGPostcomposition_add, Limits.biprod.total, quotientDGPostcomposition_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_fst,
        quotientDGPostcomposition_comp,
        Limits.biprod.inl_fst, Limits.biprod.inr_fst,
        quotientDGPostcomposition_id, Category.comp_id, Category.id_comp]
      have hz : quotientDGPostcomposition T (0 : Y ⟶ X) = 0 := by
        ext n α
        apply ULift.down_injective
        change (eqToHom (congrArg (quotientGradedModule T X) (Int.add_zero n))).hom
          (quotientCompositionMap T Y X n 0 α.down (quotientOriginalMorphismElement (0 : Y ⟶ X))) = 0
        rw [quotientOriginalMorphismElement_zero, map_zero, map_zero]
      rw [hz, Limits.comp_zero, add_zero]
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_snd,
        quotientDGPostcomposition_comp,
        Limits.biprod.inl_snd, Limits.biprod.inr_snd,
        quotientDGPostcomposition_id, Category.comp_id, Category.id_comp]
      have hz : quotientDGPostcomposition T (0 : X ⟶ Y) = 0 := by
        ext n α
        apply ULift.down_injective
        change (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero n))).hom
          (quotientCompositionMap T X Y n 0 α.down (quotientOriginalMorphismElement (0 : X ⟶ Y))) = 0
        rw [quotientOriginalMorphismElement_zero, map_zero, map_zero]
      rw [hz, Limits.comp_zero, zero_add]

/-- The morphism `biprod.desc f (-g) : X ⊞ Y ⟶ Z` whose mapping cocone computes the pullback
of the cospan `X --f→ Z ←g-- Y`. -/
def dgCospanPullbackMorphism {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Limits.biprod X Y ⟶ Z :=
  Limits.biprod.desc f (-g)

/-- The pullback object `Cone(biprod.desc f (-g))[-1]` of a cospan `X --f→ Z ←g-- Y`. -/
abbrev dgCospanPullbackObject {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ComplexCategory :=
  dgMappingCoconeObject (dgCospanPullbackMorphism f g)

/-- Left projection `Q ⟶ X` of the cospan pullback square. -/
def dgCospanPullbackFst {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgCospanPullbackObject f g ⟶ X :=
  dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ Limits.biprod.fst

/-- Right projection `Q ⟶ Y` of the cospan pullback square. -/
def dgCospanPullbackSnd {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgCospanPullbackObject f g ⟶ Y :=
  dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ Limits.biprod.snd

theorem dgCospanPullbackFst_comp_desc {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ dgCospanPullbackMorphism f g =
      dgCospanPullbackFst f g ≫ f - dgCospanPullbackSnd f g ≫ g := by
  have hdecomp : dgCospanPullbackMorphism f g = Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g := by
    unfold dgCospanPullbackMorphism
    calc Limits.biprod.desc f (-g)
        = 𝟙 (Limits.biprod X Y) ≫ Limits.biprod.desc f (-g) := (Category.id_comp _).symm
      _ = (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr) ≫
            Limits.biprod.desc f (-g) := by
          rw [Limits.biprod.total]
      _ = Limits.biprod.fst ≫ (Limits.biprod.inl ≫ Limits.biprod.desc f (-g)) +
            Limits.biprod.snd ≫ (Limits.biprod.inr ≫ Limits.biprod.desc f (-g)) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g := by
          rw [Limits.biprod.inl_desc, Limits.biprod.inr_desc, Preadditive.comp_neg, sub_eq_add_neg]
  calc dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ dgCospanPullbackMorphism f g
      = dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫
          (Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g) := by
        exact congrArg (dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ ·) hdecomp
    _ = dgCospanPullbackFst f g ≫ f - dgCospanPullbackSnd f g ≫ g := by
        rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
        rfl

/-- Enriched mapping-space homotopy witnessing `snd ≫ g ~ fst ≫ f` in
`CorrectedQuotientDGSimplicialCategory`, realized via Dold--Kan from
`quotientCoconeNullhomotopy (dgCospanPullbackMorphism f g)`. -/
def correctedQuotientDGCospanPullbackHomotopyPath
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    SSet.Edge
      (SimplicialCategory.homEquiv'
        (correctedQuotientDGObject (dgCospanPullbackObject f g))
        (correctedQuotientDGObject Z)
        (correctedQuotientDGMorphism (dgCospanPullbackSnd f g ≫ g)))
      ((SimplicialCategory.sHomComp
        (correctedQuotientDGObject (dgCospanPullbackObject f g))
        (correctedQuotientDGObject X)
        (correctedQuotientDGObject Z)).app (op ⦋0⦌)
          (SimplicialCategory.homEquiv'
            (correctedQuotientDGObject (dgCospanPullbackObject f g))
            (correctedQuotientDGObject X)
            (correctedQuotientDGMorphism (dgCospanPullbackFst f g)),
           SimplicialCategory.homEquiv'
            (correctedQuotientDGObject X) (correctedQuotientDGObject Z)
            (correctedQuotientDGMorphism f))) := by
  have htarget :
      quotientOriginalMorphismElement (dgCospanPullbackSnd f g ≫ g) +
          quotientDGHomotopyBoundary (dgCospanPullbackObject f g) Z
            (quotientCoconeNullhomotopy (dgCospanPullbackMorphism f g)) =
        quotientCompose
          (quotientOriginalMorphismElement (dgCospanPullbackFst f g))
          (quotientOriginalMorphismElement f) := by
    unfold quotientDGHomotopyBoundary
    have hd := quotientCoconeNullhomotopy_d (dgCospanPullbackMorphism f g)
    change (quotientTotalDifferential (dgCospanPullbackObject f g) Z (-1)).hom
      (quotientCoconeNullhomotopy (dgCospanPullbackMorphism f g)) =
      quotientOriginalMorphismElement
        (dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ dgCospanPullbackMorphism f g) at hd
    rw [hd, dgCospanPullbackFst_comp_desc, sub_eq_add_neg,
      quotientOriginalMorphismElement_add, quotientOriginalMorphismElement_neg,
      add_comm (quotientOriginalMorphismElement (dgCospanPullbackFst f g ≫ f)),
      ← add_assoc, add_neg_cancel, zero_add, quotientOriginalMorphismElement_comp]
  let e := quotientDGHomotopyEdgeTo (dgCospanPullbackObject f g) Z
    (quotientOriginalMorphismElement (dgCospanPullbackSnd f g ≫ g))
    (quotientCompose
      (quotientOriginalMorphismElement (dgCospanPullbackFst f g))
      (quotientOriginalMorphismElement f))
    (quotientOriginalMorphismElement_closed (dgCospanPullbackSnd f g ≫ g))
    (quotientCompose_closed (dgCospanPullbackObject f g) X Z
      (quotientOriginalMorphismElement (dgCospanPullbackFst f g))
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement_closed (dgCospanPullbackFst f g))
      (quotientOriginalMorphismElement_closed f))
    (quotientCoconeNullhomotopy (dgCospanPullbackMorphism f g))
    htarget
  refine SSet.Edge.castEndpoints ?_ ?_ e
  · exact correctedQuotientDGMorphismOfClosed_homEquiv (dgCospanPullbackObject f g) Z
      (quotientOriginalMorphismElement (dgCospanPullbackSnd f g ≫ g))
      (quotientOriginalMorphismElement_closed (dgCospanPullbackSnd f g ≫ g))
  · exact correctedQuotientDG_homEquiv_comp (dgCospanPullbackObject f g) X Z
      (quotientOriginalMorphismElement (dgCospanPullbackFst f g))
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement_closed (dgCospanPullbackFst f g))
      (quotientOriginalMorphismElement_closed f)

/-- Upper coherent triangle data `Q --fst--> X --f--> Z` with long edge `snd ≫ g` for the
general cospan pullback square. -/
def correctedQuotientDGCospanPullbackUpperTriangleData
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject (dgCospanPullbackObject f g)
  X₁ := correctedQuotientDGObject X
  X₂ := correctedQuotientDGObject Z
  f₀₁ := correctedQuotientDGMorphism (dgCospanPullbackFst f g)
  f₁₂ := correctedQuotientDGMorphism f
  f₀₂ := correctedQuotientDGMorphism (dgCospanPullbackSnd f g ≫ g)
  path := correctedQuotientDGCospanPullbackHomotopyPath f g

def correctedQuotientDGCospanPullbackUpperSimplex
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCospanPullbackUpperTriangleData f g)

def correctedQuotientDGCospanPullbackLowerSimplex
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData (dgCospanPullbackSnd f g) g)

/-- Explicit general cospan pullback square diagram `SquareShape ⟶ correctedQuotientDGQCat.obj`
for any cospan `X --f→ Z ←g-- Y`:
```
Cone(biprod.desc f (-g))[-1] --fst--> X
             |                        |
            snd                       f
             v                        v
             Y ----------g----------> Z
```
-/
def correctedQuotientDGCospanPullbackSquareDiagram
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    SquareShape.{1} ⟶ correctedQuotientDGQCat.obj :=
  squareDiagramOfTriangles
    (correctedQuotientDGCospanPullbackUpperSimplex f g)
    (correctedQuotientDGCospanPullbackLowerSimplex f g)
    ((TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCospanPullbackUpperTriangleData f g)).trans
      (TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCompTriangleData (dgCospanPullbackSnd f g) g)).symm)

/-- Explicit general cospan pullback square as a vertex of
`functorQCat SquareShape correctedQuotientDGQCat _`. -/
def correctedQuotientDGCospanPullbackSquare
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (functorQCat SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  squareVertexOfTriangles correctedQuotientDGQCat
    (correctedQuotientDGCospanPullbackUpperSimplex f g)
    (correctedQuotientDGCospanPullbackLowerSimplex f g)
    ((TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCospanPullbackUpperTriangleData f g)).trans
      (TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGCompTriangleData (dgCospanPullbackSnd f g) g)).symm)

theorem correctedQuotientDGCospanPullbackSquare_pullback_left
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGCospanPullbackSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism f)) := by
  rw [correctedQuotientDGCospanPullbackSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCospanPullbackUpperTriangleData f g)

theorem correctedQuotientDGCospanPullbackSquare_pullback_right
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGCospanPullbackSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism g)) := by
  rw [correctedQuotientDGCospanPullbackSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData (dgCospanPullbackSnd f g) g)

theorem correctedQuotientDGCospanPullbackSquare_pushout_left
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pushoutCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGCospanPullbackSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgCospanPullbackFst f g))) := by
  rw [correctedQuotientDGCospanPullbackSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCospanPullbackUpperTriangleData f g)

theorem correctedQuotientDGCospanPullbackSquare_pushout_right
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pushoutCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGCospanPullbackSquare f g)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgCospanPullbackSnd f g))) := by
  rw [correctedQuotientDGCospanPullbackSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGCompTriangleData (dgCospanPullbackSnd f g) g)

/-- The cospan postcomposition endpoint map `(f_*, g_*) : C(T, X) ⨯ C(T, Y) ⟶ C(T, Z) ⨯ C(T, Z)`. -/
def quotientCospanPostcompositionEndpoints
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    quotientCoefficientCochainComplex T X ⨯ quotientCoefficientCochainComplex T Y ⟶
      quotientCoefficientCochainComplex T Z ⨯ quotientCoefficientCochainComplex T Z :=
  Limits.prod.lift
    (Limits.prod.fst ≫ quotientDGPostcomposition T f)
    (Limits.prod.snd ≫ quotientDGPostcomposition T g)

/-- The cochain homotopy pullback of `f_* : C(T, X) ⟶ C(T, Z)` and `g_* : C(T, Y) ⟶ C(T, Z)`. -/
abbrev quotientCospanPostcompositionPathPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  Limits.pullback
    (quotientCospanPostcompositionEndpoints T f g)
    (quotientPostcompositionPathEndpoints T Z)

theorem quotientCospanPostcompositionPathPullback_isPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (Limits.pullback.fst (quotientCospanPostcompositionEndpoints T f g)
        (quotientPostcompositionPathEndpoints T Z))
      (Limits.pullback.snd (quotientCospanPostcompositionEndpoints T f g)
        (quotientPostcompositionPathEndpoints T Z))
      (quotientCospanPostcompositionEndpoints T f g)
      (quotientPostcompositionPathEndpoints T Z) :=
  IsPullback.of_hasPullback _ _

/-- Cochain-level isomorphism identifying `C(T, Cone(biprod.desc f (-g))[-1])` with the path
pullback of `(f_*, g_*)`. -/
def quotientCospanPullbackPathPullbackIso
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    quotientCoefficientCochainComplex T (dgCospanPullbackObject f g) ≅
      quotientCospanPostcompositionPathPullback T f g := by
  let eBiprod := quotientBiprodPostcompositionIso T X Y
  let φ : quotientCoefficientCochainComplex T X ⨯ quotientCoefficientCochainComplex T Y ⟶
      quotientCoefficientCochainComplex T Z :=
    Limits.prod.fst ≫ quotientDGPostcomposition T f
  let ψ : quotientCoefficientCochainComplex T X ⨯ quotientCoefficientCochainComplex T Y ⟶
      quotientCoefficientCochainComplex T Z :=
    Limits.prod.snd ≫ quotientDGPostcomposition T g
  have hdiff :
      eBiprod.hom ≫ (φ - ψ) = quotientDGPostcomposition T (dgCospanPullbackMorphism f g) := by
    dsimp only [eBiprod, quotientBiprodPostcompositionIso, φ, ψ]
    rw [Preadditive.comp_sub, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      quotientDGPostcomposition_comp, quotientDGPostcomposition_comp,
      sub_eq_add_neg, ← quotientDGPostcomposition_neg, ← quotientDGPostcomposition_add]
    congr 1
    have hdecomp : Limits.biprod.desc f (-g) = Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g := by
      calc Limits.biprod.desc f (-g)
          = 𝟙 (Limits.biprod X Y) ≫ Limits.biprod.desc f (-g) := (Category.id_comp _).symm
        _ = (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr) ≫
              Limits.biprod.desc f (-g) := by
            rw [Limits.biprod.total]
        _ = Limits.biprod.fst ≫ (Limits.biprod.inl ≫ Limits.biprod.desc f (-g)) +
              Limits.biprod.snd ≫ (Limits.biprod.inr ≫ Limits.biprod.desc f (-g)) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
        _ = Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g := by
            rw [Limits.biprod.inl_desc, Limits.biprod.inr_desc, Preadditive.comp_neg, sub_eq_add_neg]
    rw [dgCospanPullbackMorphism, hdecomp, sub_eq_add_neg]
  have hzero :
      eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0 =
        quotientPostcompositionZeroEndpoints T (dgCospanPullbackMorphism f g) := by
    apply Limits.prod.hom_ext
    · simp [quotientPostcompositionZeroEndpoints, hdiff]
    · simp [quotientPostcompositionZeroEndpoints]
  let e1Hom : Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
      (quotientPostcompositionPathEndpoints T Z) ⟶
      Limits.pullback (Limits.prod.lift (φ - ψ) 0)
        (quotientPostcompositionPathEndpoints T Z) :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ eBiprod.hom)
      (Limits.pullback.snd _ _)
      (by rw [Category.assoc]; exact Limits.pullback.condition)
  let e1Inv : Limits.pullback (Limits.prod.lift (φ - ψ) 0)
      (quotientPostcompositionPathEndpoints T Z) ⟶
      Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
        (quotientPostcompositionPathEndpoints T Z) :=
    Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ eBiprod.inv)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, ← Category.assoc eBiprod.inv, eBiprod.inv_hom_id, Category.id_comp]
        exact Limits.pullback.condition)
  let e1Iso : Limits.pullback (eBiprod.hom ≫ Limits.prod.lift (φ - ψ) 0)
      (quotientPostcompositionPathEndpoints T Z) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0)
        (quotientPostcompositionPathEndpoints T Z) :=
    { hom := e1Hom
      inv := e1Inv
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp [e1Hom, e1Inv, Category.assoc]
        · simp [e1Hom, e1Inv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp [e1Hom, e1Inv, Category.assoc]
        · simp [e1Hom, e1Inv] }
  let e1 : quotientPostcompositionPathFiber T (dgCospanPullbackMorphism f g) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0) (quotientPostcompositionPathEndpoints T Z) :=
    Limits.pullback.congrHom hzero.symm rfl ≪≫ e1Iso
  exact quotientMappingCoconePathFiberIso T (dgCospanPullbackMorphism f g) ≪≫
    e1 ≪≫ cochainPathFiberSubIsoPathPullback φ ψ

/-- Enriched mapping simplicial set into the cospan pullback `Cone(biprod.desc f (-g))[-1]` is
isomorphic to the Dold--Kan-transported path pullback of `(f_*, g_*)`. -/
def correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (correctedQuotientDGObject T ⟶[SSet]
      correctedQuotientDGObject (dgCospanPullbackObject f g)) ≅
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientCospanPostcompositionPathPullback T f g) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso (quotientCospanPullbackPathPullbackIso T f g)

def correctedQuotientDGCospanPullbackPathPullbackFst
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (correctedQuotientDGObject T ⟶[SSet]
      correctedQuotientDGObject (dgCospanPullbackObject f g)) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientCoefficientCochainComplex T X ⨯ quotientCoefficientCochainComplex T Y) :=
  (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (quotientCospanPostcompositionEndpoints T f g)
        (quotientPostcompositionPathEndpoints T Z))

def correctedQuotientDGCospanPullbackPathPullbackSnd
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (correctedQuotientDGObject T ⟶[SSet]
      correctedQuotientDGObject (dgCospanPullbackObject f g)) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientPostcompositionPathObject T Z) :=
  (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (quotientCospanPostcompositionEndpoints T f g)
        (quotientPostcompositionPathEndpoints T Z))

/-- **Enriched universal property of general cospan pullback squares in
`CorrectedQuotientDGSimplicialCategory`**: for any cospan `X --f→ Z ←g-- Y` and test object `T`,
the enriched mapping simplicial set `Map(T, Cone(biprod.desc f (-g))[-1])` is the strict
simplicial pullback of the Dold--Kan-transported cochain path-pullback diagram
`(f_*, g_*) : Map(T, X) × Map(T, Y) ⟶ Map(T, Z) × Map(T, Z)` along
`(π₀, π₁) : Path(Map(T, Z)) ⟶ Map(T, Z) × Map(T, Z)`. -/
theorem correctedQuotientDGCospanPullbackEnrichedHom_isPullback
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (correctedQuotientDGCospanPullbackPathPullbackFst T f g)
      (correctedQuotientDGCospanPullbackPathPullbackSnd T f g)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientCospanPostcompositionEndpoints T f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionPathEndpoints T Z)) := by
  apply (quotientNonpositiveDoldKanSSet_map_isPullback
    (quotientCospanPostcompositionPathPullback_isPullback T f g)).of_iso'
    (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
