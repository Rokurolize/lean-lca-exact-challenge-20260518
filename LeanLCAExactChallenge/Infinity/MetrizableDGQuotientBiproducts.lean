/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientPointed
import LeanLCAExactChallenge.Infinity.ScratchCorrectedWeakEquivalenceEdge
import LeanLCAExactChallenge.Infinity.EnrichedMappingCylinderWhiskering
import LeanLCAExactChallenge.Infinity.StableSquareCalculusConstruction

/-!
# Finite biproducts in the corrected Drinfeld DG quotient

This file establishes finite biproducts and binary products/coproducts in the corrected
Drinfeld DG quotient at three levels:

1. **Cochain level (`QuotientDGCochain`)**: using the additive precomposition and
   postcomposition actions of bounded-complex morphisms on `quotientCoefficientCochainComplex`,
   we construct canonical biproduct isomorphisms
   `quotientCoefficientCochainComplex (X ⊞ Y) T ≅ quotientCoefficientCochainComplex X T ⊞ quotientCoefficientCochainComplex Y T`
   and
   `quotientCoefficientCochainComplex T (X ⊞ Y) ≅ quotientCoefficientCochainComplex T X ⊞ quotientCoefficientCochainComplex T Y`.
2. **Simplicial enrichment level (`CorrectedQuotientDGSimplicialCategory`)**: proving that
   nonpositive truncation followed by Dold--Kan and forgetting module structure preserves
   binary products, we transport both
   cochain biproduct isomorphisms through nonpositive truncation, Dold--Kan, and the forgetful
   functor to strict simplicial product isomorphisms on enriched Hom objects.
3. **Quasicategory level (`correctedQuotientDGQCat`)**: we package binary biproducts as a
   strict simplicially enriched functor `⊞ : C × C ⟶ C`, construct the strict unit-graded
   enriched natural transformations and triangle identities for both `Δ ⊣ ⊞` and `⊞ ⊣ Δ`,
   and transport them through `EnrichedMappingCylinder.coherentNerveTwoCell` to prove
   `HasLimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat` and
   `HasColimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat` matching
   `Infinity/Limits.lean`.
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
open Opposite Simplicial QuotientDoldKanMonoidal
open scoped MonoidalCategory Bicategory ZeroObject

/-! ### Part 1: Additive precomposition, postcomposition, and cochain biproducts -/

local instance complexCategory_hasBinaryBiproducts :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

theorem quotientOriginalMorphismElement_id' (K : ComplexCategory) :
    quotientOriginalMorphismElement (𝟙 K) = quotientIdentityElement K := by
  rfl

theorem quotientOriginalMorphismElement_zero' (K L : ComplexCategory) :
    quotientOriginalMorphismElement (0 : K ⟶ L) = 0 := by
  unfold quotientOriginalMorphismElement
  change (originalHomInclusion K L 0).hom
    (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map (0 : K ⟶ L)))) = 0
  rw [Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero]
  exact quotientOriginalCochainElement_zero K L 0

theorem quotientOriginalMorphismElement_comp' {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) :
    quotientCompose (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement g) =
      quotientOriginalMorphismElement (f ≫ g) := by
  let fc : (dgHomZModuleCochainComplex K L).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom f.hom
  let gc : (dgHomZModuleCochainComplex L M).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom g.hom
  have hcomp := quotientOriginalCochainElement_comp K L M gc fc
  have hdeg : Int.add_comm (0 : ℤ) 0 = rfl := Subsingleton.elim _ _
  rw [hdeg, eqToHom_refl] at hcomp
  change quotientCompose (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement g) =
    quotientOriginalCochainElement
      ((dgCochainCompTensorReversed K L M rfl).hom (gc ⊗ₜ[ℤ] fc)) at hcomp
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  rw [hcomp]
  unfold quotientOriginalCochainElement quotientOriginalMorphismElement fc gc
  congr 2
  exact (CochainComplex.HomComplex.Cochain.ofHom_comp f.hom g.hom).symm

theorem quotientOriginalMorphismElement_add' {K L : ComplexCategory} (f g : K ⟶ L) :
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
    change ((f + g).hom).f p = (f.hom).f p + (g.hom).f p
    rfl
  change (originalHomInclusion K L 0).hom (ULift.up cfg) =
    (originalHomInclusion K L 0).hom (ULift.up cf) +
    (originalHomInclusion K L 0).hom (ULift.up cg)
  rw [h2]
  exact map_add (originalHomInclusion K L 0).hom (ULift.up cf) (ULift.up cg)

private theorem quotientCompose_assoc_cast_biprod
    (W X Y Z : ComplexCategory) (p q r pq qr n : ℤ)
    (hpq : p + q = pq) (hqr : q + r = qr) (hl : p + qr = n) (hr : pq + r = n)
    (x : quotientGradedModule W X p)
    (y : quotientGradedModule X Y q)
    (z : quotientGradedModule Y Z r) :
    (eqToHom (congrArg (quotientGradedModule W Z) hl)).hom
      (quotientCompositionMap W X Z p qr x
        ((eqToHom (congrArg (quotientGradedModule X Z) hqr)).hom
          (quotientCompositionMap X Y Z q r y z))) =
    (eqToHom (congrArg (quotientGradedModule W Z) hr)).hom
      (quotientCompositionMap W Y Z pq r
        ((eqToHom (congrArg (quotientGradedModule W Y) hpq)).hom
          (quotientCompositionMap W X Y p q x y)) z) := by
  subst hpq
  subst hqr
  have hassoc := quotientCompositionMap_assoc W X Y Z p q r x y z
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  have h : (eqToHom (congrArg (quotientGradedModule W Z) hl)).hom
      ((eqToHom (congrArg (quotientGradedModule W Z) (Int.add_assoc p q r))).hom
        (quotientCompositionMap W Y Z (p + q) r
          (quotientCompositionMap W X Y p q x y) z)) =
      (eqToHom (congrArg (quotientGradedModule W Z) hr)).hom
        (quotientCompositionMap W Y Z (p + q) r
          (quotientCompositionMap W X Y p q x y) z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans]
  rw [hassoc] at h
  exact h

/-- Precomposition on `quotientCoefficientCochainComplex` by a closed degree-zero quotient
element. -/
def quotientBiprodPrecompositionMap
    (X Y T : ComplexCategory)
    (u : quotientGradedModule X Y 0)
    (hu : (quotientTotalDifferential X Y 0).hom u = 0) :
    quotientCoefficientCochainComplex Y T ⟶ quotientCoefficientCochainComplex X T where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars
      ((eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add n))).hom.comp
        (quotientCompositionMap X Y T 0 n u)))
  comm' i j hij := by
    cases hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let α0 : quotientGradedModule Y T i := α.down
    rw [quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    symm
    change (eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add (i + 1)))).hom
        (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0)) =
      (quotientTotalDifferential X T i).hom
        ((eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add i))).hom
          (quotientCompositionMap X Y T 0 i u α0))
    have hleib := quotientCompositionMap_d X Y T 0 i u α0
    simp only [hu, LinearMap.zero_apply, map_zero, Units.smul_def,
      zsmul_zero, add_zero] at hleib
    have hd_eqToHom : ∀ (a b : ℤ) (hab : a = b),
        quotientTotalDifferential X T a ≫
          eqToHom (congrArg (quotientGradedModule X T) (congrArg (· + 1) hab)) =
        eqToHom (congrArg (quotientGradedModule X T) hab) ≫
          quotientTotalDifferential X T b := by
      intro a b hab
      subst hab
      simp
    have hcomm := congrArg (fun f ↦ f.hom (quotientCompositionMap X Y T 0 i u α0))
      (hd_eqToHom (0 + i) i (Int.zero_add i))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    have hcast :
        (eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add (i + 1)))).hom
          (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0)) =
        (eqToHom (congrArg (quotientGradedModule X T)
          (show (0 + i) + 1 = i + 1 by omega))).hom
          ((eqToHom (congrArg (quotientGradedModule X T) (rightLeibnizDegreeEq 0 i))).hom
            (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0))) := by
      have htrans : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c) (x : quotientGradedModule X T a),
          (eqToHom (congrArg (quotientGradedModule X T) (hab.trans hbc))).hom x =
            (eqToHom (congrArg (quotientGradedModule X T) hbc)).hom
              ((eqToHom (congrArg (quotientGradedModule X T) hab)).hom x) := by
        intro a b c hab hbc x
        subst hab
        subst hbc
        rfl
      exact htrans _ _ _ (rightLeibnizDegreeEq 0 i) (show (0 + i) + 1 = i + 1 by omega) _
    rw [hcast, ← hleib]
    exact hcomm

/-- Precomposition on `quotientCoefficientCochainComplex` induced by a bounded-complex
morphism. -/
def quotientBiprodPrecomposition
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex L T ⟶ quotientCoefficientCochainComplex K T :=
  quotientBiprodPrecompositionMap K L T
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem quotientBiprodPrecomposition_comp
    (T : ComplexCategory) {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    quotientBiprodPrecomposition T g ≫ quotientBiprodPrecomposition T f =
      quotientBiprodPrecomposition T (f ≫ g) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement f)
        ((eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
          (quotientCompositionMap L M T 0 n (quotientOriginalMorphismElement g) α.down))) =
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K M T 0 n (quotientOriginalMorphismElement (f ≫ g)) α.down)
  rw [quotientCompose_assoc_cast_biprod K L M T 0 0 n 0 n n rfl (Int.zero_add n)
    (Int.zero_add n) (Int.zero_add n)]
  simp only [eqToHom_refl, ModuleCat.hom_id]
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K M T 0 n
        (quotientCompose (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g))
        α.down) = _
  rw [quotientOriginalMorphismElement_comp']

theorem quotientBiprodPrecomposition_id (T K : ComplexCategory) :
    quotientBiprodPrecomposition T (𝟙 K) = 𝟙 (quotientCoefficientCochainComplex K T) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K K T 0 n (quotientOriginalMorphismElement (𝟙 K)) α.down) =
    α.down
  rw [quotientOriginalMorphismElement_id']
  exact quotientCompositionMap_left_unit K T n α.down

theorem quotientBiprodPrecomposition_zero (T K L : ComplexCategory) :
    quotientBiprodPrecomposition T (0 : K ⟶ L) = 0 := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement (0 : K ⟶ L)) α.down) =
    0
  rw [quotientOriginalMorphismElement_zero']
  simp

theorem quotientBiprodPrecomposition_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    quotientBiprodPrecomposition T (f + g) =
      quotientBiprodPrecomposition T f + quotientBiprodPrecomposition T g := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement (f + g)) α.down) =
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement f) α.down) +
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement g) α.down)
  rw [quotientOriginalMorphismElement_add', map_add, LinearMap.add_apply, map_add]

/-- Postcomposition on `quotientCoefficientCochainComplex` by a closed degree-zero quotient
element. -/
private def quotientPostcompositionLinearMap
    (T X Y : ComplexCategory) (n : ℤ) (u : quotientGradedModule X Y 0) :
    quotientGradedModule T X n →ₗ[ℤ] quotientGradedModule T Y n :=
  { toFun := fun α ↦
      (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero n))).hom
        (quotientCompositionMap T X Y n 0 α u)
    map_add' := fun a b ↦ by simp
    map_smul' := fun r a ↦ by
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
      exact (map_zsmul (eqToHom (congrArg (quotientGradedModule T Y) (Int.add_zero n))).hom.toAddMonoidHom
        r ((quotientCompositionMap T X Y n 0 a) u)).trans h2.symm }

def quotientBiprodPostcompositionMap
    (T X Y : ComplexCategory)
    (u : quotientGradedModule X Y 0)
    (hu : (quotientTotalDifferential X Y 0).hom u = 0) :
    quotientCoefficientCochainComplex T X ⟶ quotientCoefficientCochainComplex T Y where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientPostcompositionLinearMap T X Y n u))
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
        subst hab
        subst hbc
        rfl
      exact htrans _ _ _ (leftLeibnizDegreeEq i 0) (show (i + 0) + 1 = i + 1 by omega) _
    rw [hcast, ← hleib]
    exact hcomm

/-- Postcomposition on `quotientCoefficientCochainComplex` induced by a bounded-complex
morphism. -/
def quotientBiprodPostcomposition
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex T K ⟶ quotientCoefficientCochainComplex T L :=
  quotientBiprodPostcompositionMap T K L
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem quotientBiprodPostcomposition_comp
    (T : ComplexCategory) {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    quotientBiprodPostcomposition T f ≫ quotientBiprodPostcomposition T g =
      quotientBiprodPostcomposition T (f ≫ g) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T L M n 0
        ((eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
          (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement f)))
        (quotientOriginalMorphismElement g)) =
    (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T K M n 0 α.down (quotientOriginalMorphismElement (f ≫ g)))
  rw [← quotientCompose_assoc_cast_biprod T K L M n 0 0 n 0 n (Int.add_zero n) rfl
    (Int.add_zero n) (Int.add_zero n)]
  simp only [eqToHom_refl, ModuleCat.hom_id]
  change (eqToHom (congrArg (quotientGradedModule T M) (Int.add_zero n))).hom
      (quotientCompositionMap T K M n 0 α.down
        (quotientCompose (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g))) = _
  rw [quotientOriginalMorphismElement_comp']

theorem quotientBiprodPostcomposition_id (T K : ComplexCategory) :
    quotientBiprodPostcomposition T (𝟙 K) = 𝟙 (quotientCoefficientCochainComplex T K) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T K) (Int.add_zero n))).hom
      (quotientCompositionMap T K K n 0 α.down (quotientOriginalMorphismElement (𝟙 K))) =
    α.down
  rw [quotientOriginalMorphismElement_id']
  exact quotientCompositionMap_right_unit T K n α.down

theorem quotientBiprodPostcomposition_zero (T K L : ComplexCategory) :
    quotientBiprodPostcomposition T (0 : K ⟶ L) = 0 := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement (0 : K ⟶ L))) =
    0
  rw [quotientOriginalMorphismElement_zero']
  simp

theorem quotientBiprodPostcomposition_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    quotientBiprodPostcomposition T (f + g) =
      quotientBiprodPostcomposition T f + quotientBiprodPostcomposition T g := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement (f + g))) =
    (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement f)) +
    (eqToHom (congrArg (quotientGradedModule T L) (Int.add_zero n))).hom
      (quotientCompositionMap T K L n 0 α.down (quotientOriginalMorphismElement g))
  rw [quotientOriginalMorphismElement_add', map_add, map_add]

/-- In the corrected Drinfeld DG quotient, contravariant mapping out of a finite biproduct
`X ⊞ Y` splits canonically as the biproduct of cochain complexes. -/
noncomputable def quotientCoefficientCochainComplexBiprodLeftIso
    (X Y T : ComplexCategory) :
    quotientCoefficientCochainComplex (X ⊞ Y) T ≅
      quotientCoefficientCochainComplex X T ⊞ quotientCoefficientCochainComplex Y T where
  hom := biprod.lift (quotientBiprodPrecomposition T (biprod.inl : X ⟶ X ⊞ Y))
    (quotientBiprodPrecomposition T (biprod.inr : Y ⟶ X ⊞ Y))
  inv := biprod.desc (quotientBiprodPrecomposition T (biprod.fst : X ⊞ Y ⟶ X))
    (quotientBiprodPrecomposition T (biprod.snd : X ⊞ Y ⟶ Y))
  hom_inv_id := by
    rw [biprod.lift_desc, quotientBiprodPrecomposition_comp, quotientBiprodPrecomposition_comp,
      ← quotientBiprodPrecomposition_add, biprod.total, quotientBiprodPrecomposition_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
          quotientBiprodPrecomposition_comp, biprod.inl_fst, quotientBiprodPrecomposition_id,
          Category.comp_id, biprod.inl_fst]
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
          quotientBiprodPrecomposition_comp, biprod.inr_fst, quotientBiprodPrecomposition_zero,
          Category.comp_id, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
          quotientBiprodPrecomposition_comp, biprod.inl_snd, quotientBiprodPrecomposition_zero,
          Category.comp_id, biprod.inr_fst]
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
          quotientBiprodPrecomposition_comp, biprod.inr_snd, quotientBiprodPrecomposition_id,
          Category.comp_id, biprod.inr_snd]

/-- In the corrected Drinfeld DG quotient, covariant mapping into a finite biproduct `X ⊞ Y`
splits canonically as the biproduct of cochain complexes. -/
noncomputable def quotientCoefficientCochainComplexBiprodRightIso
    (T X Y : ComplexCategory) :
    quotientCoefficientCochainComplex T (X ⊞ Y) ≅
      quotientCoefficientCochainComplex T X ⊞ quotientCoefficientCochainComplex T Y where
  hom := biprod.lift (quotientBiprodPostcomposition T (biprod.fst : X ⊞ Y ⟶ X))
    (quotientBiprodPostcomposition T (biprod.snd : X ⊞ Y ⟶ Y))
  inv := biprod.desc (quotientBiprodPostcomposition T (biprod.inl : X ⟶ X ⊞ Y))
    (quotientBiprodPostcomposition T (biprod.inr : Y ⟶ X ⊞ Y))
  hom_inv_id := by
    rw [biprod.lift_desc, quotientBiprodPostcomposition_comp, quotientBiprodPostcomposition_comp,
      ← quotientBiprodPostcomposition_add, biprod.total, quotientBiprodPostcomposition_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
          quotientBiprodPostcomposition_comp, biprod.inl_fst, quotientBiprodPostcomposition_id,
          Category.comp_id, biprod.inl_fst]
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
          quotientBiprodPostcomposition_comp, biprod.inl_snd, quotientBiprodPostcomposition_zero,
          Category.comp_id, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
          quotientBiprodPostcomposition_comp, biprod.inr_fst, quotientBiprodPostcomposition_zero,
          Category.comp_id, biprod.inr_fst]
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
          quotientBiprodPostcomposition_comp, biprod.inr_snd, quotientBiprodPostcomposition_id,
          Category.comp_id, biprod.inr_snd]

/-! ### Part 2: Transport through truncation and Dold--Kan to strict simplicial products -/

/-- Nonpositive smart truncation followed by Dold--Kan and forgetting module structure. -/
def quotientBiprodDoldKanSSetFunctor :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ ⥤ SSet.{1} :=
  ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{1} QuotientCoefficientRing) ⋙
    quotientModuleDoldKanEquivalence.inverse ⋙
      quotientCoefficientSimplicialForget

local instance quotientBiprodSimplicialForget_preservesLimits :
    PreservesLimits quotientCoefficientSimplicialForget :=
  preservesLimits_of_evaluation quotientCoefficientSimplicialForget (fun k ↦ by
    change PreservesLimits
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{1} QuotientCoefficientRing)).obj k ⋙
        forget (ModuleCat.{1} QuotientCoefficientRing))
    infer_instance)

private theorem quotient_truncLE'_map_add
    {K L : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ} (f g : K ⟶ L) :
    HomologicalComplex.truncLE'Map (f + g) ComplexShape.embeddingDownNat =
      HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat +
      HomologicalComplex.truncLE'Map g ComplexShape.embeddingDownNat := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (HomologicalComplex.truncLE'Map (f + g) ComplexShape.embeddingDownNat).f i =
    (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat).f i +
    (HomologicalComplex.truncLE'Map g ComplexShape.embeddingDownNat).f i
  by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE i
  · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (f + g)
      ComplexShape.embeddingDownNat hb rfl,
      HomologicalComplex.truncLE'Map_f_eq_cyclesMap f
      ComplexShape.embeddingDownNat hb rfl,
      HomologicalComplex.truncLE'Map_f_eq_cyclesMap g
      ComplexShape.embeddingDownNat hb rfl]
    have hcyc : HomologicalComplex.cyclesMap (f + g) (ComplexShape.embeddingDownNat.f i) =
        HomologicalComplex.cyclesMap f (ComplexShape.embeddingDownNat.f i) +
        HomologicalComplex.cyclesMap g (ComplexShape.embeddingDownNat.f i) := by
      rw [← cancel_mono (L.iCycles (ComplexShape.embeddingDownNat.f i))]
      simp [Preadditive.add_comp, Preadditive.comp_add]
    rw [hcyc]
    simp [Preadditive.add_comp, Preadditive.comp_add]
  · rw [HomologicalComplex.truncLE'Map_f_eq (f + g)
      ComplexShape.embeddingDownNat hb rfl,
      HomologicalComplex.truncLE'Map_f_eq f
      ComplexShape.embeddingDownNat hb rfl,
      HomologicalComplex.truncLE'Map_f_eq g
      ComplexShape.embeddingDownNat hb rfl]
    simp

private theorem quotient_truncLE'_map_zero
    (K L : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ) :
    HomologicalComplex.truncLE'Map (0 : K ⟶ L) ComplexShape.embeddingDownNat = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE i
  · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (0 : K ⟶ L)
      ComplexShape.embeddingDownNat hb rfl, HomologicalComplex.cyclesMap_zero]
    simp
  · rw [HomologicalComplex.truncLE'Map_f_eq (0 : K ⟶ L)
      ComplexShape.embeddingDownNat hb rfl]
    simp

local instance quotientTruncLEFunctorAdditive :
    (ComplexShape.embeddingDownNat.truncLE'Functor
      (ModuleCat.{1} QuotientCoefficientRing)).Additive where
  map_add := by
    intro _ _ f g
    exact quotient_truncLE'_map_add f g

/-- Nonpositive smart truncation preserves binary products of `QuotientCoefficientRing`-cochain
complexes. -/
noncomputable instance quotientTruncLEFunctor_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair)
      (ComplexShape.embeddingDownNat.truncLE'Functor
        (ModuleCat.{1} QuotientCoefficientRing)) :=
  { preservesLimit := fun {K} ↦
      let F := ComplexShape.embeddingDownNat.truncLE'Functor
        (ModuleCat.{1} QuotientCoefficientRing)
      let A := K.obj ⟨WalkingPair.left⟩
      let B := K.obj ⟨WalkingPair.right⟩
      let e : K ≅ pair A B := diagramIsoPair K
      haveI : PreservesLimit (pair A B) F :=
        preservesLimit_of_preserves_limit_cone
          (BinaryBiproduct.isLimit A B)
          { lift := fun s ↦
              let f₁ : s.pt ⟶ F.obj A := s.π.app ⟨WalkingPair.left⟩
              let f₂ : s.pt ⟶ F.obj B := s.π.app ⟨WalkingPair.right⟩
              f₁ ≫ F.map (biprod.inl : A ⟶ A ⊞ B) +
              f₂ ≫ F.map (biprod.inr : B ⟶ A ⊞ B)
            fac := fun s j ↦ by
              let f₁ : s.pt ⟶ F.obj A := s.π.app ⟨WalkingPair.left⟩
              let f₂ : s.pt ⟶ F.obj B := s.π.app ⟨WalkingPair.right⟩
              rcases j with ⟨_ | _⟩
              · change (f₁ ≫ F.map biprod.inl + f₂ ≫ F.map biprod.inr) ≫ F.map biprod.fst = f₁
                simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp,
                  biprod.inl_fst, biprod.inr_fst, F.map_id, F.map_zero,
                  Category.comp_id, comp_zero, add_zero]
              · change (f₁ ≫ F.map biprod.inl + f₂ ≫ F.map biprod.inr) ≫ F.map biprod.snd = f₂
                simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp,
                  biprod.inl_snd, biprod.inr_snd, F.map_id, F.map_zero,
                  Category.comp_id, comp_zero, zero_add]
            uniq := fun s m hm ↦ by
              let f₁ : s.pt ⟶ F.obj A := s.π.app ⟨WalkingPair.left⟩
              let f₂ : s.pt ⟶ F.obj B := s.π.app ⟨WalkingPair.right⟩
              let m' : s.pt ⟶ F.obj (A ⊞ B) := m
              have hm₁ : m' ≫ F.map (biprod.fst : A ⊞ B ⟶ A) = f₁ := hm ⟨WalkingPair.left⟩
              have hm₂ : m' ≫ F.map (biprod.snd : A ⊞ B ⟶ B) = f₂ := hm ⟨WalkingPair.right⟩
              calc
                m' = m' ≫ F.map (𝟙 (A ⊞ B)) := by rw [F.map_id, Category.comp_id]
                _ = m' ≫ F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
                      rw [biprod.total]
                _ = (m' ≫ F.map biprod.fst) ≫ F.map biprod.inl +
                    (m' ≫ F.map biprod.snd) ≫ F.map biprod.inr := by
                      simp only [F.map_add, F.map_comp, Preadditive.comp_add, Category.assoc]
                _ = f₁ ≫ F.map biprod.inl + f₂ ≫ F.map biprod.inr := by
                      rw [hm₁, hm₂] }
      preservesLimit_of_iso_diagram F e.symm }

/-- Nonpositive smart truncation followed by Dold--Kan and forgetting module structure preserves
binary products. -/
noncomputable instance quotientBiprodDoldKanSSetFunctor_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair)
      quotientBiprodDoldKanSSetFunctor := by
  dsimp only [quotientBiprodDoldKanSSetFunctor]
  infer_instance

/-- Canonical simplicial product comparison for `quotientBiprodDoldKanSSetFunctor` on a
biproduct of cochain complexes. -/
noncomputable def quotientBiprodDoldKanSSetBiprodIso
    (A B : QuotientDGCochain) :
    quotientBiprodDoldKanSSetFunctor.obj (A ⊞ B) ≅
      quotientBiprodDoldKanSSetFunctor.obj A ⨯
        quotientBiprodDoldKanSSetFunctor.obj B :=
  quotientBiprodDoldKanSSetFunctor.mapIso (biprod.isoProd A B) ≪≫
    PreservesLimitPair.iso quotientBiprodDoldKanSSetFunctor A B

/-- Strict simplicial product isomorphism on enriched Hom objects out of `X ⊞ Y` in
`CorrectedQuotientDGSimplicialCategory`. -/
noncomputable def correctedQuotientDGEnrichedHomBiprodLeftIso
    (X Y T : ComplexCategory) :
    (correctedQuotientDGObject (X ⊞ Y) ⟶[SSet] correctedQuotientDGObject T) ≅
      (correctedQuotientDGObject X ⟶[SSet] correctedQuotientDGObject T) ⨯
        (correctedQuotientDGObject Y ⟶[SSet] correctedQuotientDGObject T) :=
  quotientBiprodDoldKanSSetFunctor.mapIso
      (quotientCoefficientCochainComplexBiprodLeftIso X Y T) ≪≫
    quotientBiprodDoldKanSSetBiprodIso
      (quotientCoefficientCochainComplex X T)
      (quotientCoefficientCochainComplex Y T)

/-- Strict simplicial product isomorphism on enriched Hom objects into `X ⊞ Y` in
`CorrectedQuotientDGSimplicialCategory`. -/
noncomputable def correctedQuotientDGEnrichedHomBiprodRightIso
    (T X Y : ComplexCategory) :
    (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject (X ⊞ Y)) ≅
      (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject X) ⨯
        (correctedQuotientDGObject T ⟶[SSet] correctedQuotientDGObject Y) :=
  quotientBiprodDoldKanSSetFunctor.mapIso
      (quotientCoefficientCochainComplexBiprodRightIso T X Y) ≪≫
    quotientBiprodDoldKanSSetBiprodIso
      (quotientCoefficientCochainComplex T X)
      (quotientCoefficientCochainComplex T Y)

/-! ### Part 3A: Additive and bilinear simplicial-category laws in the corrected quotient -/

local instance correctedQuotientDG_homObj_addCommGroup
    (X Y : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ) :
    AddCommGroup ((X ⟶[SSet] Y).obj U) :=
  (((show CorrectedQuotientDGSimplicialModuleCategoryOp from X) ⟶[CorrectedQuotientDGSimp]
    (show CorrectedQuotientDGSimplicialModuleCategoryOp from Y)).obj U).isAddCommGroup

/-- The morphism in `CorrectedQuotientDGSimplicialCategory` represented by an ordinary
bounded-complex morphism `f : K ⟶ L`. -/
noncomputable def correctedQuotientDGBiprodMorphism {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGObject K ⟶ correctedQuotientDGObject L :=
  correctedQuotientDGMorphismOfClosed
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem correctedQuotientDGBiprodMorphism_comp {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) :
    correctedQuotientDGBiprodMorphism f ≫ correctedQuotientDGBiprodMorphism g =
      correctedQuotientDGBiprodMorphism (f ≫ g) := by
  unfold correctedQuotientDGBiprodMorphism
  rw [correctedQuotientDGMorphismOfClosed_comp]
  congr 1
  exact quotientOriginalMorphismElement_comp' f g

theorem correctedQuotientDGBiprodMorphism_id (K : ComplexCategory) :
    correctedQuotientDGBiprodMorphism (𝟙 K) = 𝟙 (correctedQuotientDGObject K) := by
  unfold correctedQuotientDGBiprodMorphism correctedQuotientDGMorphismOfClosed
  let Kchain : ForgetEnrichment QuotientDGChain CorrectedQuotientDGCategory :=
    ForgetEnrichment.of QuotientDGChain (show CorrectedQuotientDGCategory from Opposite.op K)
  change correctedQuotientDGChainToSimplicialCategory.map
      (Opposite.op (quotientDGChainMorphismOfClosed (quotientOriginalMorphismElement (𝟙 K))
        (quotientOriginalMorphismElement_closed (𝟙 K)))) =
    𝟙 (correctedQuotientDGChainToSimplicialCategory.obj (Opposite.op Kchain))
  rw [← correctedQuotientDGChainToSimplicialCategory.map_id]
  congr 1

private theorem quotientCoefficientForget_μ_apply
    (M N : ModuleCat.{1} QuotientCoefficientRing) (a : M) (b : N) :
    Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) M N (a, b) =
      a ⊗ₜ[QuotientCoefficientRing] b := by
  change ((ModuleCat.adj QuotientCoefficientRing).counit.app M ⊗ₘ
      (ModuleCat.adj QuotientCoefficientRing).counit.app N).hom
    ((Functor.OplaxMonoidal.δ (ModuleCat.free QuotientCoefficientRing) M N).hom
      (Finsupp.single (a, b) 1)) = a ⊗ₜ[QuotientCoefficientRing] b
  have hμ := ModuleCat.FreeMonoidal.μIso_inv_freeMk (R := QuotientCoefficientRing)
    (X := (M : Type 1)) (Y := (N : Type 1)) (a, b)
  have hstep := congrArg ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
    ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom) hμ
  change ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
      ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom)
    ((ModuleCat.FreeMonoidal.μIso QuotientCoefficientRing (ToType M) (ToType N)).inv.hom
      (ModuleCat.freeMk (a, b))) = a ⊗ₜ[QuotientCoefficientRing] b
  rw [hstep]
  change (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a) ⊗ₜ[QuotientCoefficientRing]
    (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) =
    a ⊗ₜ[QuotientCoefficientRing] b
  have ha : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a) = a := by
    change Finsupp.linearCombination QuotientCoefficientRing (fun x : M ↦ x) (Finsupp.single a 1) = a
    rw [Finsupp.linearCombination_single, one_smul]
  have hb : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) = b := by
    change Finsupp.linearCombination QuotientCoefficientRing (fun x : N ↦ x) (Finsupp.single b 1) = b
    rw [Finsupp.linearCombination_single, one_smul]
  rw [ha, hb]

private theorem correctedQuotientDG_eComp_add_left
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a₁ a₂ : (X ⟶[SSet] Y).obj U) (b : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U (a₁ + a₂, b) =
      (eComp SSet X Y Z).app U (a₁, b) + (eComp SSet X Y Z).app U (a₂, b) := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  have hμ : ∀ (u : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U)
      (v : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U),
      (eComp SSet X Y Z).app U (u, v) =
        ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
          (u ⊗ₜ[QuotientCoefficientRing] v) := by
    intro u v
    change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
        (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _ (u, v)) = _
    rw [quotientCoefficientForget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.add_tmul, map_add]

private theorem correctedQuotientDG_eComp_add_right
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) (b₁ b₂ : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U (a, b₁ + b₂) =
      (eComp SSet X Y Z).app U (a, b₁) + (eComp SSet X Y Z).app U (a, b₂) := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  have hμ : ∀ (u : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U)
      (v : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U),
      (eComp SSet X Y Z).app U (u, v) =
        ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
          (u ⊗ₜ[QuotientCoefficientRing] v) := by
    intro u v
    change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
        (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _ (u, v)) = _
    rw [quotientCoefficientForget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.tmul_add, map_add]

private theorem correctedQuotientDG_eComp_zero_left
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (b : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U ((0 : (X ⟶[SSet] Y).obj U), b) = 0 := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _
        ((0 : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U), b)) = 0
  rw [quotientCoefficientForget_μ_apply]
  rw [TensorProduct.zero_tmul, map_zero]

private theorem correctedQuotientDG_eComp_zero_right
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) :
    (eComp SSet X Y Z).app U (a, (0 : (Y ⟶[SSet] Z).obj U)) = 0 := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _
        (a, (0 : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U))) = 0
  rw [quotientCoefficientForget_μ_apply]
  rw [TensorProduct.tmul_zero, map_zero]

private theorem correctedQuotientDGBiprodMorphism_eHomEquiv_zero
    (K L : ComplexCategory) (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (correctedQuotientDGBiprodMorphism (0 : K ⟶ L))).app U x = 0 := by
  have h0 : quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (0 : K ⟶ L))
      (quotientOriginalMorphismElement_closed (0 : K ⟶ L)) = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    rw [quotientDGChainMorphismMapOfClosed_f_zero]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).truncLE'XIsoCycles
        ComplexShape.embeddingDownNat rfl ⟨by simp, fun k hk ↦ by
          dsimp [ComplexShape.embeddingDownNat] at hk; omega⟩).hom]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).iCycles 0)]
    dsimp only [quotientDGChainZeroMapOfClosed]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i,
      HomologicalComplex.zero_f_apply, zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (LinearMap.toSpanSingleton QuotientCoefficientRing _
        (ULift.up (quotientOriginalMorphismElement (0 : K ⟶ L)))) r = 0
    rw [quotientOriginalMorphismElement_zero']
    change ULift.up (r.down • (0 : quotientGradedModule K L 0)) = 0
    exact congrArg ULift.up (zsmul_zero r.down)
  change ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (0 : K ⟶ L))
        (quotientOriginalMorphismElement_closed (0 : K ⟶ L)))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) = 0
  rw [h0, Functor.map_zero]
  rfl

local instance quotientModuleDoldKanInverse_additive :
    quotientModuleDoldKanEquivalence.inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem correctedQuotientDGBiprodMorphism_eHomEquiv_add
    {K L : ComplexCategory} (f g : K ⟶ L) (U : SimplexCategoryᵒᵖ)
    (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (correctedQuotientDGBiprodMorphism (f + g))).app U x =
      (eHomEquiv SSet (correctedQuotientDGBiprodMorphism f)).app U x +
      (eHomEquiv SSet (correctedQuotientDGBiprodMorphism g)).app U x := by
  have hadd : quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
      (quotientOriginalMorphismElement_closed (f + g)) =
      quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f) +
      quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g) := by
    apply HomologicalComplex.from_single_hom_ext
    change (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
        (quotientOriginalMorphismElement_closed (f + g))).f 0 =
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f)).f 0 +
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g)).f 0
    rw [quotientDGChainMorphismMapOfClosed_f_zero,
      quotientDGChainMorphismMapOfClosed_f_zero,
      quotientDGChainMorphismMapOfClosed_f_zero]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).truncLE'XIsoCycles
        ComplexShape.embeddingDownNat rfl ⟨by simp, fun k hk ↦ by
          dsimp [ComplexShape.embeddingDownNat] at hk; omega⟩).hom]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).iCycles 0)]
    dsimp only [quotientDGChainZeroMapOfClosed]
    simp only [Preadditive.add_comp, Category.assoc, Iso.inv_hom_id_assoc,
      HomologicalComplex.liftCycles_i]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ULift.up (r.down • quotientOriginalMorphismElement (f + g)) =
      ULift.up (r.down • quotientOriginalMorphismElement f) +
      ULift.up (r.down • quotientOriginalMorphismElement g)
    rw [quotientOriginalMorphismElement_add']
    exact congrArg ULift.up
      (zsmul_add (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g) r.down)
  change ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
        (quotientOriginalMorphismElement_closed (f + g)))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) =
    ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) +
    ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x))
  rw [hadd, Functor.map_add]
  rfl

/-! ### Part 3B: Strict enriched diagonal and biproduct functors and adjunctions -/

private theorem correctedQuotientDG_homObj_map_add
    {X Y : CorrectedQuotientDGSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (a b : (X ⟶[SSet] Y).obj U) :
    (X ⟶[SSet] Y).map θ (a + b) =
      (X ⟶[SSet] Y).map θ a + (X ⟶[SSet] Y).map θ b := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  exact map_add (((Xm ⟶[CorrectedQuotientDGSimp] Ym).map θ).hom) a b

private theorem correctedQuotientDG_eHomWhiskerLeft_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U f =
      (eComp SSet X Y Z).app U (f, (eHomEquiv SSet g).app U PUnit.unit) := rfl

private theorem correctedQuotientDG_eHomWhiskerRight_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) (g : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet f Z).app U g =
      (eComp SSet X Y Z).app U ((eHomEquiv SSet f).app U PUnit.unit, g) := rfl

private theorem correctedQuotientDG_eHomWhiskerLeft_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a b : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U (a + b) =
      (eHomWhiskerLeft SSet X g).app U a + (eHomWhiskerLeft SSet X g).app U b :=
  correctedQuotientDG_eComp_add_left X Y Z U a b ((eHomEquiv SSet g).app U PUnit.unit)

private theorem correctedQuotientDG_eHomWhiskerRight_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) (a b : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet f Z).app U (a + b) =
      (eHomWhiskerRight SSet f Z).app U a + (eHomWhiskerRight SSet f Z).app U b :=
  correctedQuotientDG_eComp_add_right X Y Z U ((eHomEquiv SSet f).app U PUnit.unit) a b

private theorem correctedQuotientDG_eHomWhiskerLeft_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) :
    (eHomWhiskerLeft SSet X g).app U (0 : (X ⟶[SSet] Y).obj U) = 0 :=
  correctedQuotientDG_eComp_zero_left X Y Z U ((eHomEquiv SSet g).app U PUnit.unit)

private theorem correctedQuotientDG_eHomWhiskerRight_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) :
    (eHomWhiskerRight SSet f Z).app U (0 : (Y ⟶[SSet] Z).obj U) = 0 :=
  correctedQuotientDG_eComp_zero_right X Y Z U ((eHomEquiv SSet f).app U PUnit.unit)

private theorem correctedQuotientDG_eHomWhiskerLeft_biprod_zero
    (X : CorrectedQuotientDGSimplicialCategory) {K L : ComplexCategory}
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] correctedQuotientDGObject K).obj U) :
    (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism (0 : K ⟶ L))).app U f = 0 := by
  rw [correctedQuotientDG_eHomWhiskerLeft_apply,
    correctedQuotientDGBiprodMorphism_eHomEquiv_zero,
    correctedQuotientDG_eComp_zero_right]

private theorem correctedQuotientDG_eHomWhiskerRight_biprod_zero
    {K L : ComplexCategory} (Z : CorrectedQuotientDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (g : (correctedQuotientDGObject L ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism (0 : K ⟶ L)) Z).app U g = 0 := by
  rw [correctedQuotientDG_eHomWhiskerRight_apply,
    correctedQuotientDGBiprodMorphism_eHomEquiv_zero,
    correctedQuotientDG_eComp_zero_left]

private theorem correctedQuotientDG_eHomWhiskerLeft_biprod_add
    (X : CorrectedQuotientDGSimplicialCategory) {K L : ComplexCategory} (g₁ g₂ : K ⟶ L)
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] correctedQuotientDGObject K).obj U) :
    (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism (g₁ + g₂))).app U f =
      (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism g₁)).app U f +
      (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism g₂)).app U f := by
  rw [correctedQuotientDG_eHomWhiskerLeft_apply,
    correctedQuotientDGBiprodMorphism_eHomEquiv_add,
    correctedQuotientDG_eComp_add_right]
  rfl

private theorem correctedQuotientDG_eHomWhiskerRight_biprod_add
    {K L : ComplexCategory} (f₁ f₂ : K ⟶ L) (Z : CorrectedQuotientDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (g : (correctedQuotientDGObject L ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism (f₁ + f₂)) Z).app U g =
      (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism f₁) Z).app U g +
      (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism f₂) Z).app U g := by
  rw [correctedQuotientDG_eHomWhiskerRight_apply,
    correctedQuotientDGBiprodMorphism_eHomEquiv_add,
    correctedQuotientDG_eComp_add_left]
  rfl

private theorem sset_enriched_eComp_assoc_apply
    {C : Type*} [EnrichedCategory SSet.{1} C]
    {W X Y Z : C} (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet] X).obj U) (g : (X ⟶[SSet] Y).obj U) (h : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet W Y Z).app U ((eComp SSet W X Y).app U (f, g), h) =
      (eComp SSet W X Z).app U (f, (eComp SSet X Y Z).app U (g, h)) :=
  congrArg (fun k ↦ k.app U (f, (g, h))) (e_assoc SSet W X Y Z)

private theorem correctedQuotientDG_eComp_assoc_apply
    {W X Y Z : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet] X).obj U) (g : (X ⟶[SSet] Y).obj U) (h : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet W Y Z).app U ((eComp SSet W X Y).app U (f, g), h) =
      (eComp SSet W X Z).app U (f, (eComp SSet X Y Z).app U (g, h)) :=
  sset_enriched_eComp_assoc_apply U f g h

private theorem correctedQuotientDG_eComp_whisker_sandwich
    {A K L B L' M C : CorrectedQuotientDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ)
    (p : A ⟶ K) (i : L ⟶ B) (q : B ⟶ L') (j : M ⟶ C)
    (f : (K ⟶[SSet] L).obj U) (g : (L' ⟶[SSet] M).obj U) :
    (eComp SSet A B C).app U
      ((eHomWhiskerLeft SSet A i).app U ((eHomWhiskerRight SSet p L).app U f),
       (eHomWhiskerLeft SSet B j).app U ((eHomWhiskerRight SSet q M).app U g)) =
    (eHomWhiskerLeft SSet A j).app U
      ((eHomWhiskerRight SSet p M).app U
        ((eComp SSet K L' M).app U
          ((eHomWhiskerLeft SSet K (i ≫ q)).app U f, g))) := by
  simp only [correctedQuotientDG_eHomWhiskerLeft_apply,
    correctedQuotientDG_eHomWhiskerRight_apply]
  have hiq : (eHomEquiv SSet (i ≫ q)).app U PUnit.unit =
      (eComp SSet L B L').app U
        ((eHomEquiv SSet i).app U PUnit.unit, (eHomEquiv SSet q).app U PUnit.unit) := by
    have h := congrArg (fun k ↦ k.app U PUnit.unit) (eHomEquiv_comp SSet i q)
    exact h
  rw [hiq]
  simp only [correctedQuotientDG_eComp_assoc_apply]

private theorem correctedQuotientDG_eHomWhiskerLeft_comp_apply
    {X Y Z W : CorrectedQuotientDGSimplicialCategory} (f : Y ⟶ Z) (g : Z ⟶ W)
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U ((eHomWhiskerLeft SSet X f).app U a) =
      (eHomWhiskerLeft SSet X (f ≫ g)).app U a := by
  exact congrArg (fun k ↦ k.app U a) (eHomWhiskerLeft_comp SSet X f g).symm

private theorem correctedQuotientDG_eHomWhiskerRight_comp_apply
    {X Y Z W : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a : (Z ⟶[SSet] W).obj U) :
    (eHomWhiskerRight SSet f W).app U ((eHomWhiskerRight SSet g W).app U a) =
      (eHomWhiskerRight SSet (f ≫ g) W).app U a := by
  exact congrArg (fun k ↦ k.app U a) (eHomWhiskerRight_comp SSet f g W).symm

private theorem correctedQuotientDG_eHomWhisker_comm_apply
    {W X Y Z : CorrectedQuotientDGSimplicialCategory} (f : W ⟶ X) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet W g).app U ((eHomWhiskerRight SSet f Y).app U a) =
      (eHomWhiskerRight SSet f Z).app U ((eHomWhiskerLeft SSet X g).app U a) := by
  simp only [correctedQuotientDG_eHomWhiskerLeft_apply,
    correctedQuotientDG_eHomWhiskerRight_apply,
    correctedQuotientDG_eComp_assoc_apply]

/-- The pointwise product simplicial category `C × C` for the corrected Drinfeld DG quotient. -/
abbrev CorrectedQuotientDGProductSimplicialCategory :=
  SimplicialCategoryProduct
    CorrectedQuotientDGSimplicialCategory
    CorrectedQuotientDGSimplicialCategory

/-- The underlying bounded complex of an object of `CorrectedQuotientDGSimplicialCategory`. -/
abbrev correctedQuotientDGUnderlying (X : CorrectedQuotientDGSimplicialCategory) :
    ComplexCategory :=
  correctedQuotientDGObjectEquiv.symm X

/-- The strict enriched diagonal functor `Δ : C ⥤[SSet] C × C`. -/
noncomputable def correctedQuotientDGDiagonalEnrichedFunctor :
    EnrichedFunctor SSet
      CorrectedQuotientDGSimplicialCategory
      CorrectedQuotientDGProductSimplicialCategory :=
  SimplicialEnrichedProduct.pair
    CorrectedQuotientDGSimplicialCategory
    CorrectedQuotientDGSimplicialCategory
    (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory)
    (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory)

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
