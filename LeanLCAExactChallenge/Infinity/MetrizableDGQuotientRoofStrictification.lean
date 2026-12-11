/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareRecognition

/-!
# Drinfeld quotient vertex/edge classification, closed-factor roofs, and bicartesian equivalences

This file advances Stage 4 Obligation B for `correctedQuotientDGQCat`:

1. **Vertex classification & quotient-homotopy equivalence criterion**: proves that every
   `0`-simplex of `correctedQuotientDGQCat` is strictly equal to `correctedQuotientDGVertex K`
   for a unique bounded complex `K`, and packages a general constructor turning any pair of
   closed degree-`0` quotient elements with degree-`(-1)` homotopies to the identities into an
   `EdgeIsEquivalence` in `correctedQuotientDGQCat`.
2. **Dual simultaneous universal property for span pushouts**: proves
   `correctedQuotientDGSpanPushout_simultaneousEnrichedUniversal` and
   `correctedQuotientDG_endpointFiber_spanPushout_simultaneous`, dualizing
   `correctedQuotientDG_endpointFiber_cospanPullback_simultaneous`.
3. **Acyclic-cocone equivalence**: for any morphism `f : K ⟶ A.obj` into an exact-acyclic
   complex `A`, proves that `dgMappingCoconeFst f : Cone(f)[-1] ⟶ K` is an equivalence edge
   in `correctedQuotientDGQCat` via `quotientContractingElement A`.
4. **Strict bicartesian homotopy equivalences**: proves `Cone(dgMappingCoconeFst u) ≃ L` for
   every strict morphism `u : K ⟶ L`, and deduces
   `dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g) ≃ Z` for every
   strict cospan `X --f→ Z ←g-- Y` in `correctedQuotientDGQCat`.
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
open Opposite Simplicial CoherentNerveHomotopyInverse
open scoped MonoidalCategory Bicategory Simplicial

local instance complexCategory_hasBinaryBiproducts_roof :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-! ### Part 1: Vertex classification and general quotient-homotopy equivalence criterion -/

/-- Extract the underlying bounded complex of any `0`-simplex of `correctedQuotientDGQCat`. -/
def correctedQuotientDGObjectOfVertex (x : correctedQuotientDGQCat.obj _⦋0⦌) :
    ComplexCategory :=
  correctedQuotientDGObjectEquiv.symm
    (x.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin (0 + 1))))

/-- Every `0`-simplex of `correctedQuotientDGQCat` is strictly equal to
`correctedQuotientDGVertex (correctedQuotientDGObjectOfVertex x)`. -/
theorem correctedQuotientDGVertex_eq_of_vertex (x : correctedQuotientDGQCat.obj _⦋0⦌) :
    x = correctedQuotientDGVertex (correctedQuotientDGObjectOfVertex x) := by
  let F := correctedQuotientDGVertex (correctedQuotientDGObjectOfVertex x)
  change x = F
  let i₀ : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1))) :=
    OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin (0 + 1))
  have thickening_eq
      (i : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1)))) : i = i₀ := by
    rcases i with ⟨i⟩
    apply congrArg CategoryTheory.SimplicialThickening.mk
    apply ULift.ext
    apply Fin.ext
    omega
  have hobj : ∀ i, x.obj i = F.obj i := fun i ↦ by
    rw [thickening_eq i]
    exact (correctedQuotientDGObjectEquiv.apply_symm_apply (x.obj i₀)).symm
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  intro i j
  rw [thickening_eq i, thickening_eq j]
  have : IsIso (CategoryTheory.eId SSet i₀) :=
    (CoherentNervePathFiltration.Path.thickPathSelfEIdIso i₀).isIso_hom
  apply (cancel_epi (CategoryTheory.eId SSet i₀)).1
  rw [← Category.assoc, x.map_id, F.map_id]
  have h := hobj i₀
  cases h
  rfl

/-- `correctedQuotientDGVertex` is surjective on `0`-simplices of `correctedQuotientDGQCat`. -/
theorem correctedQuotientDGVertex_surjective :
    Function.Surjective correctedQuotientDGVertex := fun x ↦
  ⟨correctedQuotientDGObjectOfVertex x, (correctedQuotientDGVertex_eq_of_vertex x).symm⟩

/-- Package a pair of closed degree-`0` quotient elements with degree-`(-1)` homotopies to the
identities into `HomotopyInverseData` in `CorrectedQuotientDGSimplicialCategory`. -/
def correctedQuotientDG_homotopyInverseData_of_quotientHomotopy
    {K L : ComplexCategory}
    (u : quotientGradedModule K L 0)
    (v : quotientGradedModule L K 0)
    (hu : (quotientTotalDifferential K L 0).hom u = 0)
    (hv : (quotientTotalDifferential L K 0).hom v = 0)
    (hL : quotientGradedModule K K (-1))
    (hR : quotientGradedModule L L (-1))
    (hhL : quotientIdentityElement K + quotientDGHomotopyBoundary K K hL =
      quotientCompose u v)
    (hhR : quotientIdentityElement L + quotientDGHomotopyBoundary L L hR =
      quotientCompose v u) :
    CoherentNerveHomotopyInverse.HomotopyInverseData
      CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGMorphismOfClosed u hu) where
  inverse := correctedQuotientDGMorphismOfClosed v hv
  leftPath := by
    let e := quotientDGHomotopyEdgeTo L L
      (quotientIdentityElement L) (quotientCompose v u)
      (quotientIdentityElement_closed L)
      (quotientCompose_closed L K L v u hv hu)
      hR hhR
    have hsrc :
        SimplicialCategory.homEquiv'
          (correctedQuotientDGObject L) (correctedQuotientDGObject L)
          (𝟙 (correctedQuotientDGObject L)) =
        correctedQuotientDGMappingVertexOfClosed L L
          (quotientIdentityElement L) (quotientIdentityElement_closed L) := by
      rw [← correctedQuotientDGMorphismOfClosed_identity L]
      exact correctedQuotientDGMorphismOfClosed_homEquiv L L
        (quotientIdentityElement L) (quotientIdentityElement_closed L)
    have htgt :
        (SimplicialCategory.sHomComp
          (correctedQuotientDGObject L)
          (correctedQuotientDGObject K)
          (correctedQuotientDGObject L)).app (op ⦋0⦌)
            (SimplicialCategory.homEquiv'
              (correctedQuotientDGObject L) (correctedQuotientDGObject K)
              (correctedQuotientDGMorphismOfClosed v hv),
            SimplicialCategory.homEquiv'
              (correctedQuotientDGObject K) (correctedQuotientDGObject L)
              (correctedQuotientDGMorphismOfClosed u hu)) =
          correctedQuotientDGMappingVertexOfClosed L L
            (quotientCompose v u) (quotientCompose_closed L K L v u hv hu) :=
      correctedQuotientDG_homEquiv_comp L K L v u hv hu
    exact SSet.Edge.castEndpoints hsrc htgt e
  rightPath := by
    let e := quotientDGHomotopyEdgeTo K K
      (quotientIdentityElement K) (quotientCompose u v)
      (quotientIdentityElement_closed K)
      (quotientCompose_closed K L K u v hu hv)
      hL hhL
    have hsrc :
        SimplicialCategory.homEquiv'
          (correctedQuotientDGObject K) (correctedQuotientDGObject K)
          (𝟙 (correctedQuotientDGObject K)) =
        correctedQuotientDGMappingVertexOfClosed K K
          (quotientIdentityElement K) (quotientIdentityElement_closed K) := by
      rw [← correctedQuotientDGMorphismOfClosed_identity K]
      exact correctedQuotientDGMorphismOfClosed_homEquiv K K
        (quotientIdentityElement K) (quotientIdentityElement_closed K)
    have htgt :
        (SimplicialCategory.sHomComp
          (correctedQuotientDGObject K)
          (correctedQuotientDGObject L)
          (correctedQuotientDGObject K)).app (op ⦋0⦌)
            (SimplicialCategory.homEquiv'
              (correctedQuotientDGObject K) (correctedQuotientDGObject L)
              (correctedQuotientDGMorphismOfClosed u hu),
            SimplicialCategory.homEquiv'
              (correctedQuotientDGObject L) (correctedQuotientDGObject K)
              (correctedQuotientDGMorphismOfClosed v hv)) =
          correctedQuotientDGMappingVertexOfClosed K K
            (quotientCompose u v) (quotientCompose_closed K L K u v hu hv) :=
      correctedQuotientDG_homEquiv_comp K L K u v hu hv
    exact SSet.Edge.castEndpoints hsrc htgt e

/-- Any closed degree-`0` quotient element with a two-sided homotopy inverse in
`quotientGradedModule` yields an equivalence edge in `correctedQuotientDGQCat`. -/
theorem correctedQuotientDG_edgeIsEquivalence_of_quotientHomotopy
    {K L : ComplexCategory}
    (u : quotientGradedModule K L 0)
    (v : quotientGradedModule L K 0)
    (hu : (quotientTotalDifferential K L 0).hom u = 0)
    (hv : (quotientTotalDifferential L K 0).hom v = 0)
    (hL : quotientGradedModule K K (-1))
    (hR : quotientGradedModule L L (-1))
    (hhL : quotientIdentityElement K + quotientDGHomotopyBoundary K K hL =
      quotientCompose u v)
    (hhR : quotientIdentityElement L + quotientDGHomotopyBoundary L L hR =
      quotientCompose v u) :
    EdgeIsEquivalence
      (TriangleData.coherentEdge CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphismOfClosed u hu)) :=
  CoherentNerveHomotopyInverse.coherentEdge_isEquivalence_of_homotopyInverse
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMorphismOfClosed u hu)
    (correctedQuotientDG_homotopyInverseData_of_quotientHomotopy u v hu hv hL hR hhL hhR)

/-! ### Part 2: Dual simultaneous universal property for general span pushouts -/

private theorem quotientCompose_assoc_cast_roof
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
  subst hqr; subst hpq; subst hs1
  have h1 := quotientCompositionMap_assoc W X Y Z p q r x y z
  have h2 := quotientGradedModule_cast_eq W Z (add_assoc p q r) hs2
    (quotientCompositionMap W Y Z (p + q) r (quotientCompositionMap W X Y p q x y) z)
  simpa only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] using h1.symm.trans h2

private def quotientShiftNegOneCongrLinearMap (X Y : ComplexCategory) (n : ℤ) :
    quotientGradedModule X Y n →ₗ[ℤ]
      quotientGradedModule (dgEnrichedShiftObject X (-1)) (dgEnrichedShiftObject Y (-1)) n where
  toFun α :=
    n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject X (-1))
          (dgEnrichedShiftObject Y (-1)))
        (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
        (quotientCompose
          (quotientCompose (quotientShiftFromNegOne X) α)
          (quotientShiftToNegOne Y))
  map_add' α β := by
    simp only [quotientCompose, map_add, LinearMap.add_apply, Units.smul_def, zsmul_add]
  map_smul' r α := by
    simp only [RingHom.id_apply, quotientCompose]
    rw [LinearMap.map_smul, LinearMap.map_smul]
    have hz : (r • quotientCompositionMap (dgEnrichedShiftObject X (-1)) Y
        (dgEnrichedShiftObject Y (-1)) (-1 + n) 1
        (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X Y (-1) n
          (quotientShiftFromNegOne X) α)) (quotientShiftToNegOne Y) =
      r • (quotientCompositionMap (dgEnrichedShiftObject X (-1)) Y
        (dgEnrichedShiftObject Y (-1)) (-1 + n) 1
        (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X Y (-1) n
          (quotientShiftFromNegOne X) α) (quotientShiftToNegOne Y)) := rfl
    rw [hz, map_zsmul, Units.smul_def, Units.smul_def, smul_comm]
    have h2 := Int.cast_smul_eq_zsmul ℤ r
      (n.negOnePow •
        (eqToHom (congrArg (quotientGradedModule (dgEnrichedShiftObject X (-1))
            (dgEnrichedShiftObject Y (-1)))
          (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
          (quotientCompositionMap (dgEnrichedShiftObject X (-1)) Y
            (dgEnrichedShiftObject Y (-1)) (-1 + n) 1
            (quotientCompositionMap (dgEnrichedShiftObject X (-1)) X Y (-1) n
              (quotientShiftFromNegOne X) α) (quotientShiftToNegOne Y)))
    rw [Int.cast_id] at h2
    exact h2.symm

private def quotientShiftNegOneCongrInvLinearMap (X Y : ComplexCategory) (n : ℤ) :
    quotientGradedModule (dgEnrichedShiftObject X (-1)) (dgEnrichedShiftObject Y (-1)) n →ₗ[ℤ]
      quotientGradedModule X Y n where
  toFun β :=
    n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule X Y)
        (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
        (quotientCompose
          (quotientCompose (quotientShiftToNegOne X) β)
          (quotientShiftFromNegOne Y))
  map_add' α β := by
    simp only [quotientCompose, map_add, LinearMap.add_apply, Units.smul_def, zsmul_add]
  map_smul' r α := by
    simp only [RingHom.id_apply, quotientCompose]
    rw [LinearMap.map_smul, LinearMap.map_smul]
    have hz : (r • quotientCompositionMap X (dgEnrichedShiftObject Y (-1)) Y (1 + n) (-1)
        (quotientCompositionMap X (dgEnrichedShiftObject X (-1))
          (dgEnrichedShiftObject Y (-1)) 1 n
          (quotientShiftToNegOne X) α)) (quotientShiftFromNegOne Y) =
      r • (quotientCompositionMap X (dgEnrichedShiftObject Y (-1)) Y (1 + n) (-1)
        (quotientCompositionMap X (dgEnrichedShiftObject X (-1))
          (dgEnrichedShiftObject Y (-1)) 1 n
          (quotientShiftToNegOne X) α) (quotientShiftFromNegOne Y)) := rfl
    rw [hz, map_zsmul, Units.smul_def, Units.smul_def, smul_comm]
    have h2 := Int.cast_smul_eq_zsmul ℤ r
      (n.negOnePow •
        (eqToHom (congrArg (quotientGradedModule X Y)
          (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
          (quotientCompositionMap X (dgEnrichedShiftObject Y (-1)) Y (1 + n) (-1)
            (quotientCompositionMap X (dgEnrichedShiftObject X (-1))
              (dgEnrichedShiftObject Y (-1)) 1 n
              (quotientShiftToNegOne X) α) (quotientShiftFromNegOne Y)))
    rw [Int.cast_id] at h2
    exact h2.symm

/-- Cochain-level shift congruence `C(X, Y) ⟶ C(X[-1], Y[-1])` given by
`α ↦ u_X ∘ α ∘ v_Y`. -/
def quotientShiftNegOneCongrHom (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex X Y ⟶
      quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1))
        (dgEnrichedShiftObject Y (-1)) where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientShiftNegOneCongrLinearMap X Y n))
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
    let Y' := dgEnrichedShiftObject Y (-1)
    let α0 : quotientGradedModule X Y n := α.down
    change (quotientTotalDifferential X' Y' n).hom
        (n.negOnePow •
          (eqToHom (congrArg (quotientGradedModule X' Y')
            (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
            (quotientCompositionMap X' Y Y' (-1 + n) 1
              (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)
              (quotientShiftToNegOne Y))) =
      (n + 1).negOnePow •
        (eqToHom (congrArg (quotientGradedModule X' Y')
          (show ((-1 : ℤ) + (n + 1)) + 1 = n + 1 by omega))).hom
          (quotientCompositionMap X' Y Y' (-1 + (n + 1)) 1
            (quotientCompositionMap X' X Y (-1) (n + 1) (quotientShiftFromNegOne X)
              ((quotientTotalDifferential X Y n).hom α0))
            (quotientShiftToNegOne Y))
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    have hd_eq : ∀ (a b : ℤ) (hab : a = b) (x : quotientGradedModule X' Y' a),
        (quotientTotalDifferential X' Y' b).hom
          ((eqToHom (congrArg (quotientGradedModule X' Y') hab)).hom x) =
        (eqToHom (congrArg (quotientGradedModule X' Y') (congrArg (· + 1) hab))).hom
          ((quotientTotalDifferential X' Y' a).hom x) := by
      intro a b hab x; subst hab; rfl
    rw [hd_eq _ _ (show ((-1 : ℤ) + n) + 1 = n by omega)]
    have hleib1 := quotientCompositionMap_d X' Y Y' (-1 + n) 1
      (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)
      (quotientShiftToNegOne Y)
    rw [quotientShiftToNegOne_d Y, map_zero, map_zero, zero_add] at hleib1
    have hleib2 := quotientCompositionMap_d X' X Y (-1) n (quotientShiftFromNegOne X) α0
    rw [quotientShiftFromNegOne_d X, map_zero, LinearMap.zero_apply, map_zero,
      Units.smul_def, zsmul_zero, add_zero] at hleib2
    rw [hleib1, hleib2]
    simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
      neg_zsmul, one_zsmul, map_neg]
    have hcast1 : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c)
        (x : quotientGradedModule X' Y' a),
        (eqToHom (congrArg (quotientGradedModule X' Y') hbc)).hom
          ((eqToHom (congrArg (quotientGradedModule X' Y') hab)).hom x) =
        (eqToHom (congrArg (quotientGradedModule X' Y') (hab.trans hbc))).hom x := by
      intro a b c hab hbc x; subst hab; subst hbc; rfl
    rw [hcast1]
    have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule X' Y a),
        quotientCompositionMap X' Y Y' b 1
          ((eqToHom (congrArg (quotientGradedModule X' Y) hab)).hom x) (quotientShiftToNegOne Y) =
        (eqToHom (congrArg (quotientGradedModule X' Y') (congrArg (· + 1) hab))).hom
          (quotientCompositionMap X' Y Y' a 1 x (quotientShiftToNegOne Y)) := by
      intro a b hab x; subst hab; rfl
    rw [hleft (show (-1 : ℤ) + (n + 1) = (-1 + n) + 1 by omega), hcast1]
    all_goals try omega
    rw [zsmul_neg, Int.negOnePow_succ, Units.val_neg, neg_zsmul]

/-- Inverse cochain-level shift congruence `C(X[-1], Y[-1]) ⟶ C(X, Y)` given by
`β ↦ v_X ∘ β ∘ u_Y`. -/
def quotientShiftNegOneCongrInv (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1))
      (dgEnrichedShiftObject Y (-1)) ⟶
      quotientCoefficientCochainComplex X Y where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars (quotientShiftNegOneCongrInvLinearMap X Y n))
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
    let Y' := dgEnrichedShiftObject Y (-1)
    let β0 : quotientGradedModule X' Y' n := β.down
    change (quotientTotalDifferential X Y n).hom
        (n.negOnePow •
          (eqToHom (congrArg (quotientGradedModule X Y)
            (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
            (quotientCompositionMap X Y' Y (1 + n) (-1)
              (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)
              (quotientShiftFromNegOne Y))) =
      (n + 1).negOnePow •
        (eqToHom (congrArg (quotientGradedModule X Y)
          (show ((1 : ℤ) + (n + 1)) + (-1) = n + 1 by omega))).hom
          (quotientCompositionMap X Y' Y (1 + (n + 1)) (-1)
            (quotientCompositionMap X X' Y' 1 (n + 1) (quotientShiftToNegOne X)
              ((quotientTotalDifferential X' Y' n).hom β0))
            (quotientShiftFromNegOne Y))
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    have hd_eq : ∀ (a b : ℤ) (hab : a = b) (x : quotientGradedModule X Y a),
        (quotientTotalDifferential X Y b).hom
          ((eqToHom (congrArg (quotientGradedModule X Y) hab)).hom x) =
        (eqToHom (congrArg (quotientGradedModule X Y) (congrArg (· + 1) hab))).hom
          ((quotientTotalDifferential X Y a).hom x) := by
      intro a b hab x; subst hab; rfl
    rw [hd_eq _ _ (show ((1 : ℤ) + n) + (-1) = n by omega)]
    have hleib1 := quotientCompositionMap_d X Y' Y (1 + n) (-1)
      (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)
      (quotientShiftFromNegOne Y)
    rw [quotientShiftFromNegOne_d Y, map_zero, map_zero, zero_add] at hleib1
    have hleib2 := quotientCompositionMap_d X X' Y' 1 n (quotientShiftToNegOne X) β0
    rw [quotientShiftToNegOne_d X, map_zero, LinearMap.zero_apply, map_zero,
      Units.smul_def, zsmul_zero, add_zero] at hleib2
    rw [hleib1, hleib2]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg,
      Units.val_one, neg_zsmul, one_zsmul, map_neg]
    have hcast1 : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c)
        (x : quotientGradedModule X Y a),
        (eqToHom (congrArg (quotientGradedModule X Y) hbc)).hom
          ((eqToHom (congrArg (quotientGradedModule X Y) hab)).hom x) =
        (eqToHom (congrArg (quotientGradedModule X Y) (hab.trans hbc))).hom x := by
      intro a b c hab hbc x; subst hab; subst hbc; rfl
    rw [hcast1]
    have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule X Y' a),
        quotientCompositionMap X Y' Y b (-1)
          ((eqToHom (congrArg (quotientGradedModule X Y') hab)).hom x)
          (quotientShiftFromNegOne Y) =
        (eqToHom (congrArg (quotientGradedModule X Y) (congrArg (· + (-1)) hab))).hom
          (quotientCompositionMap X Y' Y a (-1) x (quotientShiftFromNegOne Y)) := by
      intro a b hab x; subst hab; rfl
    rw [hleft (show (1 : ℤ) + (n + 1) = (1 + n) + 1 by omega), hcast1]
    all_goals try omega
    rw [zsmul_neg, Int.negOnePow_succ, Units.val_neg, neg_zsmul]

/-- Cochain isomorphism `C(X, Y) ≅ C(X[-1], Y[-1])` induced by `[-1]` conjugation. -/
def quotientShiftNegOneCongrIso (X Y : ComplexCategory) :
    quotientCoefficientCochainComplex X Y ≅
      quotientCoefficientCochainComplex (dgEnrichedShiftObject X (-1))
        (dgEnrichedShiftObject Y (-1)) where
  hom := quotientShiftNegOneCongrHom X Y
  inv := quotientShiftNegOneCongrInv X Y
  hom_inv_id := by
    ext n α
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y (-1)
    let α0 : quotientGradedModule X Y n := α.down
    change n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule X Y)
          (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
        (quotientCompositionMap X Y' Y (1 + n) (-1)
          (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X)
            (n.negOnePow •
              (eqToHom (congrArg (quotientGradedModule X' Y')
                (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
                (quotientCompositionMap X' Y Y' (-1 + n) 1
                  (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)
                  (quotientShiftToNegOne Y))))
          (quotientShiftFromNegOne Y)) = α0
    simp only [Units.smul_def, map_zsmul]
    have hzsmul : ∀ (r : ℤ)
        (g : quotientGradedModule Y' Y (-1) →ₗ[ℤ] quotientGradedModule X Y (1 + n + -1))
        (y : quotientGradedModule Y' Y (-1)), (r • g) y = r • g y := fun _ _ _ ↦ rfl
    have hsq : n.negOnePow * n.negOnePow = 1 := by
      rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_even _ (even_two_mul n)]
    rw [hzsmul, map_zsmul, ← mul_zsmul, ← Units.val_mul, hsq, Units.val_one, one_zsmul]
    have h1 := quotientCompose_assoc_cast_roof X X' Y Y' 1 (-1 + n) 1 n n (1 + n)
      (by omega) (by omega) (by omega) (by omega)
      (quotientShiftToNegOne X)
      (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)
      (quotientShiftToNegOne Y)
    have h2 := quotientCompose_assoc_cast_roof X X' X Y 1 (-1) n (-1 + n) 0 n
      rfl (add_neg_cancel 1) (by omega) (Int.zero_add n)
      (quotientShiftToNegOne X) (quotientShiftFromNegOne X) α0
    have h3 := quotientCompose_assoc_cast_roof X Y Y' Y n 1 (-1) 0 (n + 1) n
      (add_neg_cancel 1) rfl (add_zero n) (by omega)
      α0 (quotientShiftToNegOne Y) (quotientShiftFromNegOne Y)
    have hleft1 : quotientCompositionMap X Y' Y (1 + n) (-1)
        (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X)
          ((eqToHom (congrArg (quotientGradedModule X' Y')
            (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
            (quotientCompositionMap X' Y Y' (-1 + n) 1
              (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)
              (quotientShiftToNegOne Y))))
        (quotientShiftFromNegOne Y) =
      quotientCompositionMap X Y' Y (1 + n) (-1)
        ((eqToHom (congrArg (quotientGradedModule X Y') (show n + 1 = 1 + n by omega))).hom
          (quotientCompositionMap X Y Y' n 1
            ((eqToHom (congrArg (quotientGradedModule X Y) (show 1 + (-1 + n) = n by omega))).hom
              (quotientCompositionMap X X' Y 1 (-1 + n) (quotientShiftToNegOne X)
                (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)))
            (quotientShiftToNegOne Y)))
        (quotientShiftFromNegOne Y) := by
      exact congrArg (fun t ↦ quotientCompositionMap X Y' Y (1 + n) (-1) t
        (quotientShiftFromNegOne Y))
        (by simpa only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] using h1)
    have h2' : (eqToHom (congrArg (quotientGradedModule X Y) (show 1 + (-1 + n) = n by omega))).hom
        (quotientCompositionMap X X' Y 1 (-1 + n) (quotientShiftToNegOne X)
          (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X) α0)) =
      (eqToHom (congrArg (quotientGradedModule X Y) (Int.zero_add n))).hom
        (quotientCompositionMap X X Y 0 n
          ((eqToHom (congrArg (quotientGradedModule X X) (add_neg_cancel 1))).hom
            (quotientCompositionMap X X' X 1 (-1)
              (quotientShiftToNegOne X) (quotientShiftFromNegOne X))) α0) := by
      exact h2
    rw [hleft1, h2']
    have hsfX := quotientShiftToNegOne_comp_from X
    unfold quotientCompose at hsfX
    rw [hsfX, quotientCompositionMap_left_unit]
    have hcast_id : (eqToHom (congrArg (quotientGradedModule X Y) (Int.zero_add n))).hom
        ((eqToHom (congrArg (quotientGradedModule X Y) (Int.zero_add n).symm)).hom α0) = α0 := by
      have : ∀ (a b : ℤ) (h : a = b) (x : quotientGradedModule X Y b),
          (eqToHom (congrArg (quotientGradedModule X Y) h)).hom
            ((eqToHom (congrArg (quotientGradedModule X Y) h.symm)).hom x) = x := by
        intro a b h x; subst h; rfl
      exact this _ _ (Int.zero_add n) α0
    have hleft2 : ∀ {a b : ℤ} (hab : a = b) (hb : b + (-1) = n) (ha : a + (-1) = n)
        (x : quotientGradedModule X Y' a),
        (eqToHom (congrArg (quotientGradedModule X Y) hb)).hom
          (quotientCompositionMap X Y' Y b (-1)
            ((eqToHom (congrArg (quotientGradedModule X Y') hab)).hom x)
            (quotientShiftFromNegOne Y)) =
        (eqToHom (congrArg (quotientGradedModule X Y) ha)).hom
          (quotientCompositionMap X Y' Y a (-1) x (quotientShiftFromNegOne Y)) := by
      intro a b hab hb ha x; subst hab; rfl
    rw [hleft2 (show n + 1 = 1 + n by omega) (by omega) (by omega)]
    have hsfY := quotientShiftToNegOne_comp_from Y
    unfold quotientCompose at hsfY
    have h3' : (eqToHom (congrArg (quotientGradedModule X Y) (add_zero n))).hom
        (quotientCompositionMap X Y Y n 0 α0
          ((eqToHom (congrArg (quotientGradedModule Y Y) (add_neg_cancel 1))).hom
            (quotientCompositionMap Y Y' Y 1 (-1)
              (quotientShiftToNegOne Y) (quotientShiftFromNegOne Y)))) =
      (eqToHom (congrArg (quotientGradedModule X Y) (show (n + 1) + (-1) = n by omega))).hom
        (quotientCompositionMap X Y' Y (n + 1) (-1)
          (quotientCompositionMap X Y Y' n 1 α0 (quotientShiftToNegOne Y))
          (quotientShiftFromNegOne Y)) := h3
    rw [← h3', hsfY, quotientCompositionMap_right_unit]
  inv_hom_id := by
    ext n β
    apply ULift.down_injective
    let X' := dgEnrichedShiftObject X (-1)
    let Y' := dgEnrichedShiftObject Y (-1)
    let β0 : quotientGradedModule X' Y' n := β.down
    change n.negOnePow •
      (eqToHom (congrArg (quotientGradedModule X' Y')
          (show ((-1 : ℤ) + n) + 1 = n by omega))).hom
        (quotientCompositionMap X' Y Y' (-1 + n) 1
          (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X)
            (n.negOnePow •
              (eqToHom (congrArg (quotientGradedModule X Y)
                (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
                (quotientCompositionMap X Y' Y (1 + n) (-1)
                  (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)
                  (quotientShiftFromNegOne Y))))
          (quotientShiftToNegOne Y)) = β0
    simp only [Units.smul_def, map_zsmul]
    have hzsmul : ∀ (r : ℤ)
        (g : quotientGradedModule Y Y' 1 →ₗ[ℤ] quotientGradedModule X' Y' (-1 + n + 1))
        (y : quotientGradedModule Y Y' 1), (r • g) y = r • g y := fun _ _ _ ↦ rfl
    have hsq : n.negOnePow * n.negOnePow = 1 := by
      rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_even _ (even_two_mul n)]
    rw [hzsmul, map_zsmul, ← mul_zsmul, ← Units.val_mul, hsq, Units.val_one, one_zsmul]
    have h1 := quotientCompose_assoc_cast_roof X' X Y' Y (-1) (1 + n) (-1) n n (-1 + n)
      (by omega) (by omega) (by omega) (by omega)
      (quotientShiftFromNegOne X)
      (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)
      (quotientShiftFromNegOne Y)
    have h2 := quotientCompose_assoc_cast_roof X' X X' Y' (-1) 1 n (1 + n) 0 n
      rfl (neg_add_cancel 1) (by omega) (Int.zero_add n)
      (quotientShiftFromNegOne X) (quotientShiftToNegOne X) β0
    have h3 := quotientCompose_assoc_cast_roof X' Y' Y Y' n (-1) 1 0 (n + (-1)) n
      (neg_add_cancel 1) rfl (add_zero n) (by omega)
      β0 (quotientShiftFromNegOne Y) (quotientShiftToNegOne Y)
    have hleft1 : quotientCompositionMap X' Y Y' (-1 + n) 1
        (quotientCompositionMap X' X Y (-1) n (quotientShiftFromNegOne X)
          ((eqToHom (congrArg (quotientGradedModule X Y)
            (show ((1 : ℤ) + n) + (-1) = n by omega))).hom
            (quotientCompositionMap X Y' Y (1 + n) (-1)
              (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)
              (quotientShiftFromNegOne Y))))
        (quotientShiftToNegOne Y) =
      quotientCompositionMap X' Y Y' (-1 + n) 1
        ((eqToHom (congrArg (quotientGradedModule X' Y) (show n + (-1) = -1 + n by omega))).hom
          (quotientCompositionMap X' Y' Y n (-1)
            ((eqToHom (congrArg (quotientGradedModule X' Y') (show -1 + (1 + n) = n by omega))).hom
              (quotientCompositionMap X' X Y' (-1) (1 + n) (quotientShiftFromNegOne X)
                (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)))
            (quotientShiftFromNegOne Y)))
        (quotientShiftToNegOne Y) := by
      exact congrArg (fun t ↦ quotientCompositionMap X' Y Y' (-1 + n) 1 t
        (quotientShiftToNegOne Y))
        (by simpa only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] using h1)
    have h2' : (eqToHom (congrArg (quotientGradedModule X' Y') (show -1 + (1 + n) = n by omega))).hom
        (quotientCompositionMap X' X Y' (-1) (1 + n) (quotientShiftFromNegOne X)
          (quotientCompositionMap X X' Y' 1 n (quotientShiftToNegOne X) β0)) =
      (eqToHom (congrArg (quotientGradedModule X' Y') (Int.zero_add n))).hom
        (quotientCompositionMap X' X' Y' 0 n
          ((eqToHom (congrArg (quotientGradedModule X' X') (neg_add_cancel 1))).hom
            (quotientCompositionMap X' X X' (-1) 1
              (quotientShiftFromNegOne X) (quotientShiftToNegOne X))) β0) := by
      exact h2
    rw [hleft1, h2']
    have hsfX := quotientShiftFromNegOne_comp_to X
    unfold quotientCompose at hsfX
    rw [hsfX, quotientCompositionMap_left_unit]
    have hleft2 : ∀ {a b : ℤ} (hab : a = b) (hb : b + 1 = n) (ha : a + 1 = n)
        (x : quotientGradedModule X' Y a),
        (eqToHom (congrArg (quotientGradedModule X' Y') hb)).hom
          (quotientCompositionMap X' Y Y' b 1
            ((eqToHom (congrArg (quotientGradedModule X' Y) hab)).hom x)
            (quotientShiftToNegOne Y)) =
        (eqToHom (congrArg (quotientGradedModule X' Y') ha)).hom
          (quotientCompositionMap X' Y Y' a 1 x (quotientShiftToNegOne Y)) := by
      intro a b hab hb ha x; subst hab; rfl
    rw [hleft2 (show n + (-1) = -1 + n by omega) (by omega) (by omega)]
    have hsfY := quotientShiftFromNegOne_comp_to Y
    unfold quotientCompose at hsfY
    have h3' : (eqToHom (congrArg (quotientGradedModule X' Y') (add_zero n))).hom
        (quotientCompositionMap X' Y' Y' n 0 β0
          ((eqToHom (congrArg (quotientGradedModule Y' Y') (neg_add_cancel 1))).hom
            (quotientCompositionMap Y' Y Y' (-1) 1
              (quotientShiftFromNegOne Y) (quotientShiftToNegOne Y)))) =
      (eqToHom (congrArg (quotientGradedModule X' Y') (show (n + (-1)) + 1 = n by omega))).hom
        (quotientCompositionMap X' Y Y' (n + (-1)) 1
          (quotientCompositionMap X' Y' Y n (-1) β0 (quotientShiftFromNegOne Y))
          (quotientShiftToNegOne Y)) := h3
    rw [← h3', hsfY, quotientCompositionMap_right_unit]

/-- Enriched mapping simplicial set shift congruence `Map(X, Y) ≅ Map(X[-1], Y[-1])`. -/
def correctedQuotientDGShiftNegOneCongrEnrichedHomIso (X Y : ComplexCategory) :
    (correctedQuotientDGObject X ⟶[SSet] correctedQuotientDGObject Y) ≅
      (correctedQuotientDGObject (dgEnrichedShiftObject X (-1)) ⟶[SSet]
        correctedQuotientDGObject (dgEnrichedShiftObject Y (-1))) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso (quotientShiftNegOneCongrIso X Y)

/-- **Enriched-Hom simultaneous pushout/pullback universal property for general span pushouts**:
for every strict span `Y ←f-- X --g→ Z` and test object `T`, the single object
`dgSpanPushoutObject f g = Cone(biprod.lift f (-g))` simultaneously satisfies:
1. the contravariant (maps-out) path-pullback universal property for `(f*, g*)`, and
2. the covariant (maps-in) shifted path-fiber universal property for
   `(biprod.lift f (-g))_* : Map(T[-1], X) ⟶ Map(T[-1], Y ⊞ Z)`. -/
theorem correctedQuotientDGSpanPushout_simultaneousEnrichedUniversal
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (correctedQuotientDGSpanPushoutPathPullbackFst T f g)
      (correctedQuotientDGSpanPushoutPathPullbackSnd T f g)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientSpanPrecompositionEndpoints T f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionPathEndpoints T X)) ∧
    IsPullback
      ((correctedQuotientDGShiftNegOneCongrEnrichedHomIso
          T (dgSpanPushoutObject f g)).hom ≫
        correctedQuotientDGMappingCoconePathFiberFst
          (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g))
      ((correctedQuotientDGShiftNegOneCongrEnrichedHomIso
          T (dgSpanPushoutObject f g)).hom ≫
        correctedQuotientDGMappingCoconePathFiberSnd
          (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionZeroEndpoints
          (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g)))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionPathEndpoints
          (dgEnrichedShiftObject T (-1)) (Limits.biprod Y Z))) := by
  refine ⟨correctedQuotientDGSpanPushoutEnrichedHom_isPullback T f g, ?_⟩
  have hpb := correctedQuotientDGMappingCoconeEnrichedHom_isPullback
    (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g)
  let eShift := correctedQuotientDGShiftNegOneCongrEnrichedHomIso
    T (dgSpanPushoutObject f g)
  exact IsPullback.of_iso hpb eShift.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- **Endpoint-fiber simultaneous pushout/pullback universal property for general span pushouts
in `correctedQuotientDGQCat`**: lifts both halves of
`correctedQuotientDGSpanPushout_simultaneousEnrichedUniversal` across
`correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence`. -/
theorem correctedQuotientDG_endpointFiber_spanPushout_simultaneous
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgSpanPushoutObject f g))
        (correctedQuotientDGObject T) ⟶
      qcatOfEnrichedHomIso (correctedQuotientDGSpanPushoutPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ) ∧
    (∃ ψ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject T)
        (correctedQuotientDGObject (dgSpanPushoutObject f g)) ⟶
      qcatOfEnrichedHomIso
        ((correctedQuotientDGShiftNegOneCongrEnrichedHomIso
            T (dgSpanPushoutObject f g)) ≪≫
          correctedQuotientDGMappingCoconePathFiberEnrichedHomIso
            (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g)),
      IsBicategoricalEquivalence ψ) :=
  ⟨correctedQuotientDG_endpointFiber_spanPushout_isBicategoricalEquivalence T f g,
   coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      ((correctedQuotientDGShiftNegOneCongrEnrichedHomIso
          T (dgSpanPushoutObject f g)) ≪≫
          correctedQuotientDGMappingCoconePathFiberEnrichedHomIso
            (dgEnrichedShiftObject T (-1)) (dgSpanPushoutMorphism f g))⟩

/-! ### Part 3: Acyclic-cocone equivalence via `quotientContractingElement` -/

private lemma quotientGradedModule_eqToHom_trans
    (X Y : ComplexCategory) {a b c : ℤ} {hab : a = b} {hbc : b = c}
    (x : quotientGradedModule X Y a) :
    (eqToHom (congrArg (quotientGradedModule X Y) hbc)).hom
      ((eqToHom (congrArg (quotientGradedModule X Y) hab)).hom x) =
    (eqToHom (congrArg (quotientGradedModule X Y) (hab.trans hbc))).hom x := by
  subst hab; subst hbc; rfl

private lemma quotientTotalDifferential_cast_apply
    (X Y : ComplexCategory) {a b : ℤ} (hab : a = b) (x : quotientGradedModule X Y a) :
    (quotientTotalDifferential X Y b).hom
      ((eqToHom (congrArg (quotientGradedModule X Y) hab)).hom x) =
    (eqToHom (congrArg (quotientGradedModule X Y) (congrArg (· + 1) hab))).hom
      ((quotientTotalDifferential X Y a).hom x) := by
  subst hab; rfl

/-- The degree-`1` cocone splitting `quotientCoconeInr f : L ⟶ Cone(f)[-1]` is closed. -/
theorem quotientCoconeInr_d {K L : ComplexCategory} (f : K ⟶ L) :
    (quotientTotalDifferential L (dgMappingCoconeObject f) 1).hom
      (quotientCoconeInr f) = 0 := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  unfold quotientCoconeInr quotientCompose
  rw [map_neg, quotientTotalDifferential_cast_apply L F (Int.zero_add 1)]
  have hleib := quotientCompositionMap_d L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)
  rw [quotientShiftToNegOne_d C, quotientConeInr_d f, map_zero, map_zero,
    map_zero, LinearMap.zero_apply, map_zero, Units.smul_def, zsmul_zero, add_zero] at hleib
  rw [hleib, map_zero, neg_zero]

/-- The differential of the degree-`0` cocone splitting `quotientCoconeInl f : K ⟶ Cone(f)[-1]`
is `f ≫ quotientCoconeInr f`. -/
theorem quotientCoconeInl_d {K L : ComplexCategory} (f : K ⟶ L) :
    (quotientTotalDifferential K (dgMappingCoconeObject f) 0).hom
      (quotientCoconeInl f) =
    (eqToHom (congrArg (quotientGradedModule K (dgMappingCoconeObject f))
      (show (0 : ℤ) + 1 = 0 + 1 by rfl))).hom
      (quotientCompose (quotientOriginalMorphismElement f) (quotientCoconeInr f)) := by
  let C := dgMappingConeObject f
  let F := dgMappingCoconeObject f
  unfold quotientCoconeInl quotientCoconeInr quotientCompose
  rw [quotientTotalDifferential_cast_apply K F (neg_add_cancel 1)]
  have hleib := quotientCompositionMap_d K C F (-1) 1 (quotientConeInl f) (quotientShiftToNegOne C)
  rw [quotientShiftToNegOne_d C, map_zero, map_zero, zero_add, quotientConeInl_d f] at hleib
  rw [hleib]
  simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_zsmul, one_zsmul, map_neg]
  rw [quotientGradedModule_eqToHom_trans]
  have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule K C a),
      quotientCompositionMap K C F b 1
        ((eqToHom (congrArg (quotientGradedModule K C) hab)).hom x) (quotientShiftToNegOne C) =
      (eqToHom (congrArg (quotientGradedModule K F) (congrArg (· + 1) hab))).hom
        (quotientCompositionMap K C F a 1 x (quotientShiftToNegOne C)) := by
    intro a b hab x; subst hab; rfl
  rw [hleft (show (0 : ℤ) + 0 = -1 + 1 by omega), quotientGradedModule_eqToHom_trans]
  all_goals try omega
  have hassoc := quotientCompose_assoc_cast_roof K L C F 0 0 1 1 0 (0 + 1)
    (Int.zero_add 1) rfl rfl rfl
    (quotientOriginalMorphismElement f) (quotientConeInr f) (quotientShiftToNegOne C)
  change - ((eqToHom (congrArg (quotientGradedModule K F)
      (show (0 : ℤ) + 0 + 1 = 0 + 1 by rfl))).hom
      (quotientCompositionMap K C F (0 + 0) 1
        (quotientCompositionMap K L C 0 0 (quotientOriginalMorphismElement f) (quotientConeInr f))
        (quotientShiftToNegOne C))) =
    - ((eqToHom (congrArg (quotientGradedModule K F) rfl)).hom
      (quotientCompositionMap K L F 0 1 (quotientOriginalMorphismElement f)
        ((eqToHom (congrArg (quotientGradedModule L F) (Int.zero_add 1))).hom
          (quotientCompositionMap L C F 0 1 (quotientConeInr f) (quotientShiftToNegOne C)))))
  exact congrArg Neg.neg hassoc.symm

/-- For any morphism `f : K ⟶ A.obj` into an exact-acyclic complex `A`, the cocone projection
`dgMappingCoconeFst f : Cone(f)[-1] ⟶ K` is an equivalence edge in `correctedQuotientDGQCat`. -/
theorem dgMappingCoconeFst_edgeIsEquivalence_of_acyclic
    {K : ComplexCategory} (A : CorrectedAcyclicComplexCategory) (f : K ⟶ A.obj) :
    EdgeIsEquivalence
      (TriangleData.coherentEdge CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphism (dgMappingCoconeFst f))) := by
  let F := dgMappingCoconeObject f
  let p := quotientOriginalMorphismElement (dgMappingCoconeFst f)
  let f0 := quotientOriginalMorphismElement f
  let ι := quotientCoconeInl f
  let j := quotientCoconeInr f
  let h := quotientCoconeNullhomotopy f
  let ε := quotientContractingElement A
  have hp_d : (quotientTotalDifferential F K 0).hom p = 0 :=
    quotientOriginalMorphismElement_closed (dgMappingCoconeFst f)
  have hf_d : (quotientTotalDifferential K A.obj 0).hom f0 = 0 :=
    quotientOriginalMorphismElement_closed f
  -- Section `s = ι + (f0 ∘ ε) ∘ j : K ⟶ F` in degree 0.
  let fε : quotientGradedModule K A.obj (-1) :=
    (eqToHom (congrArg (quotientGradedModule K A.obj) (Int.zero_add (-1)))).hom
      (quotientCompositionMap K A.obj A.obj 0 (-1) f0 ε)
  let corr : quotientGradedModule K F 0 :=
    (eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
      (quotientCompositionMap K A.obj F (-1) 1 fε j)
  let s : quotientGradedModule K F 0 := ι + corr
  have hfε_d : (quotientTotalDifferential K A.obj (-1)).hom fε =
      (eqToHom (congrArg (quotientGradedModule K A.obj) (neg_add_cancel 1).symm)).hom f0 := by
    dsimp only [fε]
    rw [quotientTotalDifferential_cast_apply K A.obj (Int.zero_add (-1))]
    have hleib := quotientCompositionMap_d K A.obj A.obj 0 (-1) f0 ε
    rw [hf_d, map_zero, LinearMap.zero_apply, map_zero, Units.smul_def, zsmul_zero, add_zero,
      quotientTotalDifferential_contractingElement A] at hleib
    rw [hleib, quotientGradedModule_eqToHom_trans]
    have hright : ∀ {a b : ℤ} (hab : a = b) (y : quotientGradedModule A.obj A.obj a),
        quotientCompositionMap K A.obj A.obj 0 b f0
          ((eqToHom (congrArg (quotientGradedModule A.obj A.obj) hab)).hom y) =
        (eqToHom (congrArg (quotientGradedModule K A.obj) (congrArg (0 + ·) hab))).hom
          (quotientCompositionMap K A.obj A.obj 0 a f0 y) := by
      intro a b hab y; subst hab; rfl
    change (eqToHom (congrArg (quotientGradedModule K A.obj)
        (show (0 : ℤ) + (-1 + 1) = (-1 : ℤ) + 1 by omega))).hom
      (quotientCompositionMap K A.obj A.obj 0 (-1 + 1) f0
        ((eqToHom (congrArg (quotientGradedModule A.obj A.obj) (neg_add_cancel 1).symm)).hom
          (quotientIdentityElement A.obj))) = _
    rw [hright (neg_add_cancel 1).symm, quotientGradedModule_eqToHom_trans]
    all_goals try omega
    rw [← quotientGradedModule_eqToHom_trans K A.obj
      (hab := add_zero 0) (hbc := show (0 : ℤ) = (-1 : ℤ) + 1 by omega)]
    rw [quotientCompositionMap_right_unit]
  have hcorr_d : (quotientTotalDifferential K F 0).hom corr =
      - quotientCompositionMap K A.obj F 0 1 f0 j := by
    dsimp only [corr]
    rw [quotientTotalDifferential_cast_apply K F (neg_add_cancel 1)]
    have hleib := quotientCompositionMap_d K A.obj F (-1) 1 fε j
    rw [quotientCoconeInr_d f, map_zero, map_zero, zero_add, hfε_d] at hleib
    rw [hleib]
    simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
      neg_zsmul, one_zsmul, map_neg]
    have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule K A.obj a),
        quotientCompositionMap K A.obj F b 1
          ((eqToHom (congrArg (quotientGradedModule K A.obj) hab)).hom x) j =
        (eqToHom (congrArg (quotientGradedModule K F) (congrArg (· + 1) hab))).hom
          (quotientCompositionMap K A.obj F a 1 x j) := by
      intro a b hab x; subst hab; rfl
    rw [hleft (neg_add_cancel 1).symm,
      quotientGradedModule_eqToHom_trans K F,
      quotientGradedModule_eqToHom_trans K F]
    all_goals try omega
    rfl
  have hs_d : (quotientTotalDifferential K F 0).hom s = 0 := by
    dsimp only [s]
    rw [map_add, quotientCoconeInl_d f, hcorr_d]
    simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, quotientCompose]
    exact add_neg_cancel _
  -- Left composite `s ∘ p = 1_K` strictly.
  have hsp : quotientIdentityElement K + quotientDGHomotopyBoundary K K 0 =
      quotientCompose s p := by
    rw [quotientDGHomotopyBoundary, map_zero, add_zero]
    dsimp only [s, corr, quotientCompose]
    rw [map_add, LinearMap.add_apply]
    have h1 : quotientCompositionMap K F K 0 0 ι p = quotientIdentityElement K :=
      quotientCoconeInl_comp_fst f
    have h2 : quotientCompositionMap K F K 0 0
        ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
          (quotientCompositionMap K A.obj F (-1) 1 fε j)) p = 0 := by
      have hassoc := quotientCompose_assoc_cast_roof K A.obj F K (-1) 1 0 1 0 0
        (add_zero 1) (neg_add_cancel 1) (neg_add_cancel 1) (add_zero 0) fε j p
      change (eqToHom (congrArg (quotientGradedModule K K) (add_zero 0))).hom
          (quotientCompositionMap K F K 0 0
            ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
              (quotientCompositionMap K A.obj F (-1) 1 fε j)) p) = 0
      rw [← hassoc]
      have hjp : quotientCompositionMap A.obj F K 1 0 j p = 0 := quotientCoconeInr_comp_fst f
      rw [hjp, map_zero, map_zero, map_zero]
    rw [h1, h2, add_zero]
  -- Right homotopy `H = (h ∘ ε) ∘ j : F ⟶ F` in degree `-1`, giving `1_F + d(H) = p ∘ s`.
  let hε : quotientGradedModule F A.obj (-1 + -1) :=
    quotientCompositionMap F A.obj A.obj (-1) (-1) h ε
  let H : quotientGradedModule F F (-1) :=
    (eqToHom (congrArg (quotientGradedModule F F) (show (-1 : ℤ) + (-1) + 1 = -1 by omega))).hom
      (quotientCompositionMap F A.obj F (-1 + -1) 1 hε j)
  have hhε_d : (quotientTotalDifferential F A.obj (-1 + -1)).hom hε =
      (eqToHom (congrArg (quotientGradedModule F A.obj) (by omega))).hom h -
        (eqToHom (congrArg (quotientGradedModule F A.obj) (by omega))).hom
          (quotientCompositionMap F A.obj A.obj 0 (-1)
            (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f)) ε) := by
    dsimp only [hε]
    have hleib := quotientCompositionMap_d F A.obj A.obj (-1) (-1) h ε
    rw [hleib, quotientTotalDifferential_contractingElement A]
    have hright : ∀ {a b : ℤ} (hab : a = b) (y : quotientGradedModule A.obj A.obj a),
        quotientCompositionMap F A.obj A.obj (-1) b h
          ((eqToHom (congrArg (quotientGradedModule A.obj A.obj) hab)).hom y) =
        (eqToHom (congrArg (quotientGradedModule F A.obj) (congrArg (-1 + ·) hab))).hom
          (quotientCompositionMap F A.obj A.obj (-1) a h y) := by
      intro a b hab y; subst hab; rfl
    have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule F A.obj a),
        quotientCompositionMap F A.obj A.obj b (-1)
          ((eqToHom (congrArg (quotientGradedModule F A.obj) hab)).hom x) ε =
        (eqToHom (congrArg (quotientGradedModule F A.obj) (congrArg (· + (-1)) hab))).hom
          (quotientCompositionMap F A.obj A.obj a (-1) x ε) := by
      intro a b hab x; subst hab; rfl
    have ht1 : (eqToHom (congrArg (quotientGradedModule F A.obj)
          (show (-1 : ℤ) + (-1 + 1) = (-1 + -1) + 1 by omega))).hom
        (quotientCompositionMap F A.obj A.obj (-1) (-1 + 1) h
          ((originalHomInclusion A.obj A.obj 0).hom (ULift.up (identityCochain A.obj)))) =
        (eqToHom (congrArg (quotientGradedModule F A.obj)
          (show (-1 : ℤ) = (-1 + -1) + 1 by omega))).hom h := by
      change (eqToHom (congrArg (quotientGradedModule F A.obj)
          (show (-1 : ℤ) + (-1 + 1) = (-1 + -1) + 1 by omega))).hom
        (quotientCompositionMap F A.obj A.obj (-1) (-1 + 1) h
          ((eqToHom (congrArg (quotientGradedModule A.obj A.obj) (neg_add_cancel 1).symm)).hom
            (quotientIdentityElement A.obj))) = _
      rw [hright (neg_add_cancel 1).symm,
        quotientGradedModule_eqToHom_trans F A.obj
          (hab := congrArg (-1 + ·) (neg_add_cancel 1).symm)
          (hbc := show (-1 : ℤ) + (-1 + 1) = (-1 + -1) + 1 by omega)]
      rw [← quotientGradedModule_eqToHom_trans F A.obj
        (hab := add_zero (-1)) (hbc := show (-1 : ℤ) = (-1 + -1) + 1 by omega)]
      rw [quotientCompositionMap_right_unit]
    have ht2 : (-1 : ℤ).negOnePow •
        (eqToHom (congrArg (quotientGradedModule F A.obj)
          (show (-1 : ℤ) + 1 + (-1) = (-1 + -1) + 1 by omega))).hom
          (quotientCompositionMap F A.obj A.obj (-1 + 1) (-1)
            ((quotientTotalDifferential F A.obj (-1)).hom h) ε) =
        - (eqToHom (congrArg (quotientGradedModule F A.obj)
          (show (0 : ℤ) + (-1) = (-1 + -1) + 1 by omega))).hom
          (quotientCompositionMap F A.obj A.obj 0 (-1)
            (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f)) ε) := by
      simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg,
        Units.val_one, neg_zsmul, one_zsmul]
      congr 1
      have hhd := quotientCoconeNullhomotopy_d f
      have hhd' : (quotientTotalDifferential F A.obj (-1)).hom h =
          (eqToHom (congrArg (quotientGradedModule F A.obj) (neg_add_cancel 1).symm)).hom
            (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f)) := by
        change (quotientTotalDifferential (dgMappingCoconeObject f) A.obj (-1)).hom
            (quotientCoconeNullhomotopy f) = _
        rw [← hhd]
        rw [quotientGradedModule_eqToHom_trans (dgMappingCoconeObject f) A.obj
          (hab := neg_add_cancel 1) (hbc := (neg_add_cancel 1).symm)]
        simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
      rw [hhd', hleft (neg_add_cancel 1).symm,
        quotientGradedModule_eqToHom_trans F A.obj
          (hab := congrArg (· + (-1)) (neg_add_cancel 1).symm)
          (hbc := show (-1 : ℤ) + 1 + (-1) = (-1 + -1) + 1 by omega)]
    rw [ht1, ht2, sub_eq_add_neg]
  have hps : quotientIdentityElement F + quotientDGHomotopyBoundary F F H =
      quotientCompose p s := by
    have hH_bd : quotientDGHomotopyBoundary F F H =
        - (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
            (quotientCompose h j) +
          (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
            (quotientCompositionMap F A.obj F (-1) 1
              ((eqToHom (congrArg (quotientGradedModule F A.obj) (Int.zero_add (-1)))).hom
                (quotientCompositionMap F A.obj A.obj 0 (-1)
                  (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f)) ε)) j) := by
      unfold quotientDGHomotopyBoundary
      dsimp only [H]
      rw [quotientTotalDifferential_cast_apply F F (show (-1 : ℤ) + (-1) + 1 = -1 by omega)]
      have hleib := quotientCompositionMap_d F A.obj F (-1 + -1) 1 hε j
      rw [quotientCoconeInr_d f, map_zero, map_zero, zero_add, hhε_d] at hleib
      rw [hleib]
      simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
        neg_zsmul, one_zsmul, map_sub, LinearMap.sub_apply, neg_sub]
      rw [sub_eq_add_neg, add_comm]
      have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule F A.obj a),
          quotientCompositionMap F A.obj F b 1
            ((eqToHom (congrArg (quotientGradedModule F A.obj) hab)).hom x) j =
          (eqToHom (congrArg (quotientGradedModule F F) (congrArg (· + 1) hab))).hom
            (quotientCompositionMap F A.obj F a 1 x j) := by
        intro a b hab x; subst hab; rfl
      congr 1
    rw [hH_bd]
    have hsplit := quotientCoconeFst_comp_inl_add_nullhomotopy_comp_inr f
    have hterm2 : quotientCompositionMap F K F 0 0 p corr =
        (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
          (quotientCompositionMap F A.obj F (-1) 1
            ((eqToHom (congrArg (quotientGradedModule F A.obj) (Int.zero_add (-1)))).hom
              (quotientCompositionMap F A.obj A.obj 0 (-1)
                (quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f)) ε)) j) := by
      dsimp only [corr, fε]
      have ha1 := quotientCompose_assoc_cast_roof F K A.obj F 0 (-1) 1 0 (-1) 0
        (neg_add_cancel 1) (Int.zero_add (-1)) (add_zero 0) (neg_add_cancel 1)
        p ((eqToHom (congrArg (quotientGradedModule K A.obj) (Int.zero_add (-1)))).hom
          (quotientCompositionMap K A.obj A.obj 0 (-1) f0 ε)) j
      have ha2 := quotientCompose_assoc_cast_roof F K A.obj A.obj 0 0 (-1) (-1) 0 (-1)
        (Int.zero_add (-1)) (add_zero 0) (Int.zero_add (-1)) (Int.zero_add (-1))
        p f0 ε
      change (eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
          (quotientCompositionMap F K F 0 0 p
            ((eqToHom (congrArg (quotientGradedModule K F) (neg_add_cancel 1))).hom
              (quotientCompositionMap K A.obj F (-1) 1
                ((eqToHom (congrArg (quotientGradedModule K A.obj) (Int.zero_add (-1)))).hom
                  (quotientCompositionMap K A.obj A.obj 0 (-1) f0 ε)) j))) = _
      rw [ha1, ha2]
      have hpf : (eqToHom (congrArg (quotientGradedModule F A.obj) (add_zero 0))).hom
          (quotientCompositionMap F K A.obj 0 0 p f0) =
          quotientOriginalMorphismElement (dgMappingCoconeFst f ≫ f) := by
        have h0 := quotientOriginalMorphismElement_comp (dgMappingCoconeFst f) f
        exact h0
      rw [hpf]
    dsimp only [s, quotientCompose]
    rw [map_add, hterm2, ← hsplit]
    change (eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
          (quotientCompositionMap F K F 0 0 p ι) +
        (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
          (quotientCompositionMap F A.obj F (-1) 1 h j) +
        (- (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
            (quotientCompositionMap F A.obj F (-1) 1 h j) + _) =
      (eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
          (quotientCompositionMap F K F 0 0 p ι) + _
    abel
  have hmor : correctedQuotientDGMorphism (dgMappingCoconeFst f) =
      correctedQuotientDGMorphismOfClosed p hp_d := rfl
  rw [hmor]
  exact correctedQuotientDG_edgeIsEquivalence_of_quotientHomotopy
    p s hp_d hs_d H 0 hps hsp

/-! ### Part 4: Strict bicartesian homotopy equivalences `Cone(CoconeFst u) ≃ L` and
`SpanPushout(CospanPullback f g) ≃ Z` -/

/-- Forward closed degree-`0` quotient map `Cone(dgMappingCoconeFst u) ⟶ L`,
defined by `(fst_p ∘ h_u) + (snd_p ∘ u)`. -/
def quotientConeCoconeFstToTarget {K L : ComplexCategory} (u : K ⟶ L) :
    quotientGradedModule (dgMappingConeObject (dgMappingCoconeFst u)) L 0 :=
  (eqToHom (congrArg (quotientGradedModule (dgMappingConeObject (dgMappingCoconeFst u)) L)
      (add_neg_cancel (1 : ℤ)))).hom
    (quotientCompose (quotientConeFst (dgMappingCoconeFst u)) (quotientCoconeNullhomotopy u)) +
  (eqToHom (congrArg (quotientGradedModule (dgMappingConeObject (dgMappingCoconeFst u)) L)
      (add_zero (0 : ℤ)))).hom
    (quotientCompose (quotientConeSnd (dgMappingCoconeFst u)) (quotientOriginalMorphismElement u))

/-- Backward closed degree-`0` quotient map `L ⟶ Cone(dgMappingCoconeFst u)`,
defined by `j_u ∘ inl_p`. -/
def quotientTargetToConeCoconeFst {K L : ComplexCategory} (u : K ⟶ L) :
    quotientGradedModule L (dgMappingConeObject (dgMappingCoconeFst u)) 0 :=
  (eqToHom (congrArg (quotientGradedModule L (dgMappingConeObject (dgMappingCoconeFst u)))
      (add_neg_cancel (1 : ℤ)))).hom
    (quotientCompose (quotientCoconeInr u) (quotientConeInl (dgMappingCoconeFst u)))

theorem quotientConeCoconeFstToTarget_closed {K L : ComplexCategory} (u : K ⟶ L) :
    (quotientTotalDifferential (dgMappingConeObject (dgMappingCoconeFst u)) L 0).hom
      (quotientConeCoconeFstToTarget u) = 0 := by
  let F := dgMappingCoconeObject u
  let p := dgMappingCoconeFst u
  let C' := dgMappingConeObject p
  let fst_p := quotientConeFst p
  let snd_p := quotientConeSnd p
  let h := quotientCoconeNullhomotopy u
  let u0 := quotientOriginalMorphismElement u
  unfold quotientConeCoconeFstToTarget quotientCompose
  rw [map_add, quotientTotalDifferential_cast_apply C' L (add_neg_cancel 1),
    quotientTotalDifferential_cast_apply C' L (add_zero 0)]
  have hd1 := quotientCompositionMap_d C' F L 1 (-1) fst_p h
  rw [quotientConeFst_d p, map_zero, LinearMap.zero_apply, map_zero,
    Units.smul_def, zsmul_zero, add_zero] at hd1
  have hd2 := quotientCompositionMap_d C' K L 0 0 snd_p u0
  rw [quotientOriginalMorphismElement_closed u, map_zero, map_zero,
    quotientConeSnd_d p] at hd2
  rw [hd1, hd2]
  simp only [zero_add, Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul,
    LinearMap.neg_apply, map_neg]
  have hright : ∀ {a b : ℤ} (hab : a = b) (y : quotientGradedModule F L a),
      quotientCompositionMap C' F L 1 b fst_p
        ((eqToHom (congrArg (quotientGradedModule F L) hab)).hom y) =
      (eqToHom (congrArg (quotientGradedModule C' L) (congrArg (1 + ·) hab))).hom
        (quotientCompositionMap C' F L 1 a fst_p y) := by
    intro a b hab y; subst hab; rfl
  have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule C' K a),
      quotientCompositionMap C' K L b 0
        ((eqToHom (congrArg (quotientGradedModule C' K) hab)).hom x) u0 =
      (eqToHom (congrArg (quotientGradedModule C' L) (congrArg (· + 0) hab))).hom
        (quotientCompositionMap C' K L a 0 x u0) := by
    intro a b hab x; subst hab; rfl
  have hhd : (quotientTotalDifferential F L (-1)).hom h =
      (eqToHom (congrArg (quotientGradedModule F L) (neg_add_cancel 1).symm)).hom
        (quotientOriginalMorphismElement (p ≫ u)) := by
    change (quotientTotalDifferential (dgMappingCoconeObject u) L (-1)).hom
        (quotientCoconeNullhomotopy u) = _
    rw [← quotientCoconeNullhomotopy_d u,
      quotientGradedModule_eqToHom_trans (dgMappingCoconeObject u) L
        (hab := neg_add_cancel 1) (hbc := (neg_add_cancel 1).symm)]
    rfl
  rw [hhd, hright (neg_add_cancel 1).symm,
    quotientGradedModule_eqToHom_trans C' L,
    quotientGradedModule_eqToHom_trans C' L]
  all_goals try omega
  rw [← quotientOriginalMorphismElement_comp p u]
  unfold quotientCompose
  have hassoc := quotientCompose_assoc_cast_roof C' F K L 1 0 0 0 1 1
    (add_zero 0) (add_zero 1) (add_zero 1) (add_zero 1)
    fst_p (quotientOriginalMorphismElement p) u0
  have hassoc' : (eqToHom (congrArg (quotientGradedModule C' L)
        (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
      (quotientCompositionMap C' F L 1 0 fst_p
        (quotientCompositionMap F K L 0 0 (quotientOriginalMorphismElement p) u0)) =
    (eqToHom (congrArg (quotientGradedModule C' L)
        (show (0 : ℤ) + 1 + 0 = 0 + 1 by omega))).hom
      (quotientCompositionMap C' K L (0 + 1) 0
        ((eqToHom (congrArg (quotientGradedModule C' K) (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
          (quotientCompositionMap C' F K 1 0 fst_p (quotientOriginalMorphismElement p))) u0) := by
    rw [hleft (show (1 : ℤ) + 0 = 0 + 1 by omega),
      quotientGradedModule_eqToHom_trans C' L]
    all_goals try omega
    exact hassoc
  rw [hassoc']
  exact add_neg_cancel _

theorem quotientTargetToConeCoconeFst_closed {K L : ComplexCategory} (u : K ⟶ L) :
    (quotientTotalDifferential L (dgMappingConeObject (dgMappingCoconeFst u)) 0).hom
      (quotientTargetToConeCoconeFst u) = 0 := by
  let F := dgMappingCoconeObject u
  let p := dgMappingCoconeFst u
  let C' := dgMappingConeObject p
  let j := quotientCoconeInr u
  let inl_p := quotientConeInl p
  let inr_p := quotientConeInr p
  unfold quotientTargetToConeCoconeFst quotientCompose
  rw [quotientTotalDifferential_cast_apply L C' (add_neg_cancel 1)]
  have hd := quotientCompositionMap_d L F C' 1 (-1) j inl_p
  rw [quotientCoconeInr_d u, map_zero, LinearMap.zero_apply, map_zero,
    Units.smul_def, zsmul_zero, add_zero, quotientConeInl_d p] at hd
  rw [hd]
  have hright : ∀ {a b : ℤ} (hab : a = b) (y : quotientGradedModule F C' a),
      quotientCompositionMap L F C' 1 b j
        ((eqToHom (congrArg (quotientGradedModule F C') hab)).hom y) =
      (eqToHom (congrArg (quotientGradedModule L C') (congrArg (1 + ·) hab))).hom
        (quotientCompositionMap L F C' 1 a j y) := by
    intro a b hab y; subst hab; rfl
  rw [hright (show (0 : ℤ) + 0 = -1 + 1 by omega),
    quotientGradedModule_eqToHom_trans L C',
    quotientGradedModule_eqToHom_trans L C']
  all_goals try omega
  have hassoc := quotientCompose_assoc_cast_roof L F K C' 1 0 0 0 1 (0 + 1)
    (add_zero 0) (add_zero 1) (show (1 : ℤ) + 0 = 0 + 1 by omega)
    (show (1 : ℤ) + 0 = 0 + 1 by omega)
    j (quotientOriginalMorphismElement p) inr_p
  have hassoc' : (eqToHom (congrArg (quotientGradedModule L C')
        (show (1 : ℤ) + (0 + 0) = 0 + 1 by omega))).hom
      (quotientCompositionMap L F C' 1 (0 + 0) j
        (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p)) =
    (eqToHom (congrArg (quotientGradedModule L C')
        (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
      (quotientCompositionMap L K C' 1 0
        ((eqToHom (congrArg (quotientGradedModule L K) (add_zero 1))).hom
          (quotientCompositionMap L F K 1 0 j (quotientOriginalMorphismElement p))) inr_p) := hassoc
  unfold quotientCompose
  rw [hassoc']
  have hjp : quotientCompositionMap L F K 1 0 j (quotientOriginalMorphismElement p) = 0 :=
    quotientCoconeInr_comp_fst u
  rw [hjp, map_zero, map_zero, LinearMap.zero_apply, map_zero]

/-- Homotopy-inverse witness for `Cone(dgMappingCoconeFst u) ≃ L`:
there exists `H` in degree `-1` such that `1 + dH = Φ ∘ Ψ` and `1 = Ψ ∘ Φ`. -/
theorem dgMappingCone_dgMappingCoconeFst_homotopy_witness
    {K L : ComplexCategory} (u : K ⟶ L) :
    ∃ H : quotientGradedModule
        (dgMappingConeObject (dgMappingCoconeFst u))
        (dgMappingConeObject (dgMappingCoconeFst u)) (-1),
      quotientIdentityElement (dgMappingConeObject (dgMappingCoconeFst u)) +
        quotientDGHomotopyBoundary _ _ H =
        quotientCompose (quotientConeCoconeFstToTarget u) (quotientTargetToConeCoconeFst u) ∧
      quotientIdentityElement L + quotientDGHomotopyBoundary L L 0 =
        quotientCompose (quotientTargetToConeCoconeFst u) (quotientConeCoconeFstToTarget u) := by
  let F := dgMappingCoconeObject u
  let p := dgMappingCoconeFst u
  let C' := dgMappingConeObject p
  let fst_p := quotientConeFst p
  let snd_p := quotientConeSnd p
  let inl_p := quotientConeInl p
  let inr_p := quotientConeInr p
  let h := quotientCoconeNullhomotopy u
  let ι := quotientCoconeInl u
  let j := quotientCoconeInr u
  let u0 := quotientOriginalMorphismElement u
  let Φ := quotientConeCoconeFstToTarget u
  let Ψ := quotientTargetToConeCoconeFst u
  -- Right composite `Ψ ∘ Φ = 1_L` strictly.
  have hΨΦ : quotientIdentityElement L + quotientDGHomotopyBoundary L L 0 =
      quotientCompose Ψ Φ := by
    rw [quotientDGHomotopyBoundary, map_zero, add_zero]
    dsimp only [Ψ, Φ, quotientConeCoconeFstToTarget, quotientTargetToConeCoconeFst,
      quotientCompose]
    rw [LinearMap.map_add]
    have ht1 : quotientCompositionMap L C' L 0 0
        ((eqToHom (congrArg (quotientGradedModule L C') (add_neg_cancel 1))).hom
          (quotientCompositionMap L F C' 1 (-1) j inl_p))
        ((eqToHom (congrArg (quotientGradedModule C' L) (add_neg_cancel 1))).hom
          (quotientCompositionMap C' F L 1 (-1) fst_p h)) =
        quotientIdentityElement L := by
      have ha1 := quotientCompose_assoc_cast_roof L F C' L 1 (-1) 0 (-1) 0 0
        (add_zero (-1)) (add_neg_cancel 1) (add_neg_cancel 1) (add_zero 0)
        j inl_p ((eqToHom (congrArg (quotientGradedModule C' L) (add_neg_cancel 1))).hom
          (quotientCompositionMap C' F L 1 (-1) fst_p h))
      have ha2 := quotientCompose_assoc_cast_roof F C' F L (-1) 1 (-1) 0 0 (-1)
        (add_neg_cancel 1) (neg_add_cancel 1) (add_zero (-1)) (Int.zero_add (-1))
        inl_p fst_p h
      change (eqToHom (congrArg (quotientGradedModule L L) (add_zero 0))).hom
          (quotientCompositionMap L C' L 0 0
            ((eqToHom (congrArg (quotientGradedModule L C') (add_neg_cancel 1))).hom
              (quotientCompositionMap L F C' 1 (-1) j inl_p))
            ((eqToHom (congrArg (quotientGradedModule C' L) (add_neg_cancel 1))).hom
              (quotientCompositionMap C' F L 1 (-1) fst_p h))) = _
      rw [← ha1, ha2]
      have hif : (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
          (quotientCompositionMap F C' F (-1) 1 inl_p fst_p) =
          quotientIdentityElement F := quotientConeInl_comp_fst p
      rw [hif, quotientCompositionMap_left_unit]
      exact quotientCoconeInr_comp_nullhomotopy u
    have ht2 : quotientCompositionMap L C' L 0 0
        ((eqToHom (congrArg (quotientGradedModule L C') (add_neg_cancel 1))).hom
          (quotientCompositionMap L F C' 1 (-1) j inl_p))
        ((eqToHom (congrArg (quotientGradedModule C' L) (add_zero 0))).hom
          (quotientCompositionMap C' K L 0 0 snd_p u0)) = 0 := by
      have ha1 := quotientCompose_assoc_cast_roof L F C' L 1 (-1) 0 (-1) 0 0
        (add_zero (-1)) (add_neg_cancel 1) (add_neg_cancel 1) (add_zero 0)
        j inl_p ((eqToHom (congrArg (quotientGradedModule C' L) (add_zero 0))).hom
          (quotientCompositionMap C' K L 0 0 snd_p u0))
      have ha2 := quotientCompose_assoc_cast_roof F C' K L (-1) 0 0 0 (-1) (-1)
        (add_zero 0) (add_zero (-1)) (add_zero (-1)) (add_zero (-1))
        inl_p snd_p u0
      change (eqToHom (congrArg (quotientGradedModule L L) (add_zero 0))).hom
          (quotientCompositionMap L C' L 0 0
            ((eqToHom (congrArg (quotientGradedModule L C') (add_neg_cancel 1))).hom
              (quotientCompositionMap L F C' 1 (-1) j inl_p))
            ((eqToHom (congrArg (quotientGradedModule C' L) (add_zero 0))).hom
              (quotientCompositionMap C' K L 0 0 snd_p u0))) = 0
      rw [← ha1, ha2]
      have his : quotientCompositionMap F C' K (-1) 0 inl_p snd_p = 0 :=
        quotientConeInl_comp_snd p
      rw [his, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero]
    rw [ht1, ht2, add_zero]
  -- Left homotopy `H = -((snd_p ∘ ι) ∘ inl_p) : C' ⟶ C'` in degree `-1`,
  -- giving `1_{C'} + d(H) = Φ ∘ Ψ`.
  let sι : quotientGradedModule C' F 0 := quotientCompositionMap C' K F 0 0 snd_p ι
  let H0 : quotientGradedModule C' C' (-1) :=
    (eqToHom (congrArg (quotientGradedModule C' C') (Int.zero_add (-1)))).hom
      (quotientCompositionMap C' F C' 0 (-1) sι inl_p)
  let H : quotientGradedModule C' C' (-1) := -H0
  have hsι_d : (quotientTotalDifferential C' F 0).hom sι =
      quotientCompositionMap C' K F 0 1 snd_p (quotientCompositionMap K L F 0 1 u0 j) -
      (eqToHom (congrArg (quotientGradedModule C' F) (show (0 : ℤ) + 1 + 0 = 0 + 1 by omega))).hom
        (quotientCompositionMap C' K F (0 + 1) 0
          ((eqToHom (congrArg (quotientGradedModule C' K) (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
            (quotientCompositionMap C' F K 1 0 fst_p (quotientOriginalMorphismElement p))) ι) := by
    dsimp only [sι]
    have hd := quotientCompositionMap_d C' K F 0 0 snd_p ι
    rw [quotientCoconeInl_d u, quotientConeSnd_d p] at hd
    change (quotientTotalDifferential C' F (0 + 0)).hom
        (quotientCompositionMap C' K F 0 0 snd_p ι) = _
    rw [hd]
    simp only [Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul,
      LinearMap.neg_apply, map_neg, sub_eq_add_neg]
    rfl
  have hH0_d : quotientDGHomotopyBoundary C' C' H0 =
      quotientIdentityElement C' -
        (eqToHom (congrArg (quotientGradedModule C' C') (add_zero 0))).hom
          (quotientCompose Φ Ψ) := by
    unfold quotientDGHomotopyBoundary
    dsimp only [H0]
    rw [quotientTotalDifferential_cast_apply C' C' (Int.zero_add (-1))]
    have hd := quotientCompositionMap_d C' F C' 0 (-1) sι inl_p
    rw [quotientConeInl_d p, hsι_d] at hd
    rw [hd]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg,
      Units.val_one, neg_zsmul, one_zsmul, map_add, map_sub, LinearMap.sub_apply,
      neg_sub]
    have hright : ∀ {a b : ℤ} (hab : a = b) (y : quotientGradedModule F C' a),
        quotientCompositionMap C' F C' 0 b sι
          ((eqToHom (congrArg (quotientGradedModule F C') hab)).hom y) =
        (eqToHom (congrArg (quotientGradedModule C' C') (congrArg (0 + ·) hab))).hom
          (quotientCompositionMap C' F C' 0 a sι y) := by
      intro a b hab y; subst hab; rfl
    have hleft : ∀ {a b : ℤ} (hab : a = b) (x : quotientGradedModule C' F a),
        quotientCompositionMap C' F C' b (-1)
          ((eqToHom (congrArg (quotientGradedModule C' F) hab)).hom x) inl_p =
        (eqToHom (congrArg (quotientGradedModule C' C') (congrArg (· + (-1)) hab))).hom
          (quotientCompositionMap C' F C' a (-1) x inl_p) := by
      intro a b hab x; subst hab; rfl
    -- Term 1: `sι ∘ (p ∘ inr_p) = snd_p ∘ inr_p`.
    have ht1 : (eqToHom (congrArg (quotientGradedModule C' C')
          (congrArg (· + 1) (Int.zero_add (-1))))).hom
        ((eqToHom (congrArg (quotientGradedModule C' C')
          (show (0 : ℤ) + (-1 + 1) = 0 + (-1) + 1 by omega))).hom
          (quotientCompositionMap C' F C' 0 (-1 + 1) sι
            ((eqToHom (congrArg (quotientGradedModule F C')
              (show (0 : ℤ) + 0 = -1 + 1 by omega))).hom
              (quotientCompose (quotientOriginalMorphismElement p) (quotientConeInr p))))) =
        quotientCompositionMap C' K C' 0 0 snd_p inr_p := by
      rw [hright (show (0 : ℤ) + 0 = -1 + 1 by omega),
        quotientGradedModule_eqToHom_trans C' C',
        quotientGradedModule_eqToHom_trans C' C']
      all_goals try omega
      dsimp only [sι, quotientCompose]
      have ha1 : quotientCompositionMap C' K C' 0 0 snd_p
            (quotientCompositionMap K F C' 0 0 ι
              (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p)) =
          quotientCompositionMap C' F C' 0 0 (quotientCompositionMap C' K F 0 0 snd_p ι)
            (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p) :=
        quotientCompose_assoc_cast_roof C' K F C' 0 0 0 0 0 0
          (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
          snd_p ι (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p)
      have ha2 : quotientCompositionMap K F C' 0 0 ι
            (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p) =
          quotientCompositionMap K K C' 0 0
            (quotientCompositionMap K F K 0 0 ι (quotientOriginalMorphismElement p)) inr_p :=
        quotientCompose_assoc_cast_roof K F K C' 0 0 0 0 0 0
          (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
          ι (quotientOriginalMorphismElement p) inr_p
      have hιp : quotientCompositionMap K F K 0 0 ι (quotientOriginalMorphismElement p) =
          quotientIdentityElement K := quotientCoconeInl_comp_fst u
      have hlu : quotientCompositionMap K K C' 0 0 (quotientIdentityElement K) inr_p = inr_p :=
        quotientCompositionMap_left_unit K C' 0 inr_p
      change quotientCompositionMap C' F C' 0 0 (quotientCompositionMap C' K F 0 0 snd_p ι)
          (quotientCompositionMap F K C' 0 0 (quotientOriginalMorphismElement p) inr_p) = _
      rw [← ha1, ha2, hιp, hlu]
    -- Term 2: `(fst_p ∘ p ∘ ι) ∘ inl_p = fst_p ∘ inl_p - (fst_p ∘ h) ∘ Ψ`.
    have ht2 : (eqToHom (congrArg (quotientGradedModule C' C')
          (congrArg (· + 1) (Int.zero_add (-1))))).hom
        ((eqToHom (congrArg (quotientGradedModule C' C')
          (show (0 : ℤ) + 1 + (-1) = 0 + (-1) + 1 by omega))).hom
          (quotientCompositionMap C' F C' (0 + 1) (-1)
            ((eqToHom (congrArg (quotientGradedModule C' F)
              (show (0 : ℤ) + 1 + 0 = 0 + 1 by omega))).hom
              (quotientCompositionMap C' K F (0 + 1) 0
                ((eqToHom (congrArg (quotientGradedModule C' K)
                  (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
                  (quotientCompositionMap C' F K 1 0 fst_p (quotientOriginalMorphismElement p))) ι))
            inl_p)) =
        (eqToHom (congrArg (quotientGradedModule C' C') (add_neg_cancel 1))).hom
          (quotientCompositionMap C' F C' 1 (-1) fst_p inl_p) -
        (eqToHom (congrArg (quotientGradedModule C' C') (add_zero 0))).hom
          (quotientCompositionMap C' L C' 0 0
            ((eqToHom (congrArg (quotientGradedModule C' L) (add_neg_cancel 1))).hom
              (quotientCompositionMap C' F L 1 (-1) fst_p h)) Ψ) := by
      rw [hleft (show (0 : ℤ) + 1 + 0 = 0 + 1 by omega),
        quotientGradedModule_eqToHom_trans C' C',
        quotientGradedModule_eqToHom_trans C' C']
      all_goals try omega
      have ha1 : (eqToHom (congrArg (quotientGradedModule C' F)
            (show (1 : ℤ) + 0 = 0 + 1 + 0 by omega))).hom
          (quotientCompositionMap C' F F 1 0 fst_p
            ((eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
              (quotientCompositionMap F K F 0 0 (quotientOriginalMorphismElement p) ι))) =
          quotientCompositionMap C' K F (0 + 1) 0
            ((eqToHom (congrArg (quotientGradedModule C' K) (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
              (quotientCompositionMap C' F K 1 0 fst_p (quotientOriginalMorphismElement p))) ι :=
        quotientCompose_assoc_cast_roof C' F K F 1 0 0 0 (0 + 1) (0 + 1 + 0)
          (add_zero 0) (show (1 : ℤ) + 0 = 0 + 1 by omega)
          (show (1 : ℤ) + 0 = 0 + 1 + 0 by omega) rfl
          fst_p (quotientOriginalMorphismElement p) ι
      have hsplit := quotientCoconeFst_comp_inl_add_nullhomotopy_comp_inr u
      have hpι : (eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
          (quotientCompositionMap F K F 0 0 (quotientOriginalMorphismElement p) ι) =
          quotientIdentityElement F -
            (eqToHom (congrArg (quotientGradedModule F F) (neg_add_cancel 1))).hom
              (quotientCompositionMap F L F (-1) 1 h j) := by
        rw [← hsplit]
        unfold quotientCompose
        abel
      have hstep : (eqToHom (congrArg (quotientGradedModule C' C')
            (show (0 : ℤ) + 1 + 0 + (-1) = 0 by omega))).hom
          (quotientCompositionMap C' F C' (0 + 1 + 0) (-1)
            (quotientCompositionMap C' K F (0 + 1) 0
              ((eqToHom (congrArg (quotientGradedModule C' K)
                (show (1 : ℤ) + 0 = 0 + 1 by omega))).hom
                (quotientCompositionMap C' F K 1 0 fst_p (quotientOriginalMorphismElement p))) ι)
            inl_p) =
          (eqToHom (congrArg (quotientGradedModule C' C') (add_neg_cancel 1))).hom
            (quotientCompositionMap C' F C' 1 (-1)
              ((eqToHom (congrArg (quotientGradedModule C' F) (add_zero 1))).hom
                (quotientCompositionMap C' F F 1 0 fst_p
                  ((eqToHom (congrArg (quotientGradedModule F F) (add_zero 0))).hom
                    (quotientCompositionMap F K F 0 0 (quotientOriginalMorphismElement p) ι))))
              inl_p) := by
        rw [← ha1, hleft (show (1 : ℤ) + 0 = 0 + 1 + 0 by omega),
          hleft (add_zero 1), quotientGradedModule_eqToHom_trans C' C',
          quotientGradedModule_eqToHom_trans C' C']
        all_goals try omega
      refine hstep.trans ?_
      rw [hpι, map_sub, map_sub, map_sub, LinearMap.sub_apply, map_sub,
        quotientCompositionMap_right_unit]
      congr 1
      · dsimp only [Ψ, quotientTargetToConeCoconeFst, quotientCompose]
        have hb1 := quotientCompose_assoc_cast_roof C' F L F 1 (-1) 1 0 0 1
          (neg_add_cancel 1) (add_neg_cancel 1) (add_zero 1) (Int.zero_add 1)
          fst_p h j
        have hb2 := quotientCompose_assoc_cast_roof C' L F C' 0 1 (-1) 0 1 0
          (add_neg_cancel 1) (Int.zero_add 1) (add_zero 0) (add_neg_cancel 1)
          ((eqToHom (congrArg (quotientGradedModule C' L) (add_neg_cancel 1))).hom
            (quotientCompositionMap C' F L 1 (-1) fst_p h)) j inl_p
        rw [hb1]
        exact hb2.symm
    -- Term 3: `(snd_p ∘ (u0 ∘ j)) ∘ inl_p = (snd_p ∘ u0) ∘ Ψ`.
    have ht3 : (eqToHom (congrArg (quotientGradedModule C' C')
          (congrArg (· + 1) (Int.zero_add (-1))))).hom
        ((eqToHom (congrArg (quotientGradedModule C' C')
          (show (0 : ℤ) + 1 + (-1) = 0 + (-1) + 1 by omega))).hom
          (quotientCompositionMap C' F C' (0 + 1) (-1)
            (quotientCompositionMap C' K F 0 1 snd_p
              (quotientCompositionMap K L F 0 1 u0 j)) inl_p)) =
        quotientCompositionMap C' L C' 0 0
          (quotientCompositionMap C' K L 0 0 snd_p u0) Ψ := by
      rw [quotientGradedModule_eqToHom_trans C' C']
      all_goals try omega
      dsimp only [Ψ, quotientTargetToConeCoconeFst, quotientCompose]
      have hc1 := quotientCompose_assoc_cast_roof C' K L F 0 0 1 1 0 (0 + 1)
        (Int.zero_add 1) (add_zero 0) rfl rfl snd_p u0 j
      have hc2 := quotientCompose_assoc_cast_roof C' L F C' 0 1 (-1) 0 (0 + 1) 0
        (add_neg_cancel 1) rfl (add_zero 0) (show (0 : ℤ) + 1 + (-1) = 0 by omega)
        (quotientCompositionMap C' K L 0 0 snd_p u0) j inl_p
      have hc1' : quotientCompositionMap C' K F 0 1 snd_p
            (quotientCompositionMap K L F 0 1 u0 j) =
          quotientCompositionMap C' L F 0 1
            (quotientCompositionMap C' K L 0 0 snd_p u0) j := hc1
      rw [hc1']
      exact hc2.symm
    rw [ht1, ht2, ht3]
    have hcone := quotientConeFst_comp_inl_add_snd_comp_inr p
    unfold quotientCompose at hcone
    dsimp only [Φ, quotientConeCoconeFstToTarget, quotientCompose]
    rw [map_add, LinearMap.add_apply, ← hcone]
    have hsi : (eqToHom (congrArg (quotientGradedModule C' C') (add_zero 0))).hom
        (quotientCompositionMap C' K C' 0 0 snd_p inr_p) =
        quotientCompositionMap C' K C' 0 0 snd_p inr_p := rfl
    rw [hsi]
    have hz : ∀ (X Y : ComplexCategory) (x : quotientGradedModule X Y (0 + 0)),
        (eqToHom (congrArg (quotientGradedModule X Y) (add_zero 0))).hom x = x := fun _ _ _ ↦ rfl
    simp only [hz]
    dsimp only [C', F, p, fst_p, snd_p, inl_p, inr_p, h, u0]
    rw [sub_sub, ← add_sub_assoc]
    congr 1
    exact add_comm _ _
  have hΦΨ : quotientIdentityElement C' + quotientDGHomotopyBoundary C' C' H =
      quotientCompose Φ Ψ := by
    dsimp only [H]
    rw [quotientDGHomotopyBoundary, map_neg]
    change quotientIdentityElement C' + - quotientDGHomotopyBoundary C' C' H0 = _
    rw [hH0_d]
    abel
  exact ⟨H, hΦΨ, hΨΦ⟩

/-- **Strict bicartesian homotopy equivalence**: for every strict morphism `u : K ⟶ L` in
`ComplexCategory`, the canonical closed degree-`0` map
`Cone(dgMappingCoconeFst u) ⟶ L` is an equivalence edge in `correctedQuotientDGQCat`. -/
theorem dgMappingCone_dgMappingCoconeFst_edgeIsEquivalence
    {K L : ComplexCategory} (u : K ⟶ L) :
    EdgeIsEquivalence
      (TriangleData.coherentEdge CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphismOfClosed
          (quotientConeCoconeFstToTarget u)
          (quotientConeCoconeFstToTarget_closed u))) := by
  obtain ⟨H, hΦΨ, hΨΦ⟩ := dgMappingCone_dgMappingCoconeFst_homotopy_witness u
  exact correctedQuotientDG_edgeIsEquivalence_of_quotientHomotopy
    (quotientConeCoconeFstToTarget u) (quotientTargetToConeCoconeFst u)
    (quotientConeCoconeFstToTarget_closed u) (quotientTargetToConeCoconeFst_closed u)
    H 0 hΦΨ hΨΦ

/-- Sign-flip involution `X ⊞ Y ≅ X ⊞ Y` taking `(x, y) ↦ (x, -y)`. -/
def dgBiprodSndNegIso (X Y : ComplexCategory) :
    Limits.biprod X Y ≅ Limits.biprod X Y where
  hom := Limits.biprod.lift Limits.biprod.fst (-Limits.biprod.snd)
  inv := Limits.biprod.lift Limits.biprod.fst (-Limits.biprod.snd)
  hom_inv_id := by
    apply Limits.biprod.hom_ext <;> simp
  inv_hom_id := by
    apply Limits.biprod.hom_ext <;> simp

/-- Strict complex isomorphism `Cone(dgMappingCoconeFst (dgCospanPullbackMorphism f g)) ≅
dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)`. -/
def dgConeCospanPullbackFstIsoSpanPushout
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgMappingConeObject (dgMappingCoconeFst (dgCospanPullbackMorphism f g)) ≅
      dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g) :=
  dgMappingConeFunctor.mapIso
    (Arrow.isoMk (f := Arrow.mk (dgMappingCoconeFst (dgCospanPullbackMorphism f g)))
      (g := Arrow.mk (dgSpanPushoutMorphism (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)))
      (Iso.refl (dgCospanPullbackObject f g))
      (dgBiprodSndNegIso X Y)
      (by
        dsimp [dgBiprodSndNegIso, dgSpanPushoutMorphism, dgCospanPullbackFst,
          dgCospanPullbackSnd]
        apply Limits.biprod.hom_ext <;> simp))

/-- **Strict bicartesian cospan-pullback-then-pushout equivalence**: for every strict cospan
`X --f→ Z ←g-- Y` in `ComplexCategory`, the pushout of its pullback is equivalent to `Z` in
`correctedQuotientDGQCat` via a closed degree-`0` quotient morphism. -/
theorem dgSpanPushout_dgCospanPullback_edgeIsEquivalence
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (φ : quotientGradedModule
        (dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)) Z 0)
      (hφ : (quotientTotalDifferential
        (dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)) Z 0).hom φ = 0),
      EdgeIsEquivalence
        (TriangleData.coherentEdge CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphismOfClosed φ hφ)) := by
  let u := dgCospanPullbackMorphism f g
  let e := dgConeCospanPullbackFstIsoSpanPushout f g
  let P := dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)
  let C' := dgMappingConeObject (dgMappingCoconeFst u)
  let eInv0 := quotientOriginalMorphismElement e.inv
  let eHom0 := quotientOriginalMorphismElement e.hom
  let Φ := quotientConeCoconeFstToTarget u
  let Ψ := quotientTargetToConeCoconeFst u
  let φ : quotientGradedModule P Z 0 := quotientCompose eInv0 Φ
  let ψ : quotientGradedModule Z P 0 := quotientCompose Ψ eHom0
  have hφ : (quotientTotalDifferential P Z 0).hom φ = 0 :=
    quotientCompose_closed P C' Z eInv0 Φ
      (quotientOriginalMorphismElement_closed e.inv)
      (quotientConeCoconeFstToTarget_closed u)
  have hψ : (quotientTotalDifferential Z P 0).hom ψ = 0 :=
    quotientCompose_closed Z C' P Ψ eHom0
      (quotientTargetToConeCoconeFst_closed u)
      (quotientOriginalMorphismElement_closed e.hom)
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨H, hΦΨ, hΨΦ⟩ := dgMappingCone_dgMappingCoconeFst_homotopy_witness u
  let H_P : quotientGradedModule P P (-1) :=
    (eqToHom (congrArg (quotientGradedModule P P) (add_zero (-1 : ℤ)))).hom
      (quotientCompositionMap P C' P (-1) 0
        ((eqToHom (congrArg (quotientGradedModule P C') (Int.zero_add (-1)))).hom
          (quotientCompositionMap P C' C' 0 (-1) eInv0 H)) eHom0)
  refine correctedQuotientDG_edgeIsEquivalence_of_quotientHomotopy φ ψ hφ hψ H_P 0 ?_ ?_
  · have hH_P_d : quotientDGHomotopyBoundary P P H_P =
        (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
          (quotientCompositionMap P C' P 0 0
            ((eqToHom (congrArg (quotientGradedModule P C') (add_zero 0))).hom
              (quotientCompositionMap P C' C' 0 0 eInv0 (quotientDGHomotopyBoundary C' C' H)))
            eHom0) := by
      unfold quotientDGHomotopyBoundary
      dsimp only [H_P]
      rw [quotientTotalDifferential_cast_apply P P (add_zero (-1 : ℤ))]
      have hl1 := quotientCompositionMap_d P C' P (-1) 0
        ((eqToHom (congrArg (quotientGradedModule P C') (Int.zero_add (-1)))).hom
          (quotientCompositionMap P C' C' 0 (-1) eInv0 H)) eHom0
      rw [quotientOriginalMorphismElement_closed e.hom, map_zero, map_zero] at hl1
      rw [hl1]
      simp only [zero_add, Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul]
      rw [quotientTotalDifferential_cast_apply P C' (Int.zero_add (-1))]
      have hl2 := quotientCompositionMap_d P C' C' 0 (-1) eInv0 H
      rw [quotientOriginalMorphismElement_closed e.inv, map_zero, LinearMap.zero_apply,
        map_zero, Units.smul_def, zsmul_zero, add_zero] at hl2
      rw [hl2]
      rfl
    rw [hH_P_d]
    have hid : quotientIdentityElement P =
        (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
          (quotientCompositionMap P C' P 0 0
            ((eqToHom (congrArg (quotientGradedModule P C') (add_zero 0))).hom
              (quotientCompositionMap P C' C' 0 0 eInv0 (quotientIdentityElement C')))
            eHom0) := by
      rw [quotientCompositionMap_right_unit]
      have h1 : (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
          (quotientCompositionMap P C' P 0 0 eInv0 eHom0) =
          quotientOriginalMorphismElement (e.inv ≫ e.hom) :=
        quotientOriginalMorphismElement_comp e.inv e.hom
      rw [h1, e.inv_hom_id]; rfl
    rw [hid]
    have hadd : (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
        (quotientCompositionMap P C' P 0 0
          ((eqToHom (congrArg (quotientGradedModule P C') (add_zero 0))).hom
            (quotientCompositionMap P C' C' 0 0 eInv0 (quotientIdentityElement C')))
          eHom0) +
        (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
        (quotientCompositionMap P C' P 0 0
          ((eqToHom (congrArg (quotientGradedModule P C') (add_zero 0))).hom
            (quotientCompositionMap P C' C' 0 0 eInv0 (quotientDGHomotopyBoundary C' C' H)))
          eHom0) =
        (eqToHom (congrArg (quotientGradedModule P P) (add_zero 0))).hom
        (quotientCompositionMap P C' P 0 0
          ((eqToHom (congrArg (quotientGradedModule P C') (add_zero 0))).hom
            (quotientCompositionMap P C' C' 0 0 eInv0
              (quotientIdentityElement C' + quotientDGHomotopyBoundary C' C' H)))
          eHom0) := by
      simp only [map_add, LinearMap.add_apply]
    rw [hadd, hΦΨ]
    dsimp only [φ, ψ, quotientCompose]
    have ha1 : quotientCompositionMap P C' P 0 0 eInv0
          (quotientCompositionMap C' Z P 0 0 Φ (quotientCompositionMap Z C' P 0 0 Ψ eHom0)) =
        quotientCompositionMap P Z P 0 0 (quotientCompositionMap P C' Z 0 0 eInv0 Φ)
          (quotientCompositionMap Z C' P 0 0 Ψ eHom0) :=
      quotientCompose_assoc_cast_roof P C' Z P 0 0 0 0 0 0
        (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
        eInv0 Φ (quotientCompositionMap Z C' P 0 0 Ψ eHom0)
    have ha2 : quotientCompositionMap C' Z P 0 0 Φ (quotientCompositionMap Z C' P 0 0 Ψ eHom0) =
        quotientCompositionMap C' C' P 0 0 (quotientCompositionMap C' Z C' 0 0 Φ Ψ) eHom0 :=
      quotientCompose_assoc_cast_roof C' Z C' P 0 0 0 0 0 0
        (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
        Φ Ψ eHom0
    have ha3 : quotientCompositionMap P C' P 0 0 eInv0
          (quotientCompositionMap C' C' P 0 0 (quotientCompositionMap C' Z C' 0 0 Φ Ψ) eHom0) =
        quotientCompositionMap P C' P 0 0
          (quotientCompositionMap P C' C' 0 0 eInv0 (quotientCompositionMap C' Z C' 0 0 Φ Ψ))
          eHom0 :=
      quotientCompose_assoc_cast_roof P C' C' P 0 0 0 0 0 0
        (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
        eInv0 (quotientCompositionMap C' Z C' 0 0 Φ Ψ) eHom0
    change quotientCompositionMap P C' P 0 0
        (quotientCompositionMap P C' C' 0 0 eInv0 (quotientCompositionMap C' Z C' 0 0 Φ Ψ))
        eHom0 =
      quotientCompositionMap P Z P 0 0 (quotientCompositionMap P C' Z 0 0 eInv0 Φ)
        (quotientCompositionMap Z C' P 0 0 Ψ eHom0)
    rw [← ha3, ← ha2, ha1]
  · rw [quotientDGHomotopyBoundary, map_zero, add_zero]
    dsimp only [φ, ψ, quotientCompose]
    have ha1 : quotientCompositionMap Z C' Z 0 0 Ψ
          (quotientCompositionMap C' P Z 0 0 eHom0 (quotientCompositionMap P C' Z 0 0 eInv0 Φ)) =
        quotientCompositionMap Z P Z 0 0 (quotientCompositionMap Z C' P 0 0 Ψ eHom0)
          (quotientCompositionMap P C' Z 0 0 eInv0 Φ) :=
      quotientCompose_assoc_cast_roof Z C' P Z 0 0 0 0 0 0
        (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
        Ψ eHom0 (quotientCompositionMap P C' Z 0 0 eInv0 Φ)
    have ha2 : quotientCompositionMap C' P Z 0 0 eHom0 (quotientCompositionMap P C' Z 0 0 eInv0 Φ) =
        quotientCompositionMap C' C' Z 0 0 (quotientCompositionMap C' P C' 0 0 eHom0 eInv0) Φ :=
      quotientCompose_assoc_cast_roof C' P C' Z 0 0 0 0 0 0
        (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)
        eHom0 eInv0 Φ
    have hcomp : quotientCompositionMap C' P C' 0 0 eHom0 eInv0 =
        quotientOriginalMorphismElement (e.hom ≫ e.inv) :=
      quotientOriginalMorphismElement_comp e.hom e.inv
    have hlu : quotientCompositionMap C' C' Z 0 0 (quotientIdentityElement C') Φ = Φ :=
      quotientCompositionMap_left_unit C' Z 0 Φ
    change quotientIdentityElement Z =
      quotientCompositionMap Z P Z 0 0 (quotientCompositionMap Z C' P 0 0 Ψ eHom0)
        (quotientCompositionMap P C' Z 0 0 eInv0 Φ)
    rw [← ha1, ha2, hcomp, e.hom_inv_id]
    change quotientIdentityElement Z =
      quotientCompositionMap Z C' Z 0 0 Ψ
        (quotientCompositionMap C' C' Z 0 0 (quotientIdentityElement C') Φ)
    rw [hlu]
    rw [quotientDGHomotopyBoundary, map_zero, add_zero] at hΨΦ
    exact hΨΦ

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
