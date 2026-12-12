/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStableCalculus
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareUniversal
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCommaExtensions
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareRecognition
import LeanLCAExactChallenge.Infinity.MetrizableDGStableConstructions

/-!
# Direct-DG stable export: enriched-Hom universal properties, endpoint-fiber lifts, and strict 1-simplex representability

This file exports the direct-DG counterpart of the quotient square-universal, comma-extension,
and square-recognition infrastructure directly on `DirectDGSimplicialCategory`,
`DirectDGULiftSimplicialCategory`, and `directDGHomotopyCoherentNerveQCat` (with zero Drinfeld
words and zero non-flatness obstruction).
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial DrinfeldWord
open scoped MonoidalCategory Bicategory ZeroObject Simplicial

local instance directDGExport_hasBinaryBiproducts :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-! ### Part 1: Direct-DG shift adjunction and enriched-Hom universal properties -/

section DirectDGShiftAdjunction

private theorem cochain_ofHom_id_comp {C D : CochainComplex MetrizableLCA.{0} ℤ} {n : ℤ}
    (α : CochainComplex.HomComplex.Cochain C D n) :
    (CochainComplex.HomComplex.Cochain.ofHom (𝟙 C)).comp α (zero_add n) = α := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]

private theorem cochain_comp_ofHom_id {C D : CochainComplex MetrizableLCA.{0} ℤ} {n : ℤ}
    (α : CochainComplex.HomComplex.Cochain C D n) :
    α.comp (CochainComplex.HomComplex.Cochain.ofHom (𝟙 D)) (add_zero n) = α := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q),
    CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id]

/-- Forward cochain map `dgHomZModuleCochainComplex (K[-1]) L ⟶ dgHomZModuleCochainComplex K (L[+1])`
given in degree `n` by `α ↦ (-1)^n • ((t_K ∘ α) ∘ t_L)`. -/
def dgHomZModuleShiftNegOneToPosOne (K L : ComplexCategory) :
    dgHomZModuleCochainComplex (dgEnrichedShiftObject K (-1)) L ⟶
      dgHomZModuleCochainComplex K (dgEnrichedShiftObject L 1) where
  f n := ModuleCat.ofHom
    { toFun := fun α ↦
        n.negOnePow •
          (((dgShiftToNegOneCochain K).comp α (by omega : 1 + n = n + 1)).comp
            (dgShiftToPosOneCochain L) (by omega : (n + 1) + (-1) = n))
      map_add' := fun α β ↦ by
        rw [CochainComplex.HomComplex.Cochain.comp_add,
          CochainComplex.HomComplex.Cochain.add_comp, smul_add]
      map_smul' := fun r α ↦ by
        simp only [RingHom.id_apply]
        rw [CochainComplex.HomComplex.Cochain.comp_smul,
          CochainComplex.HomComplex.Cochain.smul_comp, smul_comm] }
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let α' : CochainComplex.HomComplex.Cochain (dgEnrichedShiftObject K (-1)).obj L.obj n := α
    change CochainComplex.HomComplex.δ n (n + 1)
        (n.negOnePow •
          (((dgShiftToNegOneCochain K).comp α' (by omega)).comp
            (dgShiftToPosOneCochain L) (by omega))) =
      (n + 1).negOnePow •
        (((dgShiftToNegOneCochain K).comp
            (CochainComplex.HomComplex.δ n (n + 1) α') (by omega)).comp
          (dgShiftToPosOneCochain L) (by omega))
    rw [CochainComplex.HomComplex.δ_units_smul]
    rw [CochainComplex.HomComplex.δ_comp ((dgShiftToNegOneCochain K).comp α' (by omega))
      (dgShiftToPosOneCochain L)
      (by omega : (n + 1) + (-1) = n) ((n + 1) + 1) 0 (n + 1)
      (by omega) (by omega) (by omega)]
    rw [dgShiftToPosOneCochain_delta, CochainComplex.HomComplex.Cochain.comp_zero, zero_add]
    rw [CochainComplex.HomComplex.δ_comp (dgShiftToNegOneCochain K) α'
      (by omega : 1 + n = n + 1) 2 (n + 1) ((n + 1) + 1)
      (by omega) (by omega) (by omega)]
    rw [dgShiftToNegOneCochain_delta, CochainComplex.HomComplex.Cochain.zero_comp,
      smul_zero, add_zero]
    rw [show (-1 : ℤ).negOnePow = (-1 : ℤˣ) by decide, smul_smul,
      Int.negOnePow_succ, mul_neg_one]

/-- Inverse cochain map `dgHomZModuleCochainComplex K (L[+1]) ⟶ dgHomZModuleCochainComplex (K[-1]) L`
given in degree `n` by `β ↦ (-1)^n • ((f_K ∘ β) ∘ f_L)`. -/
def dgHomZModuleShiftPosOneToNegOne (K L : ComplexCategory) :
    dgHomZModuleCochainComplex K (dgEnrichedShiftObject L 1) ⟶
      dgHomZModuleCochainComplex (dgEnrichedShiftObject K (-1)) L where
  f n := ModuleCat.ofHom
    { toFun := fun β ↦
        n.negOnePow •
          (((dgShiftFromNegOneCochain K).comp β (by omega : (-1) + n = n - 1)).comp
            (dgShiftFromPosOneCochain L) (by omega : (n - 1) + 1 = n))
      map_add' := fun α β ↦ by
        rw [CochainComplex.HomComplex.Cochain.comp_add,
          CochainComplex.HomComplex.Cochain.add_comp, smul_add]
      map_smul' := fun r α ↦ by
        simp only [RingHom.id_apply]
        rw [CochainComplex.HomComplex.Cochain.comp_smul,
          CochainComplex.HomComplex.Cochain.smul_comp, smul_comm] }
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    let β' : CochainComplex.HomComplex.Cochain K.obj (dgEnrichedShiftObject L 1).obj n := β
    change CochainComplex.HomComplex.δ n (n + 1)
        (n.negOnePow •
          (((dgShiftFromNegOneCochain K).comp β' (by omega)).comp
            (dgShiftFromPosOneCochain L) (by omega))) =
      (n + 1).negOnePow •
        (((dgShiftFromNegOneCochain K).comp
            (CochainComplex.HomComplex.δ n (n + 1) β') (by omega)).comp
          (dgShiftFromPosOneCochain L) (by omega))
    rw [CochainComplex.HomComplex.δ_units_smul]
    rw [CochainComplex.HomComplex.δ_comp ((dgShiftFromNegOneCochain K).comp β' (by omega))
      (dgShiftFromPosOneCochain L)
      (by omega : (n - 1) + 1 = n) ((n + 1) - 1) 2 (n + 1)
      (by omega) (by omega) (by omega)]
    rw [dgShiftFromPosOneCochain_delta, CochainComplex.HomComplex.Cochain.comp_zero, zero_add]
    rw [CochainComplex.HomComplex.δ_comp (dgShiftFromNegOneCochain K) β'
      (by omega : (-1) + n = n - 1) 0 (n + 1) ((n + 1) - 1)
      (by omega) (by omega) (by omega)]
    rw [dgShiftFromNegOneCochain_delta, CochainComplex.HomComplex.Cochain.zero_comp,
      smul_zero, add_zero]
    rw [show (1 : ℤ).negOnePow = (-1 : ℤˣ) by decide, smul_smul,
      Int.negOnePow_succ, mul_neg_one]

/-- **Direct-DG cochain shift adjunction**:
`dgHomZModuleCochainComplex (K[-1]) L ≅ dgHomZModuleCochainComplex K (L[+1])`. -/
def dgHomZModuleShiftNegOneAdjunctionIso (K L : ComplexCategory) :
    dgHomZModuleCochainComplex (dgEnrichedShiftObject K (-1)) L ≅
      dgHomZModuleCochainComplex K (dgEnrichedShiftObject L 1) where
  hom := dgHomZModuleShiftNegOneToPosOne K L
  inv := dgHomZModuleShiftPosOneToNegOne K L
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext; funext n
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
    let α' : CochainComplex.HomComplex.Cochain (dgEnrichedShiftObject K (-1)).obj L.obj n := α
    change n.negOnePow •
        (((dgShiftFromNegOneCochain K).comp
            (n.negOnePow •
              (((dgShiftToNegOneCochain K).comp α' (by omega)).comp
                (dgShiftToPosOneCochain L) (by omega))) (by omega)).comp
          (dgShiftFromPosOneCochain L) (by omega)) = α'
    rw [CochainComplex.HomComplex.Cochain.comp_units_smul,
      CochainComplex.HomComplex.Cochain.units_smul_comp, smul_smul,
      Int.units_mul_self, one_smul]
    rw [← CochainComplex.HomComplex.Cochain.comp_assoc
        (dgShiftFromNegOneCochain K) ((dgShiftToNegOneCochain K).comp α' (by omega))
        (dgShiftToPosOneCochain L)
        (by omega : (-1) + (n + 1) = n) (by omega : (n + 1) + (-1) = n)
        (by omega : (-1) + (n + 1) + (-1) = n - 1)]
    rw [← CochainComplex.HomComplex.Cochain.comp_assoc
        (dgShiftFromNegOneCochain K) (dgShiftToNegOneCochain K) α'
        (neg_add_cancel 1) (by omega : 1 + n = n + 1) (by omega : (-1) + 1 + n = n)]
    rw [dgShiftFromNegOneCochain_comp_to,
      cochain_ofHom_id_comp]
    rw [CochainComplex.HomComplex.Cochain.comp_assoc
        α' (dgShiftToPosOneCochain L) (dgShiftFromPosOneCochain L)
        (by omega : n + (-1) = n - 1) (neg_add_cancel 1) (by omega : n + (-1) + 1 = n)]
    rw [dgShiftToPosOneCochain_comp_from,
      cochain_comp_ofHom_id]
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext; funext n
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro β
    let β' : CochainComplex.HomComplex.Cochain K.obj (dgEnrichedShiftObject L 1).obj n := β
    change n.negOnePow •
        (((dgShiftToNegOneCochain K).comp
            (n.negOnePow •
              (((dgShiftFromNegOneCochain K).comp β' (by omega)).comp
                (dgShiftFromPosOneCochain L) (by omega))) (by omega)).comp
          (dgShiftToPosOneCochain L) (by omega)) = β'
    rw [CochainComplex.HomComplex.Cochain.comp_units_smul,
      CochainComplex.HomComplex.Cochain.units_smul_comp, smul_smul,
      Int.units_mul_self, one_smul]
    rw [← CochainComplex.HomComplex.Cochain.comp_assoc
        (dgShiftToNegOneCochain K) ((dgShiftFromNegOneCochain K).comp β' (by omega))
        (dgShiftFromPosOneCochain L)
        (by omega : 1 + (n - 1) = n) (by omega : (n - 1) + 1 = n)
        (by omega : 1 + (n - 1) + 1 = n + 1)]
    rw [← CochainComplex.HomComplex.Cochain.comp_assoc
        (dgShiftToNegOneCochain K) (dgShiftFromNegOneCochain K) β'
        (add_neg_cancel 1) (by omega : (-1) + n = n - 1) (by omega : 1 + (-1) + n = n)]
    rw [dgShiftToNegOneCochain_comp_from,
      cochain_ofHom_id_comp]
    rw [CochainComplex.HomComplex.Cochain.comp_assoc
        β' (dgShiftFromPosOneCochain L) (dgShiftToPosOneCochain L)
        (by omega : n + 1 = n + 1) (add_neg_cancel 1) (by omega : n + 1 + (-1) = n)]
    rw [dgShiftFromPosOneCochain_comp_to,
      cochain_comp_ofHom_id]

/-- **Direct-DG enriched-Hom shift adjunction** in `DirectDGSimplicialCategory`:
`Map(K[-1], L) ≅ Map(K, L[+1])`. -/
def directDGShiftNegOneAdjunctionEnrichedHomIso (K L : ComplexCategory) :
    (directDGObject (dgEnrichedShiftObject K (-1)) ⟶[SSet.{0}] directDGObject L) ≅
      (directDGObject K ⟶[SSet.{0}] directDGObject (dgEnrichedShiftObject L 1)) :=
  dgNonpositiveDoldKanSSetFunctor.mapIso (dgHomZModuleShiftNegOneAdjunctionIso K L)

/-- **Universe-lifted direct-DG enriched-Hom shift adjunction** in
`DirectDGULiftSimplicialCategory`. -/
def directDGULiftShiftNegOneAdjunctionEnrichedHomIso (K L : ComplexCategory) :
    (directDGULiftObject (dgEnrichedShiftObject K (-1)) ⟶[SSet.{1}] directDGULiftObject L) ≅
      (directDGULiftObject K ⟶[SSet.{1}] directDGULiftObject (dgEnrichedShiftObject L 1)) :=
  SSet.uliftFunctor.{1, 0}.mapIso (directDGShiftNegOneAdjunctionEnrichedHomIso K L)

end DirectDGShiftAdjunction

/-! ### Part 2: Direct-DG postcomposition, mapping cocone, cospan pullback, and span pushout -/

section DirectDGCoconeAndSquareUniversal

/-- `SSet.uliftFunctor.{1, 0}` preserves pullbacks. -/
theorem ssetUlift_map_isPullback
    {P X Y Z : SSet.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback
      (SSet.uliftFunctor.{1, 0}.map fst)
      (SSet.uliftFunctor.{1, 0}.map snd)
      (SSet.uliftFunctor.{1, 0}.map f)
      (SSet.uliftFunctor.{1, 0}.map g) := by
  have hcomm : SSet.uliftFunctor.{1, 0}.map fst ≫ SSet.uliftFunctor.{1, 0}.map f =
      SSet.uliftFunctor.{1, 0}.map snd ≫ SSet.uliftFunctor.{1, 0}.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (SSet.uliftFunctor.{1, 0}.map fst) (SSet.uliftFunctor.{1, 0}.map snd) hcomm)
    fun s ↦ ?_)
  let liftApp : ∀ (U : SimplexCategoryᵒᵖ), s.pt.obj U → (SSet.uliftFunctor.{1, 0}.obj P).obj U :=
    fun U x ↦
      let α : (Δ[U.unop.len] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm (s.fst.app U x).down
      let β : (Δ[U.unop.len] : SSet.{0}) ⟶ Y := SSet.yonedaEquiv.symm (s.snd.app U x).down
      have hαβ : α ≫ f = β ≫ g := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) x)
      ULift.up (SSet.yonedaEquiv (h.lift α β hαβ))
  refine ⟨{ app := fun U ↦ ↾liftApp U
            naturality := fun U V θ ↦ by
              ext x
              apply congrArg ULift.up
              apply SSet.yonedaEquiv.symm.injective
              change SSet.yonedaEquiv.symm (liftApp V (s.pt.map θ x)).down =
                SSet.yonedaEquiv.symm (P.map θ (liftApp U x).down)
              dsimp only [liftApp]
              rw [Equiv.symm_apply_apply]
              let αU := SSet.yonedaEquiv.symm (s.fst.app U x).down
              let βU := SSet.yonedaEquiv.symm (s.snd.app U x).down
              have hαβU : αU ≫ f = βU ≫ g := by
                apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
                  Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) x)
              have hnat : ∀ {Z : SSet.{0}} (k : SSet.stdSimplex.obj U.unop ⟶ Z),
                  SSet.yonedaEquiv (SSet.stdSimplex.map θ.unop ≫ k) = Z.map θ (SSet.yonedaEquiv k) := by
                intro Z k
                exact (ConcreteCategory.congr_hom (k.naturality θ)
                  (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
              have hmap : SSet.yonedaEquiv.symm
                  (P.map θ (SSet.yonedaEquiv (h.lift αU βU hαβU))) =
                  SSet.stdSimplex.map θ.unop ≫ h.lift αU βU hαβU := by
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, hnat]
              rw [hmap]
              apply h.hom_ext
              · rw [Category.assoc, h.lift_fst, h.lift_fst]
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, hnat, Equiv.apply_symm_apply]
                exact congrArg ULift.down (ConcreteCategory.congr_hom (s.fst.naturality θ) x)
              · rw [Category.assoc, h.lift_snd, h.lift_snd]
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, hnat, Equiv.apply_symm_apply]
                exact congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality θ) x) },
    ?_, ?_, ?_⟩
  · ext U x
    apply ULift.down_injective
    change fst.app U (SSet.yonedaEquiv (h.lift _ _ _)) = (s.fst.app U x).down
    rw [← SSet.yonedaEquiv_comp, h.lift_fst, Equiv.apply_symm_apply]
  · ext U x
    apply ULift.down_injective
    change snd.app U (SSet.yonedaEquiv (h.lift _ _ _)) = (s.snd.app U x).down
    rw [← SSet.yonedaEquiv_comp, h.lift_snd, Equiv.apply_symm_apply]
  · intro m hm₁ hm₂
    ext U x
    apply ULift.down_injective
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (m.app U x).down =
      SSet.yonedaEquiv.symm (liftApp U x).down
    dsimp only [liftApp]
    rw [Equiv.symm_apply_apply]
    apply h.hom_ext
    · rw [h.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ U) x)
    · rw [h.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ U) x)

/-- Universe-lifted nonpositive Dold--Kan functor `CochainComplex (ModuleCat.{0} ℤ) ℤ ⥤ SSet.{1}`. -/
def dgULiftNonpositiveDoldKanSSetFunctor :
    CochainComplex (ModuleCat.{0} ℤ) ℤ ⥤ SSet.{1} :=
  dgNonpositiveDoldKanSSetFunctor ⋙ SSet.uliftFunctor.{1, 0}

theorem dgULiftNonpositiveDoldKanSSet_map_isPullback
    {P X Y Z : CochainComplex (ModuleCat.{0} ℤ) ℤ}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback
      (dgULiftNonpositiveDoldKanSSetFunctor.map fst)
      (dgULiftNonpositiveDoldKanSSetFunctor.map snd)
      (dgULiftNonpositiveDoldKanSSetFunctor.map f)
      (dgULiftNonpositiveDoldKanSSetFunctor.map g) :=
  ssetUlift_map_isPullback (dgNonpositiveDoldKanSSet_map_isPullback h)

/-- Universe-lifted enriched-Hom path-fiber isomorphism for `dgMappingConeObject`. -/
def directDGULiftMappingConePathFiberEnrichedHomIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGULiftObject (dgMappingConeObject f) ⟶[SSet.{1}] directDGULiftObject T) ≅
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgHomPrecompositionPathFiber T f) :=
  SSet.uliftFunctor.{1, 0}.mapIso (directDGMappingConePathFiberEnrichedHomIso T f)

def directDGULiftMappingConePathFiberFst
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGULiftObject (dgMappingConeObject f) ⟶[SSet.{1}] directDGULiftObject T) ⟶
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgHomZModuleCochainComplex L T) :=
  SSet.uliftFunctor.{1, 0}.map (directDGMappingConePathFiberFst T f)

def directDGULiftMappingConePathFiberSnd
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGULiftObject (dgMappingConeObject f) ⟶[SSet.{1}] directDGULiftObject T) ⟶
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgHomPrecompositionPathObject T K) :=
  SSet.uliftFunctor.{1, 0}.map (directDGMappingConePathFiberSnd T f)

theorem directDGULiftMappingConeEnrichedHom_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (directDGULiftMappingConePathFiberFst T f)
      (directDGULiftMappingConePathFiberSnd T f)
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPrecompositionZeroEndpoints T f))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPrecompositionPathEndpoints T K)) :=
  ssetUlift_map_isPullback (directDGMappingConeEnrichedHom_isPullback T f)

/-- Additive identities for `dgHomZModulePrecomposition`. -/
theorem dgHomZModulePrecomposition_id (T K : ComplexCategory) :
    dgHomZModulePrecomposition T (𝟙 K) = 𝟙 (dgHomZModuleCochainComplex K T) := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change (CochainComplex.HomComplex.Cochain.ofHom (𝟙 K.obj)).comp γ (zero_add n) = γ
  exact cochain_ofHom_id_comp γ

theorem dgHomZModulePrecomposition_zero (T K L : ComplexCategory) :
    dgHomZModulePrecomposition T (0 : K ⟶ L) = 0 := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change (CochainComplex.HomComplex.Cochain.ofHom (0 : K.obj ⟶ L.obj)).comp γ (zero_add n) = 0
  rw [CochainComplex.HomComplex.Cochain.ofHom_zero, CochainComplex.HomComplex.Cochain.zero_comp]

theorem dgHomZModulePrecomposition_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    dgHomZModulePrecomposition T (f + g) =
      dgHomZModulePrecomposition T f + dgHomZModulePrecomposition T g := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change (CochainComplex.HomComplex.Cochain.ofHom (f.hom + g.hom)).comp γ (zero_add n) =
    (CochainComplex.HomComplex.Cochain.ofHom f.hom).comp γ (zero_add n) +
    (CochainComplex.HomComplex.Cochain.ofHom g.hom).comp γ (zero_add n)
  rw [CochainComplex.HomComplex.Cochain.ofHom_add, CochainComplex.HomComplex.Cochain.add_comp]

theorem dgHomZModulePrecomposition_neg (T : ComplexCategory) {K L : ComplexCategory}
    (f : K ⟶ L) :
    dgHomZModulePrecomposition T (-f) = - dgHomZModulePrecomposition T f := by
  have h := dgHomZModulePrecomposition_add T f (-f)
  rw [add_neg_cancel, dgHomZModulePrecomposition_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Postcomposition on `dgHomZModuleCochainComplex` induced by a bounded-complex morphism. -/
def dgHomZModulePostcomp (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    dgHomZModuleCochainComplex T K ⟶ dgHomZModuleCochainComplex T L where
  f n := ModuleCat.ofHom
    { toFun := fun γ ↦ γ.comp (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero n)
      map_add' := fun γ γ' ↦
        CochainComplex.HomComplex.Cochain.add_comp γ γ' _ (add_zero n)
      map_smul' := fun r γ ↦
        CochainComplex.HomComplex.Cochain.smul_comp r γ _ (add_zero n) }
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro γ
    simp [dgHomZModuleCochainComplex, CochainComplex.HomComplex.δ_comp_ofHom]

theorem dgHomZModulePostcomp_id (T K : ComplexCategory) :
    dgHomZModulePostcomp T (𝟙 K) = 𝟙 (dgHomZModuleCochainComplex T K) := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (𝟙 K.obj)) (add_zero n) = γ
  exact cochain_comp_ofHom_id γ

theorem dgHomZModulePostcomp_comp (T : ComplexCategory) {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) :
    dgHomZModulePostcomp T (f ≫ g) =
      dgHomZModulePostcomp T f ≫ dgHomZModulePostcomp T g := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (f.hom ≫ g.hom)) (add_zero n) =
    (γ.comp (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero n)).comp
      (CochainComplex.HomComplex.Cochain.ofHom g.hom) (add_zero n)
  rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
    CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
      (add_zero n) (add_zero 0) (by omega : n + 0 + 0 = n)]

theorem dgHomZModulePostcomp_zero (T K L : ComplexCategory) :
    dgHomZModulePostcomp T (0 : K ⟶ L) = 0 := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (0 : K.obj ⟶ L.obj)) (add_zero n) = 0
  rw [CochainComplex.HomComplex.Cochain.ofHom_zero, CochainComplex.HomComplex.Cochain.comp_zero]

theorem dgHomZModulePostcomp_add (T : ComplexCategory) {K L : ComplexCategory}
    (f g : K ⟶ L) :
    dgHomZModulePostcomp T (f + g) =
      dgHomZModulePostcomp T f + dgHomZModulePostcomp T g := by
  apply HomologicalComplex.Hom.ext; funext n
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro γ
  change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (f.hom + g.hom)) (add_zero n) =
    γ.comp (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero n) +
    γ.comp (CochainComplex.HomComplex.Cochain.ofHom g.hom) (add_zero n)
  rw [CochainComplex.HomComplex.Cochain.ofHom_add, CochainComplex.HomComplex.Cochain.comp_add]

theorem dgHomZModulePostcomp_neg (T : ComplexCategory) {K L : ComplexCategory}
    (f : K ⟶ L) :
    dgHomZModulePostcomp T (-f) = - dgHomZModulePostcomp T f := by
  have h := dgHomZModulePostcomp_add T f (-f)
  rw [add_neg_cancel, dgHomZModulePostcomp_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The canonical degree-`(-1)` cochain `Cone(f)[-1] ⟶ L` witnessing
`dgMappingCoconeFst f ≫ f ~ 0`. -/
def dgCoconeNullhomotopyCochain {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex.HomComplex.Cochain (dgMappingCoconeObject f).obj L.obj (-1) :=
  - ((dgShiftFromNegOneCochain (dgMappingConeObject f)).comp
      (CochainComplex.mappingCone.snd
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)) (add_zero (-1)))

theorem dgMappingCoconeFst_ofHom {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom =
      (dgShiftFromNegOneCochain (dgMappingConeObject f)).comp
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1 (neg_add_cancel 1) := by
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  rw [CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (neg_add_cancel 1)
      p (p - 1) p (by omega) (by omega)]
  exact congrArg (fun φ ↦ φ.f p)
    ((boundedCochainComplex MetrizableLCA.{0}).ι.map_preimage
      (X := dgMappingCoconeObject f) (Y := K) (f := _))

theorem dgCoconeNullhomotopyCochain_delta {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex.HomComplex.δ (-1) 0 (dgCoconeNullhomotopyCochain f) =
      CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f ≫ f).hom := by
  unfold dgCoconeNullhomotopyCochain
  rw [CochainComplex.HomComplex.δ_neg]
  rw [CochainComplex.HomComplex.δ_comp
    (dgShiftFromNegOneCochain (dgMappingConeObject f))
    (CochainComplex.mappingCone.snd ((boundedCochainComplex MetrizableLCA.{0}).ι.map f))
    (add_zero (-1)) 0 1 0 (by omega) (by omega) (by omega)]
  rw [dgShiftFromNegOneCochain_delta, CochainComplex.HomComplex.Cochain.zero_comp,
    smul_zero, add_zero]
  rw [CochainComplex.mappingCone.δ_snd,
    CochainComplex.HomComplex.Cochain.comp_neg, neg_neg]
  rw [← CochainComplex.HomComplex.Cochain.comp_assoc
    (dgShiftFromNegOneCochain (dgMappingConeObject f))
    (CochainComplex.mappingCone.fst ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1
    (CochainComplex.HomComplex.Cochain.ofHom ((boundedCochainComplex MetrizableLCA.{0}).ι.map f))
    (neg_add_cancel 1) (add_zero 1) (by omega)]
  rw [← dgMappingCoconeFst_ofHom, ← CochainComplex.HomComplex.Cochain.ofHom_comp]
  rfl

/-- Postcomposition path object, endpoints, and path fiber for `dgHomZModuleCochainComplex`. -/
abbrev dgHomPostcompositionPathObject (T L : ComplexCategory) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  HomologicalComplex.pathObject (dgHomZModuleCochainComplex T L)

def dgHomPostcompositionPathEndpoints (T L : ComplexCategory) :
    dgHomPostcompositionPathObject T L ⟶
      (dgHomZModuleCochainComplex T L ⨯ dgHomZModuleCochainComplex T L) :=
  Limits.prod.lift
    (HomologicalComplex.pathObject.π₀ (dgHomZModuleCochainComplex T L))
    (HomologicalComplex.pathObject.π₁ (dgHomZModuleCochainComplex T L))

def dgHomPostcompositionZeroEndpoints (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    dgHomZModuleCochainComplex T K ⟶
      (dgHomZModuleCochainComplex T L ⨯ dgHomZModuleCochainComplex T L) :=
  Limits.prod.lift (dgHomZModulePostcomp T f) 0

abbrev dgHomPostcompositionPathFiber (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Limits.pullback (dgHomPostcompositionZeroEndpoints T f)
    (dgHomPostcompositionPathEndpoints T L)

theorem dgHomPostcompositionPathFiber_isPullback (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
        (dgHomPostcompositionPathEndpoints T L))
      (Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
        (dgHomPostcompositionPathEndpoints T L))
      (dgHomPostcompositionZeroEndpoints T f)
      (dgHomPostcompositionPathEndpoints T L) :=
  IsPullback.of_hasPullback _ _

/-- A degree `-1` cochain induces a degree `-1` postcomposition cochain on covariant dg Hom
complexes (no degree-dependent sign needed in Mathlib's `δ_comp` convention). -/
def dgHomPostcompositionHomotopyCochain (T : ComplexCategory)
    {X Y : ComplexCategory}
    (z : CochainComplex.HomComplex.Cochain X.obj Y.obj (-1)) :
    CochainComplex.HomComplex.Cochain
      (dgHomZModuleCochainComplex T X) (dgHomZModuleCochainComplex T Y) (-1) :=
  CochainComplex.HomComplex.Cochain.mk (fun p q hpq ↦ ModuleCat.ofHom
    { toFun := fun γ ↦ γ.comp z hpq
      map_add' := fun γ γ' ↦ CochainComplex.HomComplex.Cochain.add_comp γ γ' z hpq
      map_smul' := fun r γ ↦ by
        simp only [RingHom.id_apply]
        exact CochainComplex.HomComplex.Cochain.smul_comp r γ z hpq })

theorem dgHomPostcompositionHomotopyCochain_delta
    (T : ComplexCategory) {X Y : ComplexCategory}
    (g₀ g₁ : X ⟶ Y)
    (z : CochainComplex.HomComplex.Cochain X.obj Y.obj (-1))
    (hz : CochainComplex.HomComplex.δ (-1) 0 z =
      CochainComplex.HomComplex.Cochain.ofHom g₀.hom -
        CochainComplex.HomComplex.Cochain.ofHom g₁.hom) :
    CochainComplex.HomComplex.δ (-1) 0
        (dgHomPostcompositionHomotopyCochain T z) =
      CochainComplex.HomComplex.Cochain.ofHom (dgHomZModulePostcomp T g₀) -
        CochainComplex.HomComplex.Cochain.ofHom (dgHomZModulePostcomp T g₁) := by
  ext p
  rename_i γ
  let γ' : CochainComplex.HomComplex.Cochain T.obj X.obj p := γ
  rw [CochainComplex.HomComplex.δ_neg_one_cochain]
  simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
  rw [Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.up ℤ).Rel (p - 1) p by simp)
    (show (ComplexShape.up ℤ).Rel p (p + 1) by simp)]
  simp only [dgHomPostcompositionHomotopyCochain, CochainComplex.HomComplex.Cochain.mk_v,
    CochainComplex.HomComplex.Cochain.sub_v, CochainComplex.HomComplex.Cochain.ofHom_v,
    dgHomZModuleCochainComplex, dgHomZModulePostcomp,
    ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sub, ModuleCat.hom_ofHom,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    CochainComplex.HomComplex.δ_hom_apply]
  change (CochainComplex.HomComplex.δ p (p + 1) γ').comp z (by omega) +
      CochainComplex.HomComplex.δ (p - 1) p (γ'.comp z (by omega)) =
    γ'.comp (CochainComplex.HomComplex.Cochain.ofHom g₀.hom) (add_zero p) -
      γ'.comp (CochainComplex.HomComplex.Cochain.ofHom g₁.hom) (add_zero p)
  rw [CochainComplex.HomComplex.δ_comp γ' z (by omega : p + (-1) = p - 1) (p + 1) 0 p
    (by omega) (by omega) (by omega)]
  rw [hz, show (-1 : ℤ).negOnePow = (-1 : ℤˣ) by decide,
    Units.neg_smul, one_smul, CochainComplex.HomComplex.Cochain.comp_sub]
  abel

/-- Nullhomotopy of `dgHomZModulePostcomp T (dgMappingCoconeFst f) ≫ dgHomZModulePostcomp T f`. -/
def dgMappingCoconePostcompositionNullhomotopy (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    Homotopy
      (dgHomZModulePostcomp T (dgMappingCoconeFst f) ≫
        dgHomZModulePostcomp T f) 0 :=
  (CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
    ⟨dgHomPostcompositionHomotopyCochain T (dgCoconeNullhomotopyCochain f), by
      rw [← dgHomZModulePostcomp_comp]
      have h := dgHomPostcompositionHomotopyCochain_delta T (dgMappingCoconeFst f ≫ f) 0
        (dgCoconeNullhomotopyCochain f) (by
          rw [dgCoconeNullhomotopyCochain_delta]
          change _ = _ - CochainComplex.HomComplex.Cochain.ofHom (0 : (dgMappingCoconeObject f).obj ⟶ L.obj)
          rw [CochainComplex.HomComplex.Cochain.ofHom_zero, sub_zero])
      rw [dgHomZModulePostcomp_zero, CochainComplex.HomComplex.Cochain.ofHom_zero,
        sub_zero] at h
      simpa using h.symm⟩

def dgMappingCoconeHomToPathObject (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    dgHomZModuleCochainComplex T (dgMappingCoconeObject f) ⟶
      dgHomPostcompositionPathObject T L :=
  HomologicalComplex.pathObject.lift
    (dgHomZModulePostcomp T (dgMappingCoconeFst f) ≫ dgHomZModulePostcomp T f)
    0 (dgMappingCoconePostcompositionNullhomotopy T f)

def dgMappingCoconeHomToPathFiber (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    dgHomZModuleCochainComplex T (dgMappingCoconeObject f) ⟶
      dgHomPostcompositionPathFiber T f :=
  Limits.pullback.lift
    (dgHomZModulePostcomp T (dgMappingCoconeFst f))
    (dgMappingCoconeHomToPathObject T f)
    (by
      apply Limits.prod.hom_ext
      · simp only [dgHomPostcompositionZeroEndpoints, dgHomPostcompositionPathEndpoints,
          Category.assoc, Limits.prod.lift_fst, dgMappingCoconeHomToPathObject,
          HomologicalComplex.pathObject.lift_π₀]
      · simp only [dgHomPostcompositionZeroEndpoints, dgHomPostcompositionPathEndpoints,
          Category.assoc, Limits.prod.lift_snd, Limits.comp_zero,
          dgMappingCoconeHomToPathObject, HomologicalComplex.pathObject.lift_π₁])

/-- Degreewise explicit inverse to `dgMappingCoconeHomToPathFiber`, showing it is a cochain
isomorphism `dgHomZModuleCochainComplex T (Cone(f)[-1]) ≅ dgHomPostcompositionPathFiber T f`. -/
def dgMappingCoconeHomPathFiberIso (T : ComplexCategory)
    {K L : ComplexCategory} (f : K ⟶ L) :
    dgHomZModuleCochainComplex T (dgMappingCoconeObject f) ≅
      dgHomPostcompositionPathFiber T f := by
  haveI : IsIso (dgMappingCoconeHomToPathFiber T f) := by
    have : ∀ n, IsIso ((dgMappingCoconeHomToPathFiber T f).f n) := fun n ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      let invFun : (dgHomPostcompositionPathFiber T f).X n →
          (dgHomZModuleCochainComplex T (dgMappingCoconeObject f)).X n := fun w ↦
        let a : CochainComplex.HomComplex.Cochain T.obj K.obj n :=
          ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
            (dgHomPostcompositionPathEndpoints T L)).f n).hom w
        let b : CochainComplex.HomComplex.Cochain T.obj L.obj (n - 1) :=
          pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
            (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
              (dgHomPostcompositionPathEndpoints T L)).f n).hom w)
        ((dgMappingConeCochainAddEquiv T f (n - 1)).symm (by
            have h1 : n - 1 + 1 = n := by omega
            exact (h1.symm ▸ a, -b))).comp
          (dgShiftToNegOneCochain (dgMappingConeObject f)) (by omega : (n - 1) + 1 = n)
      have hleft : Function.LeftInverse invFun
          (((dgMappingCoconeHomToPathFiber T f).f n).hom) := by
        intro γ
        let γ' : CochainComplex.HomComplex.Cochain T.obj (dgMappingCoconeObject f).obj n := γ
        have hfst : ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
              (dgHomPostcompositionPathEndpoints T L)).f n).hom
            (((dgMappingCoconeHomToPathFiber T f).f n).hom γ') =
            γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
              (add_zero n) := by
          have h : dgMappingCoconeHomToPathFiber T f ≫
              Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                (dgHomPostcompositionPathEndpoints T L) =
              dgHomZModulePostcomp T (dgMappingCoconeFst f) :=
            Limits.pullback.lift_fst _ _ _
          exact congrArg (fun φ ↦ (φ.f n).hom γ') h
        have hsnd : pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
              (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                (dgHomPostcompositionPathEndpoints T L)).f n).hom
              (((dgMappingCoconeHomToPathFiber T f).f n).hom γ')) =
            γ'.comp (dgCoconeNullhomotopyCochain f) (by omega) := by
          have h0 : dgMappingCoconeHomToPathFiber T f ≫
              Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                (dgHomPostcompositionPathEndpoints T L) =
              dgMappingCoconeHomToPathObject T f :=
            Limits.pullback.lift_snd _ _ _
          have h := congrArg (fun φ ↦ pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
              ((φ.f n).hom γ')) h0
          simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
          rw [h]
          dsimp only [dgMappingCoconeHomToPathObject]
          have hcoord := ConcreteCategory.congr_hom
            (pathObject_lift_homotopyCoordinate
              (dgHomZModulePostcomp T (dgMappingCoconeFst f) ≫ dgHomZModulePostcomp T f) 0
              (dgMappingCoconePostcompositionNullhomotopy T f) n) γ'
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcoord
          rw [hcoord]
          simp [dgMappingCoconePostcompositionNullhomotopy, dgHomPostcompositionHomotopyCochain,
            dite_eq_left (show n + -1 = n - 1 by omega)]
          rfl
        suffices hsh : (invFun (((dgMappingCoconeHomToPathFiber T f).f n).hom γ')).comp
              (dgShiftFromNegOneCochain (dgMappingConeObject f)) (by omega : n + (-1) = n - 1) =
            γ'.comp (dgShiftFromNegOneCochain (dgMappingConeObject f)) (by omega : n + (-1) = n - 1) by
          have hcomp := congrArg (fun c ↦ c.comp (dgShiftToNegOneCochain (dgMappingConeObject f))
            (by omega : (n - 1) + 1 = n)) hsh
          rw [CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
              (by omega) (neg_add_cancel 1) (by omega),
            CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
              (by omega) (neg_add_cancel 1) (by omega),
            dgShiftFromNegOneCochain_comp_to] at hcomp
          erw [cochain_comp_ofHom_id, cochain_comp_ofHom_id] at hcomp
          exact hcomp
        dsimp only [invFun]
        rw [hfst, hsnd]
        rw [CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
            (by omega : (n - 1) + 1 = n) (add_neg_cancel 1) (by omega : (n - 1) + 1 + (-1) = n - 1),
          dgShiftToNegOneCochain_comp_from]
        erw [cochain_comp_ofHom_id]
        rw [dgMappingConeCochain_ext_to_iff T f (n - 1) (n - 1 + 1) rfl]
        constructor
        · have h1 := congrArg Prod.fst ((dgMappingConeCochainAddEquiv T f (n - 1)).apply_symm_apply
            (show CochainComplex.HomComplex.Cochain T.obj K.obj (n - 1 + 1) ×
                CochainComplex.HomComplex.Cochain T.obj L.obj (n - 1) from
              (show n - 1 + 1 = n by omega |>.symm ▸
                γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                  (add_zero n),
               - (γ'.comp (dgCoconeNullhomotopyCochain f) (by omega)))))
          have h1' : ((dgMappingConeCochainAddEquiv T f (n - 1)).symm
              (show n - 1 + 1 = n by omega |>.symm ▸
                γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                  (add_zero n),
               - (γ'.comp (dgCoconeNullhomotopyCochain f) (by omega)))).comp
                (CochainComplex.mappingCone.fst
                  ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1 rfl =
              (show n - 1 + 1 = n by omega).symm ▸
                γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                  (add_zero n) := h1
          rw [h1']
          have heq : n - 1 + 1 = n := by omega
          have hgen : ∀ (m : ℤ) (hm : m = n)
              (h1 : (n - 1) + 1 = m),
              hm.symm ▸ (γ'.comp
                (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                (add_zero n)) =
              (γ'.comp (dgShiftFromNegOneCochain (dgMappingConeObject f))
                (by omega : n + (-1) = n - 1)).comp
                (CochainComplex.mappingCone.fst
                  ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1 h1 := by
            rintro m rfl h1
            rw [CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
              (by omega : m + (-1) = m - 1) (neg_add_cancel 1) (by omega : m + (-1) + 1 = m),
              ← dgMappingCoconeFst_ofHom]
          exact hgen (n - 1 + 1) heq rfl
        · have h2 := congrArg Prod.snd ((dgMappingConeCochainAddEquiv T f (n - 1)).apply_symm_apply
            (show CochainComplex.HomComplex.Cochain T.obj K.obj (n - 1 + 1) ×
                CochainComplex.HomComplex.Cochain T.obj L.obj (n - 1) from
              (show n - 1 + 1 = n by omega |>.symm ▸
                γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                  (add_zero n),
               - (γ'.comp (dgCoconeNullhomotopyCochain f) (by omega)))))
          have h2' : ((dgMappingConeCochainAddEquiv T f (n - 1)).symm
              (show n - 1 + 1 = n by omega |>.symm ▸
                γ'.comp (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom)
                  (add_zero n),
               - (γ'.comp (dgCoconeNullhomotopyCochain f) (by omega)))).comp
                (CochainComplex.mappingCone.snd
                  ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)) (add_zero (n - 1)) =
              - (γ'.comp (dgCoconeNullhomotopyCochain f) (by omega)) := h2
          rw [h2']
          unfold dgCoconeNullhomotopyCochain
          rw [CochainComplex.HomComplex.Cochain.comp_neg, neg_neg,
            CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
              (by omega : n + (-1) = n - 1) (add_zero (-1)) (by omega : n + (-1) + 0 = n - 1)]
      have hright : Function.RightInverse invFun
          (((dgMappingCoconeHomToPathFiber T f).f n).hom) := by
        intro w
        have hfst_eq : ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
              (dgHomPostcompositionPathEndpoints T L)).f n).hom
            (((dgMappingCoconeHomToPathFiber T f).f n).hom (invFun w)) =
          ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
              (dgHomPostcompositionPathEndpoints T L)).f n).hom w := by
          have h0 : dgMappingCoconeHomToPathFiber T f ≫
              Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                (dgHomPostcompositionPathEndpoints T L) =
              dgHomZModulePostcomp T (dgMappingCoconeFst f) :=
            Limits.pullback.lift_fst _ _ _
          have h := congrArg (fun φ ↦ (φ.f n).hom (invFun w)) h0
          simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
          rw [h]
          change (invFun w).comp
              (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom) (add_zero n) = _
          dsimp only [invFun]
          have hcomp1 : (((dgMappingConeCochainAddEquiv T f (n - 1)).symm
              (show n - 1 + 1 = n by omega |>.symm ▸
                ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
               - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                  (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                    (dgHomPostcompositionPathEndpoints T L)).f n).hom w))).comp
              (dgShiftToNegOneCochain (dgMappingConeObject f)) (by omega : (n - 1) + 1 = n)).comp
              (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom) (add_zero n) =
            ((dgMappingConeCochainAddEquiv T f (n - 1)).symm
              (show n - 1 + 1 = n by omega |>.symm ▸
                ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
               - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                  (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                    (dgHomPostcompositionPathEndpoints T L)).f n).hom w))).comp
              (CochainComplex.mappingCone.fst
                ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1 (by omega : (n - 1) + 1 = n) := by
            rw [dgMappingCoconeFst_ofHom,
              ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
                (by omega : n + (-1) = n - 1) (neg_add_cancel 1) (by omega : n + (-1) + 1 = n)]
            congr 1
            erw [CochainComplex.HomComplex.Cochain.comp_assoc _
                (dgShiftToNegOneCochain (dgMappingConeObject f))
                (dgShiftFromNegOneCochain (dgMappingConeObject f))
                (by omega : (n - 1) + 1 = n)
                (add_neg_cancel 1) (by omega : (n - 1) + 1 + (-1) = n - 1),
              dgShiftToNegOneCochain_comp_from, cochain_comp_ofHom_id]
          rw [hcomp1]
          have hgen : ∀ (k m : ℤ) (hm : k + 1 = m)
              (a : CochainComplex.HomComplex.Cochain T.obj K.obj m)
              (b : CochainComplex.HomComplex.Cochain T.obj L.obj k),
              ((dgMappingConeCochainAddEquiv T f k).symm (hm.symm ▸ a, -b)).comp
                (CochainComplex.mappingCone.fst
                  ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1 hm = a := by
            rintro k _ rfl a b
            exact congrArg Prod.fst ((dgMappingConeCochainAddEquiv T f k).apply_symm_apply (a, -b))
          exact hgen (n - 1) n (by omega) _ _
        apply zModuleElementHom_injective
        apply (cochainDegree_isPullback (dgHomPostcompositionPathFiber_isPullback T f) n).hom_ext
        · rw [zModuleElementHom_comp, zModuleElementHom_comp]
          exact congrArg zModuleElementHom hfst_eq
        · apply pathObject_X_hom_ext (dgHomZModuleCochainComplex T L) n
          · simp only [zModuleElementHom_comp]
            congr 1
            have h0 : dgMappingCoconeHomToPathFiber T f ≫
                Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L) =
                dgMappingCoconeHomToPathObject T f :=
              Limits.pullback.lift_snd _ _ _
            have h := congrArg (fun φ ↦ pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                ((φ.f n).hom (invFun w))) h0
            simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
            change pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L)).f n).hom
                  (((dgMappingCoconeHomToPathFiber T f).f n).hom (invFun w))) =
              pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L)).f n).hom w)
            rw [h]
            dsimp only [dgMappingCoconeHomToPathObject]
            have hcoord := ConcreteCategory.congr_hom
              (pathObject_lift_homotopyCoordinate
                (dgHomZModulePostcomp T (dgMappingCoconeFst f) ≫ dgHomZModulePostcomp T f) 0
                (dgMappingCoconePostcompositionNullhomotopy T f) n) (invFun w)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcoord
            rw [hcoord]
            have hhom : ((dgMappingCoconePostcompositionNullhomotopy T f).hom n (n - 1)).hom (invFun w) =
                (invFun w).comp (dgCoconeNullhomotopyCochain f) (by omega) := by
              simp [dgMappingCoconePostcompositionNullhomotopy, dgHomPostcompositionHomotopyCochain,
                dite_eq_left (show n + -1 = n - 1 by omega)]
              rfl
            rw [hhom]
            dsimp only [invFun, dgCoconeNullhomotopyCochain]
            rw [CochainComplex.HomComplex.Cochain.comp_neg,
              ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
                (by omega : n + (-1) = n - 1) (add_zero (-1)) (by omega : n + (-1) + 0 = n - 1)]
            have hcancel : (((dgMappingConeCochainAddEquiv T f (n - 1)).symm
                (show n - 1 + 1 = n by omega |>.symm ▸
                  ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                    (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
                 - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                    (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                      (dgHomPostcompositionPathEndpoints T L)).f n).hom w))).comp
                (dgShiftToNegOneCochain (dgMappingConeObject f)) (by omega : (n - 1) + 1 = n)).comp
                (dgShiftFromNegOneCochain (dgMappingConeObject f)) (by omega : n + (-1) = n - 1) =
              (dgMappingConeCochainAddEquiv T f (n - 1)).symm
                (show n - 1 + 1 = n by omega |>.symm ▸
                  ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                    (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
                 - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                    (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                      (dgHomPostcompositionPathEndpoints T L)).f n).hom w)) := by
              erw [CochainComplex.HomComplex.Cochain.comp_assoc _
                  (dgShiftToNegOneCochain (dgMappingConeObject f))
                  (dgShiftFromNegOneCochain (dgMappingConeObject f))
                  (by omega : (n - 1) + 1 = n)
                  (add_neg_cancel 1) (by omega : (n - 1) + 1 + (-1) = n - 1),
                dgShiftToNegOneCochain_comp_from, cochain_comp_ofHom_id]
            rw [hcancel]
            have heq : n - 1 + 1 = n := by omega
            have h2 := congrArg Prod.snd ((dgMappingConeCochainAddEquiv T f (n - 1)).apply_symm_apply
              (heq.symm ▸ ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
               - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                  (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                    (dgHomPostcompositionPathEndpoints T L)).f n).hom w)))
            have h2' : ((dgMappingConeCochainAddEquiv T f (n - 1)).symm
                (heq.symm ▸ ((Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L)).f n).hom w,
                 - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                    (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                      (dgHomPostcompositionPathEndpoints T L)).f n).hom w))).comp
                  (CochainComplex.mappingCone.snd
                    ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)) (add_zero (n - 1)) =
                - pathObjectHomotopyCoordinate (dgHomZModuleCochainComplex T L) n
                    (((Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                      (dgHomPostcompositionPathEndpoints T L)).f n).hom w) := h2
            rw [h2', neg_neg]
          · have hcond_fst : Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L) ≫ dgHomZModulePostcomp T f =
                Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L) ≫
                    HomologicalComplex.pathObject.π₀ (dgHomZModuleCochainComplex T L) := by
              have hc := congrArg (· ≫ Limits.prod.fst)
                (Limits.pullback.condition (f := dgHomPostcompositionZeroEndpoints T f)
                  (g := dgHomPostcompositionPathEndpoints T L))
              simpa only [Category.assoc, dgHomPostcompositionZeroEndpoints,
                dgHomPostcompositionPathEndpoints, Limits.prod.lift_fst] using hc
            have hcond1 := congrArg (fun φ ↦ (φ.f n).hom
                (((dgMappingCoconeHomToPathFiber T f).f n).hom (invFun w))) hcond_fst
            have hcond2 := congrArg (fun φ ↦ (φ.f n).hom w) hcond_fst
            simp only [zModuleElementHom_comp]
            congr 1
            simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hcond1 hcond2
            rw [hfst_eq] at hcond1
            exact hcond1.symm.trans hcond2
          · have hcond_snd : (0 : dgHomPostcompositionPathFiber T f ⟶
                  dgHomZModuleCochainComplex T L) =
                Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
                  (dgHomPostcompositionPathEndpoints T L) ≫
                    HomologicalComplex.pathObject.π₁ (dgHomZModuleCochainComplex T L) := by
              have hc := congrArg (· ≫ Limits.prod.snd)
                (Limits.pullback.condition (f := dgHomPostcompositionZeroEndpoints T f)
                  (g := dgHomPostcompositionPathEndpoints T L))
              simpa only [Category.assoc, dgHomPostcompositionZeroEndpoints,
                dgHomPostcompositionPathEndpoints, Limits.prod.lift_snd, Limits.comp_zero] using hc
            have hcond1 := congrArg (fun φ ↦ (φ.f n).hom
                (((dgMappingCoconeHomToPathFiber T f).f n).hom (invFun w))) hcond_snd
            have hcond2 := congrArg (fun φ ↦ (φ.f n).hom w) hcond_snd
            simp only [zModuleElementHom_comp]
            congr 1
            simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
              ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply] at hcond1 hcond2
            exact hcond1.symm.trans hcond2
      exact ⟨hleft.injective, hright.surjective⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  exact asIso (dgMappingCoconeHomToPathFiber T f)

/-- Enriched-Hom path-fiber isomorphism for `dgMappingCoconeObject` in `DirectDGSimplicialCategory`. -/
def directDGMappingCoconePathFiberEnrichedHomIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgMappingCoconeObject f)) ≅
      dgNonpositiveDoldKanSSetFunctor.obj (dgHomPostcompositionPathFiber T f) :=
  dgNonpositiveDoldKanSSetFunctor.mapIso (dgMappingCoconeHomPathFiberIso T f)

def directDGMappingCoconePathFiberFst
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgMappingCoconeObject f)) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj (dgHomZModuleCochainComplex T K) :=
  (directDGMappingCoconePathFiberEnrichedHomIso T f).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (dgHomPostcompositionZeroEndpoints T f)
        (dgHomPostcompositionPathEndpoints T L))

def directDGMappingCoconePathFiberSnd
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgMappingCoconeObject f)) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj (dgHomPostcompositionPathObject T L) :=
  (directDGMappingCoconePathFiberEnrichedHomIso T f).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (dgHomPostcompositionZeroEndpoints T f)
        (dgHomPostcompositionPathEndpoints T L))

/-- **Enriched-Hom pullback universal property for `dgMappingCoconeObject`** in
`DirectDGSimplicialCategory`. -/
theorem directDGMappingCoconeEnrichedHom_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (directDGMappingCoconePathFiberFst T f)
      (directDGMappingCoconePathFiberSnd T f)
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionZeroEndpoints T f))
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T L)) := by
  apply (dgNonpositiveDoldKanSSet_map_isPullback
    (dgHomPostcompositionPathFiber_isPullback T f)).of_iso'
    (directDGMappingCoconePathFiberEnrichedHomIso T f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

/-- Universe-lifted enriched-Hom path-fiber isomorphism for `dgMappingCoconeObject`. -/
def directDGULiftMappingCoconePathFiberEnrichedHomIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (directDGULiftObject T ⟶[SSet.{1}] directDGULiftObject (dgMappingCoconeObject f)) ≅
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgHomPostcompositionPathFiber T f) :=
  SSet.uliftFunctor.{1, 0}.mapIso (directDGMappingCoconePathFiberEnrichedHomIso T f)

theorem directDGULiftMappingCoconeEnrichedHom_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (SSet.uliftFunctor.{1, 0}.map (directDGMappingCoconePathFiberFst T f))
      (SSet.uliftFunctor.{1, 0}.map (directDGMappingCoconePathFiberSnd T f))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionZeroEndpoints T f))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T L)) :=
  ssetUlift_map_isPullback (directDGMappingCoconeEnrichedHom_isPullback T f)

/-- **Simultaneous fiber/cofiber representation in `DirectDGSimplicialCategory`**:
for every `f : K ⟶ L` and test object `T`, the single object `Cone(f)[-1]` satisfies BOTH
the covariant (maps-in) path-fiber pullback for `f_*` and the contravariant (maps-out)
shifted path-fiber pullback for `f^*`. -/
theorem directDGMappingCocone_simultaneousFiberCofiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (directDGMappingCoconePathFiberFst T f)
      (directDGMappingCoconePathFiberSnd T f)
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionZeroEndpoints T f))
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T L)) ∧
    IsPullback
      ((directDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T).hom ≫
        directDGMappingConePathFiberFst (dgEnrichedShiftObject T 1) f)
      ((directDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T).hom ≫
        directDGMappingConePathFiberSnd (dgEnrichedShiftObject T 1) f)
      (dgNonpositiveDoldKanSSetFunctor.map
        (dgHomPrecompositionZeroEndpoints (dgEnrichedShiftObject T 1) f))
      (dgNonpositiveDoldKanSSetFunctor.map
        (dgHomPrecompositionPathEndpoints (dgEnrichedShiftObject T 1) K)) := by
  refine ⟨directDGMappingCoconeEnrichedHom_isPullback T f, ?_⟩
  apply (directDGMappingConeEnrichedHom_isPullback (dgEnrichedShiftObject T 1) f).of_iso'
    (directDGShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

/-- General additive `ModuleCat.{0} ℤ` cochain path-pullback bridge: the path fiber of `φ - ψ`
is canonically isomorphic to the path pullback of `(φ, ψ)`. -/
def dgCochainPathFiberSubIsoPathPullback
    {A B : CochainComplex (ModuleCat.{0} ℤ) ℤ}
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

/-- Contravariant biproduct splitting of `dgHomZModuleCochainComplex`. -/
def dgHomZModuleBiprodPrecompositionIso (Y Z T : ComplexCategory) :
    dgHomZModuleCochainComplex (Limits.biprod Y Z) T ≅
      dgHomZModuleCochainComplex Y T ⨯ dgHomZModuleCochainComplex Z T where
  hom :=
    Limits.prod.lift
      (dgHomZModulePrecomposition T (Limits.biprod.inl : Y ⟶ Limits.biprod Y Z))
      (dgHomZModulePrecomposition T (Limits.biprod.inr : Z ⟶ Limits.biprod Y Z))
  inv :=
    Limits.prod.fst ≫ dgHomZModulePrecomposition T (Limits.biprod.fst : Limits.biprod Y Z ⟶ Y) +
      Limits.prod.snd ≫ dgHomZModulePrecomposition T (Limits.biprod.snd : Limits.biprod Y Z ⟶ Z)
  hom_inv_id := by
    rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      dgHomZModulePrecomposition_comp T Limits.biprod.fst Limits.biprod.inl,
      dgHomZModulePrecomposition_comp T Limits.biprod.snd Limits.biprod.inr,
      ← dgHomZModulePrecomposition_add, Limits.biprod.total, dgHomZModulePrecomposition_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_fst,
        dgHomZModulePrecomposition_comp T Limits.biprod.inl Limits.biprod.fst,
        dgHomZModulePrecomposition_comp T Limits.biprod.inl Limits.biprod.snd,
        Limits.biprod.inl_fst, Limits.biprod.inl_snd,
        dgHomZModulePrecomposition_id, dgHomZModulePrecomposition_zero,
        Category.comp_id, Limits.comp_zero, add_zero, Category.id_comp]
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_snd,
        dgHomZModulePrecomposition_comp T Limits.biprod.inr Limits.biprod.fst,
        dgHomZModulePrecomposition_comp T Limits.biprod.inr Limits.biprod.snd,
        Limits.biprod.inr_fst, Limits.biprod.inr_snd,
        dgHomZModulePrecomposition_id, dgHomZModulePrecomposition_zero,
        Category.comp_id, Limits.comp_zero, zero_add, Category.id_comp]

/-- Covariant biproduct splitting of `dgHomZModuleCochainComplex`. -/
def dgHomZModuleBiprodPostcompositionIso (T X Y : ComplexCategory) :
    dgHomZModuleCochainComplex T (Limits.biprod X Y) ≅
      dgHomZModuleCochainComplex T X ⨯ dgHomZModuleCochainComplex T Y where
  hom :=
    Limits.prod.lift
      (dgHomZModulePostcomp T (Limits.biprod.fst : Limits.biprod X Y ⟶ X))
      (dgHomZModulePostcomp T (Limits.biprod.snd : Limits.biprod X Y ⟶ Y))
  inv :=
    Limits.prod.fst ≫ dgHomZModulePostcomp T (Limits.biprod.inl : X ⟶ Limits.biprod X Y) +
      Limits.prod.snd ≫ dgHomZModulePostcomp T (Limits.biprod.inr : Y ⟶ Limits.biprod X Y)
  hom_inv_id := by
    rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst,
      ← Category.assoc, Limits.prod.lift_snd,
      ← dgHomZModulePostcomp_comp, ← dgHomZModulePostcomp_comp,
      ← dgHomZModulePostcomp_add, Limits.biprod.total, dgHomZModulePostcomp_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_fst,
        ← dgHomZModulePostcomp_comp,
        Limits.biprod.inl_fst, Limits.biprod.inr_fst,
        dgHomZModulePostcomp_id, dgHomZModulePostcomp_zero,
        Category.comp_id, Limits.comp_zero, add_zero, Category.id_comp]
    · simp only [Preadditive.add_comp, Category.assoc, Limits.prod.lift_snd,
        ← dgHomZModulePostcomp_comp,
        Limits.biprod.inl_snd, Limits.biprod.inr_snd,
        dgHomZModulePostcomp_id, dgHomZModulePostcomp_zero,
        Category.comp_id, Limits.comp_zero, zero_add, Category.id_comp]

/-! #### General span pushout enriched-Hom universal property -/

def dgSpanPrecompositionEndpoints (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (dgHomZModuleCochainComplex Y T ⨯ dgHomZModuleCochainComplex Z T) ⟶
      (dgHomZModuleCochainComplex X T ⨯ dgHomZModuleCochainComplex X T) :=
  Limits.prod.lift
    (Limits.prod.fst ≫ dgHomZModulePrecomposition T f)
    (Limits.prod.snd ≫ dgHomZModulePrecomposition T g)

abbrev dgSpanPrecompositionPathPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Limits.pullback (dgSpanPrecompositionEndpoints T f g)
    (dgHomPrecompositionPathEndpoints T X)

theorem dgSpanPrecompositionPathPullback_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (Limits.pullback.fst (dgSpanPrecompositionEndpoints T f g)
        (dgHomPrecompositionPathEndpoints T X))
      (Limits.pullback.snd (dgSpanPrecompositionEndpoints T f g)
        (dgHomPrecompositionPathEndpoints T X))
      (dgSpanPrecompositionEndpoints T f g)
      (dgHomPrecompositionPathEndpoints T X) :=
  IsPullback.of_hasPullback _ _

def dgSpanPushoutPathPullbackIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    dgHomZModuleCochainComplex (dgSpanPushoutObject f g) T ≅
      dgSpanPrecompositionPathPullback T f g := by
  let φ : (dgHomZModuleCochainComplex Y T ⨯ dgHomZModuleCochainComplex Z T) ⟶
      dgHomZModuleCochainComplex X T :=
    Limits.prod.fst ≫ dgHomZModulePrecomposition T f
  let ψ : (dgHomZModuleCochainComplex Y T ⨯ dgHomZModuleCochainComplex Z T) ⟶
      dgHomZModuleCochainComplex X T :=
    Limits.prod.snd ≫ dgHomZModulePrecomposition T g
  have hsub : (dgHomZModuleBiprodPrecompositionIso Y Z T).inv ≫
      dgHomZModulePrecomposition T (dgSpanPushoutMorphism f g) = φ - ψ := by
    dsimp only [dgHomZModuleBiprodPrecompositionIso, φ, ψ, dgSpanPushoutMorphism]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      dgHomZModulePrecomposition_comp T (Limits.biprod.lift f (-g)) Limits.biprod.fst,
      dgHomZModulePrecomposition_comp T (Limits.biprod.lift f (-g)) Limits.biprod.snd,
      Limits.biprod.lift_fst, Limits.biprod.lift_snd,
      dgHomZModulePrecomposition_neg, Preadditive.comp_neg, sub_eq_add_neg]
  have hleft : dgHomPrecompositionZeroEndpoints T (dgSpanPushoutMorphism f g) =
      (dgHomZModuleBiprodPrecompositionIso Y Z T).hom ≫ Limits.prod.lift (φ - ψ) 0 := by
    rw [← Iso.inv_comp_eq]
    apply Limits.prod.hom_ext
    · simp [dgHomPrecompositionZeroEndpoints, hsub]
    · simp [dgHomPrecompositionZeroEndpoints]
  let e1 : dgHomPrecompositionPathFiber T (dgSpanPushoutMorphism f g) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0) (dgHomPrecompositionPathEndpoints T X) :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst _ _ ≫ (dgHomZModuleBiprodPrecompositionIso Y Z T).hom)
        (Limits.pullback.snd _ _)
        (by rw [Category.assoc, ← hleft]; exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst _ _ ≫ (dgHomZModuleBiprodPrecompositionIso Y Z T).inv)
        (Limits.pullback.snd _ _)
        (by
          rw [Category.assoc, hleft, Iso.inv_hom_id_assoc]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;> simp }
  exact dgMappingConeHomPathFiberIso T (dgSpanPushoutMorphism f g) ≪≫
    e1 ≪≫ dgCochainPathFiberSubIsoPathPullback φ ψ

def directDGSpanPushoutPathPullbackEnrichedHomIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (directDGObject (dgSpanPushoutObject f g) ⟶[SSet.{0}] directDGObject T) ≅
      dgNonpositiveDoldKanSSetFunctor.obj (dgSpanPrecompositionPathPullback T f g) :=
  dgNonpositiveDoldKanSSetFunctor.mapIso (dgSpanPushoutPathPullbackIso T f g)

def directDGSpanPushoutPathPullbackFst (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (directDGObject (dgSpanPushoutObject f g) ⟶[SSet.{0}] directDGObject T) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj
        (dgHomZModuleCochainComplex Y T ⨯ dgHomZModuleCochainComplex Z T) :=
  (directDGSpanPushoutPathPullbackEnrichedHomIso T f g).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (dgSpanPrecompositionEndpoints T f g)
        (dgHomPrecompositionPathEndpoints T X))

def directDGSpanPushoutPathPullbackSnd (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (directDGObject (dgSpanPushoutObject f g) ⟶[SSet.{0}] directDGObject T) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj (dgHomPrecompositionPathObject T X) :=
  (directDGSpanPushoutPathPullbackEnrichedHomIso T f g).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (dgSpanPrecompositionEndpoints T f g)
        (dgHomPrecompositionPathEndpoints T X))

/-- **Enriched-Hom pullback universal property for `dgSpanPushoutObject`** in
`DirectDGSimplicialCategory`. -/
theorem directDGSpanPushoutEnrichedHom_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (directDGSpanPushoutPathPullbackFst T f g)
      (directDGSpanPushoutPathPullbackSnd T f g)
      (dgNonpositiveDoldKanSSetFunctor.map (dgSpanPrecompositionEndpoints T f g))
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPrecompositionPathEndpoints T X)) := by
  apply (dgNonpositiveDoldKanSSet_map_isPullback
    (dgSpanPrecompositionPathPullback_isPullback T f g)).of_iso'
    (directDGSpanPushoutPathPullbackEnrichedHomIso T f g)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

def directDGULiftSpanPushoutPathPullbackEnrichedHomIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (directDGULiftObject (dgSpanPushoutObject f g) ⟶[SSet.{1}] directDGULiftObject T) ≅
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgSpanPrecompositionPathPullback T f g) :=
  SSet.uliftFunctor.{1, 0}.mapIso (directDGSpanPushoutPathPullbackEnrichedHomIso T f g)

theorem directDGULiftSpanPushoutEnrichedHom_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPullback
      (SSet.uliftFunctor.{1, 0}.map (directDGSpanPushoutPathPullbackFst T f g))
      (SSet.uliftFunctor.{1, 0}.map (directDGSpanPushoutPathPullbackSnd T f g))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgSpanPrecompositionEndpoints T f g))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPrecompositionPathEndpoints T X)) :=
  ssetUlift_map_isPullback (directDGSpanPushoutEnrichedHom_isPullback T f g)

/-! #### General cospan pullback enriched-Hom universal property -/

def dgCospanPostcompositionEndpoints (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (dgHomZModuleCochainComplex T X ⨯ dgHomZModuleCochainComplex T Y) ⟶
      (dgHomZModuleCochainComplex T Z ⨯ dgHomZModuleCochainComplex T Z) :=
  Limits.prod.lift
    (Limits.prod.fst ≫ dgHomZModulePostcomp T f)
    (Limits.prod.snd ≫ dgHomZModulePostcomp T g)

abbrev dgCospanPostcompositionPathPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Limits.pullback (dgCospanPostcompositionEndpoints T f g)
    (dgHomPostcompositionPathEndpoints T Z)

theorem dgCospanPostcompositionPathPullback_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (Limits.pullback.fst (dgCospanPostcompositionEndpoints T f g)
        (dgHomPostcompositionPathEndpoints T Z))
      (Limits.pullback.snd (dgCospanPostcompositionEndpoints T f g)
        (dgHomPostcompositionPathEndpoints T Z))
      (dgCospanPostcompositionEndpoints T f g)
      (dgHomPostcompositionPathEndpoints T Z) :=
  IsPullback.of_hasPullback _ _

def dgCospanPullbackPathPullbackIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgHomZModuleCochainComplex T (dgCospanPullbackObject f g) ≅
      dgCospanPostcompositionPathPullback T f g := by
  let φ : (dgHomZModuleCochainComplex T X ⨯ dgHomZModuleCochainComplex T Y) ⟶
      dgHomZModuleCochainComplex T Z :=
    Limits.prod.fst ≫ dgHomZModulePostcomp T f
  let ψ : (dgHomZModuleCochainComplex T X ⨯ dgHomZModuleCochainComplex T Y) ⟶
      dgHomZModuleCochainComplex T Z :=
    Limits.prod.snd ≫ dgHomZModulePostcomp T g
  have hsub : (dgHomZModuleBiprodPostcompositionIso T X Y).inv ≫
      dgHomZModulePostcomp T (dgCospanPullbackMorphism f g) = φ - ψ := by
    dsimp only [dgHomZModuleBiprodPostcompositionIso, φ, ψ, dgCospanPullbackMorphism]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      ← dgHomZModulePostcomp_comp, ← dgHomZModulePostcomp_comp,
      Limits.biprod.inl_desc, Limits.biprod.inr_desc,
      dgHomZModulePostcomp_neg, Preadditive.comp_neg, sub_eq_add_neg]
  have hleft : dgHomPostcompositionZeroEndpoints T (dgCospanPullbackMorphism f g) =
      (dgHomZModuleBiprodPostcompositionIso T X Y).hom ≫ Limits.prod.lift (φ - ψ) 0 := by
    rw [← Iso.inv_comp_eq]
    apply Limits.prod.hom_ext
    · simp [dgHomPostcompositionZeroEndpoints, hsub]
    · simp [dgHomPostcompositionZeroEndpoints]
  let e1 : dgHomPostcompositionPathFiber T (dgCospanPullbackMorphism f g) ≅
      Limits.pullback (Limits.prod.lift (φ - ψ) 0) (dgHomPostcompositionPathEndpoints T Z) :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst _ _ ≫ (dgHomZModuleBiprodPostcompositionIso T X Y).hom)
        (Limits.pullback.snd _ _)
        (by rw [Category.assoc, ← hleft]; exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst _ _ ≫ (dgHomZModuleBiprodPostcompositionIso T X Y).inv)
        (Limits.pullback.snd _ _)
        (by
          rw [Category.assoc, hleft, Iso.inv_hom_id_assoc]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;> simp }
  exact dgMappingCoconeHomPathFiberIso T (dgCospanPullbackMorphism f g) ≪≫
    e1 ≪≫ dgCochainPathFiberSubIsoPathPullback φ ψ

def directDGCospanPullbackPathPullbackEnrichedHomIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgCospanPullbackObject f g)) ≅
      dgNonpositiveDoldKanSSetFunctor.obj (dgCospanPostcompositionPathPullback T f g) :=
  dgNonpositiveDoldKanSSetFunctor.mapIso (dgCospanPullbackPathPullbackIso T f g)

def directDGCospanPullbackPathPullbackFst (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgCospanPullbackObject f g)) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj
        (dgHomZModuleCochainComplex T X ⨯ dgHomZModuleCochainComplex T Y) :=
  (directDGCospanPullbackPathPullbackEnrichedHomIso T f g).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (dgCospanPostcompositionEndpoints T f g)
        (dgHomPostcompositionPathEndpoints T Z))

def directDGCospanPullbackPathPullbackSnd (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (directDGObject T ⟶[SSet.{0}] directDGObject (dgCospanPullbackObject f g)) ⟶
      dgNonpositiveDoldKanSSetFunctor.obj (dgHomPostcompositionPathObject T Z) :=
  (directDGCospanPullbackPathPullbackEnrichedHomIso T f g).hom ≫
    dgNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (dgCospanPostcompositionEndpoints T f g)
        (dgHomPostcompositionPathEndpoints T Z))

/-- **Enriched-Hom pullback universal property for `dgCospanPullbackObject`** in
`DirectDGSimplicialCategory`. -/
theorem directDGCospanPullbackEnrichedHom_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (directDGCospanPullbackPathPullbackFst T f g)
      (directDGCospanPullbackPathPullbackSnd T f g)
      (dgNonpositiveDoldKanSSetFunctor.map (dgCospanPostcompositionEndpoints T f g))
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T Z)) := by
  apply (dgNonpositiveDoldKanSSet_map_isPullback
    (dgCospanPostcompositionPathPullback_isPullback T f g)).of_iso'
    (directDGCospanPullbackPathPullbackEnrichedHomIso T f g)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

def directDGULiftCospanPullbackPathPullbackEnrichedHomIso (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (directDGULiftObject T ⟶[SSet.{1}] directDGULiftObject (dgCospanPullbackObject f g)) ≅
      dgULiftNonpositiveDoldKanSSetFunctor.obj (dgCospanPostcompositionPathPullback T f g) :=
  SSet.uliftFunctor.{1, 0}.mapIso (directDGCospanPullbackPathPullbackEnrichedHomIso T f g)

theorem directDGULiftCospanPullbackEnrichedHom_isPullback (T : ComplexCategory)
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (SSet.uliftFunctor.{1, 0}.map (directDGCospanPullbackPathPullbackFst T f g))
      (SSet.uliftFunctor.{1, 0}.map (directDGCospanPullbackPathPullbackSnd T f g))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgCospanPostcompositionEndpoints T f g))
      (dgULiftNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T Z)) :=
  ssetUlift_map_isPullback (directDGCospanPullbackEnrichedHom_isPullback T f g)

/-- **Simultaneous pullback/pushout enriched-Hom universal property for general cospan pullbacks**
in `DirectDGSimplicialCategory`. -/
theorem directDGCospanPullback_simultaneousEnrichedUniversal
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (directDGCospanPullbackPathPullbackFst T f g)
      (directDGCospanPullbackPathPullbackSnd T f g)
      (dgNonpositiveDoldKanSSetFunctor.map (dgCospanPostcompositionEndpoints T f g))
      (dgNonpositiveDoldKanSSetFunctor.map (dgHomPostcompositionPathEndpoints T Z)) ∧
    IsPullback
      ((directDGShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T).hom ≫
        directDGMappingConePathFiberFst
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))
      ((directDGShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T).hom ≫
        directDGMappingConePathFiberSnd
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))
      (dgNonpositiveDoldKanSSetFunctor.map
        (dgHomPrecompositionZeroEndpoints
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g)))
      (dgNonpositiveDoldKanSSetFunctor.map
        (dgHomPrecompositionPathEndpoints
          (dgEnrichedShiftObject T 1) (Limits.biprod X Y))) :=
  ⟨directDGCospanPullbackEnrichedHom_isPullback T f g,
   (directDGMappingCocone_simultaneousFiberCofiber T (dgCospanPullbackMorphism f g)).2⟩

end DirectDGCoconeAndSquareUniversal

/-! ### Part 3: Explicit chain homotopy equivalences `Cone(CoconeFst f) ≃ L` and
`SpanPushout(CospanPullback(f, g)) ≃ Z` -/

section DirectDGConeCoconeEquivalence

local instance complexCategory_hasBinaryBiproducts_directEquiv :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

set_option maxHeartbeats 400000 in
/-- **Explicit chain homotopy equivalence `Cone(CoconeFst f) ≃ L`** for every morphism
`f : K ⟶ L` in `ComplexCategory`, witnessed by strict chain maps and an explicit degree `-1`
cochain homotopy. -/
def dgMappingCone_coconeFst_homotopyEquiv {K L : ComplexCategory} (f : K ⟶ L) :
    HomotopyEquiv (dgMappingConeObject (dgMappingCoconeFst f)).obj L.obj := by
  let g := dgMappingCoconeFst f
  let f' := (boundedCochainComplex MetrizableLCA.{0}).ι.map f
  let g' := (boundedCochainComplex MetrizableLCA.{0}).ι.map g
  let c : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj L.obj 0 :=
    CochainComplex.mappingCone.descCochain g' (dgCoconeNullhomotopyCochain f)
      (CochainComplex.HomComplex.Cochain.ofHom f') (neg_add_cancel 1)
  have hc_δ : CochainComplex.HomComplex.δ 0 1 c = 0 := by
    rw [CochainComplex.mappingCone.ext_cochain_from_iff g' 0 1 (zero_add 1)]
    constructor
    · have hδ := CochainComplex.HomComplex.δ_comp
        (CochainComplex.mappingCone.inl g') c (add_zero (-1)) 0 1 0
        (by omega) (by omega) (by omega)
      rw [CochainComplex.mappingCone.inl_descCochain,
        dgCoconeNullhomotopyCochain_delta,
        CochainComplex.mappingCone.δ_inl,
        show (0 : ℤ).negOnePow = 1 by decide, one_smul] at hδ
      have hcomp : (CochainComplex.HomComplex.Cochain.ofHom
            (g' ≫ CochainComplex.mappingCone.inr g')).comp c (zero_add 0) =
          CochainComplex.HomComplex.Cochain.ofHom (g ≫ f).hom := by
        rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
          CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0),
          CochainComplex.mappingCone.inr_descCochain,
          ← CochainComplex.HomComplex.Cochain.ofHom_comp]
        rfl
      rw [hcomp] at hδ
      rw [CochainComplex.HomComplex.Cochain.comp_zero]
      exact (eq_sub_of_add_eq hδ.symm).trans (sub_self _)
    · have hδ := CochainComplex.HomComplex.δ_comp
        (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr g')) c
        (zero_add 0) 1 1 1 (zero_add 1) (zero_add 1) (zero_add 1)
      rw [CochainComplex.mappingCone.inr_descCochain,
        CochainComplex.HomComplex.δ_ofHom, CochainComplex.HomComplex.δ_ofHom,
        CochainComplex.HomComplex.Cochain.zero_comp, smul_zero, add_zero] at hδ
      rw [CochainComplex.HomComplex.Cochain.comp_zero]
      exact hδ.symm
  let cZ : CochainComplex.HomComplex.Cocycle (dgMappingConeObject g).obj L.obj 0 :=
    CochainComplex.HomComplex.Cocycle.mk c 1 (zero_add 1) hc_δ
  let φ : (dgMappingConeObject g).obj ⟶ L.obj :=
    CochainComplex.HomComplex.Cocycle.homOf cZ
  have hφ_ofHom : CochainComplex.HomComplex.Cochain.ofHom φ = c := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    rw [add_zero] at hpq
    subst hpq
    rfl
  let d : CochainComplex.HomComplex.Cochain L.obj (dgMappingConeObject g).obj 0 :=
    -(((CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')).comp
        (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)).comp
      (CochainComplex.mappingCone.inl g') (add_neg_cancel 1))
  have hd_δ : CochainComplex.HomComplex.δ 0 1 d = 0 := by
    dsimp only [d]
    rw [CochainComplex.HomComplex.δ_neg]
    rw [CochainComplex.HomComplex.δ_comp
      ((CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')).comp
        (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1))
      (CochainComplex.mappingCone.inl g') (add_neg_cancel 1) 2 0 1
      (by omega) (by omega) (by omega)]
    have hδ1 : CochainComplex.HomComplex.δ 1 2
        ((CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')).comp
          (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)) = 0 := by
      rw [CochainComplex.HomComplex.δ_comp
        (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f'))
        (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1) 1 2 2
        (by omega) (by omega) (by omega),
        CochainComplex.HomComplex.δ_ofHom, dgShiftToNegOneCochain_delta,
        CochainComplex.HomComplex.Cochain.zero_comp, CochainComplex.HomComplex.Cochain.comp_zero,
        smul_zero, add_zero]
    rw [hδ1, CochainComplex.HomComplex.Cochain.zero_comp, smul_zero, add_zero]
    rw [CochainComplex.mappingCone.δ_inl,
      CochainComplex.HomComplex.Cochain.ofHom_comp,
      ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
      CochainComplex.HomComplex.Cochain.comp_assoc _ (dgShiftToNegOneCochain _)
        (CochainComplex.HomComplex.Cochain.ofHom g') (zero_add 1) (add_zero 1) (by omega)]
    have hkill : (dgShiftToNegOneCochain (dgMappingConeObject f)).comp
        (CochainComplex.HomComplex.Cochain.ofHom g') (add_zero 1) =
        (CochainComplex.mappingCone.fst f').1 := by
      change (dgShiftToNegOneCochain (dgMappingConeObject f)).comp
        (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom) (add_zero 1) = _
      rw [dgMappingCoconeFst_ofHom,
        ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
          (add_neg_cancel 1) (neg_add_cancel 1) (by omega),
        dgShiftToNegOneCochain_comp_from]
      erw [cochain_ofHom_id_comp]
    rw [hkill, CochainComplex.mappingCone.inr_fst,
      CochainComplex.HomComplex.Cochain.zero_comp, neg_zero]
  let dZ : CochainComplex.HomComplex.Cocycle L.obj (dgMappingConeObject g).obj 0 :=
    CochainComplex.HomComplex.Cocycle.mk d 1 (zero_add 1) hd_δ
  let ψ : L.obj ⟶ (dgMappingConeObject g).obj :=
    CochainComplex.HomComplex.Cocycle.homOf dZ
  have hψ_ofHom : CochainComplex.HomComplex.Cochain.ofHom ψ = d := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    rw [add_zero] at hpq
    subst hpq
    rfl
  have hψφ : ψ ≫ φ = 𝟙 L.obj := by
    apply CochainComplex.HomComplex.Cochain.ofHom_injective
    rw [CochainComplex.HomComplex.Cochain.ofHom_comp, hψ_ofHom, hφ_ofHom]
    dsimp only [d]
    rw [CochainComplex.HomComplex.Cochain.neg_comp,
      CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_neg_cancel 1) (add_zero (-1)) (by omega),
      CochainComplex.mappingCone.inl_descCochain]
    unfold dgCoconeNullhomotopyCochain
    rw [CochainComplex.HomComplex.Cochain.comp_neg, neg_neg,
      ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_neg_cancel 1) (add_zero (-1)) (by omega)]
    have hmid : ((CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')).comp
          (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)).comp
          (dgShiftFromNegOneCochain (dgMappingConeObject f)) (add_neg_cancel 1) =
        CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f') := by
      erw [CochainComplex.HomComplex.Cochain.comp_assoc _ (dgShiftToNegOneCochain _)
          (dgShiftFromNegOneCochain _) (zero_add 1) (add_neg_cancel 1) (by omega),
        dgShiftToNegOneCochain_comp_from, cochain_comp_ofHom_id]
    rw [hmid]
    exact CochainComplex.mappingCone.inr_snd f'
  let u : CochainComplex.HomComplex.Cochain K.obj (dgMappingCoconeObject f).obj 0 :=
    (CochainComplex.mappingCone.inl f').comp
      (dgShiftToNegOneCochain (dgMappingConeObject f)) (neg_add_cancel 1)
  have hδu : CochainComplex.HomComplex.δ 0 1 u =
      -((CochainComplex.HomComplex.Cochain.ofHom (f' ≫ CochainComplex.mappingCone.inr f')).comp
        (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)) := by
    dsimp only [u]
    rw [CochainComplex.HomComplex.δ_comp (CochainComplex.mappingCone.inl f')
      (dgShiftToNegOneCochain (dgMappingConeObject f)) (neg_add_cancel 1) 0 2 1
      (by omega) (by omega) (by omega),
      dgShiftToNegOneCochain_delta, CochainComplex.HomComplex.Cochain.comp_zero, zero_add,
      CochainComplex.mappingCone.δ_inl, show (1 : ℤ).negOnePow = (-1 : ℤˣ) by decide,
      Units.neg_smul, one_smul]
  let v : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingCoconeObject f).obj 0 :=
    (CochainComplex.mappingCone.snd g').comp u (add_zero 0)
  let H : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj (-1) :=
    -(v.comp (CochainComplex.mappingCone.inl g') (zero_add (-1)))
  have hδH : CochainComplex.HomComplex.δ (-1) 0 H =
      CochainComplex.HomComplex.Cochain.ofHom (φ ≫ ψ) -
        CochainComplex.HomComplex.Cochain.ofHom (𝟙 (dgMappingConeObject g).obj) := by
    dsimp only [H]
    rw [CochainComplex.HomComplex.δ_neg]
    rw [CochainComplex.HomComplex.δ_comp v (CochainComplex.mappingCone.inl g')
      (zero_add (-1)) 1 0 0 (by omega) (by omega) (by omega),
      show (-1 : ℤ).negOnePow = (-1 : ℤˣ) by decide, Units.neg_smul, one_smul]
    have hδv : CochainComplex.HomComplex.δ 0 1 v =
        -((CochainComplex.mappingCone.fst g').1.comp
            ((CochainComplex.HomComplex.Cochain.ofHom g').comp u (zero_add 0)) (add_zero 1)) -
          (CochainComplex.mappingCone.snd g').comp
            ((CochainComplex.HomComplex.Cochain.ofHom (f' ≫ CochainComplex.mappingCone.inr f')).comp
              (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)) (zero_add 1) := by
      dsimp only [v]
      rw [CochainComplex.HomComplex.δ_comp (CochainComplex.mappingCone.snd g') u
        (add_zero 0) 1 1 1 (zero_add 1) (zero_add 1) (zero_add 1),
        show (0 : ℤ).negOnePow = 1 by decide, one_smul,
        CochainComplex.mappingCone.δ_snd, hδu,
        CochainComplex.HomComplex.Cochain.neg_comp,
        CochainComplex.HomComplex.Cochain.comp_neg,
        CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1),
        sub_eq_add_neg]
      abel
    rw [hδv, CochainComplex.HomComplex.Cochain.sub_comp,
      CochainComplex.HomComplex.Cochain.neg_comp, neg_sub,
      CochainComplex.mappingCone.δ_inl]
    have hterm3 : v.comp (CochainComplex.HomComplex.Cochain.ofHom
          (g' ≫ CochainComplex.mappingCone.inr g')) (add_zero 0) =
        (CochainComplex.mappingCone.snd g').comp
          (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr g')) (add_zero 0) := by
      dsimp only [v, u]
      rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
        ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (add_zero 0),
        CochainComplex.HomComplex.Cochain.comp_assoc _ _ (CochainComplex.HomComplex.Cochain.ofHom g')
          (add_zero 0) (add_zero 0) (add_zero 0),
        CochainComplex.HomComplex.Cochain.comp_assoc _ (dgShiftToNegOneCochain _)
          (CochainComplex.HomComplex.Cochain.ofHom g') (neg_add_cancel 1) (add_zero 1) (add_zero 0)]
      have hkill : (dgShiftToNegOneCochain (dgMappingConeObject f)).comp
          (CochainComplex.HomComplex.Cochain.ofHom g') (add_zero 1) =
          (CochainComplex.mappingCone.fst f').1 := by
        change (dgShiftToNegOneCochain (dgMappingConeObject f)).comp
          (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom) (add_zero 1) = _
        rw [dgMappingCoconeFst_ofHom,
          ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
            (add_neg_cancel 1) (neg_add_cancel 1) (by omega),
          dgShiftToNegOneCochain_comp_from]
        erw [cochain_ofHom_id_comp]
      rw [hkill, CochainComplex.mappingCone.inl_fst]
      erw [cochain_comp_ofHom_id]
    have hterm2 : ((CochainComplex.mappingCone.snd g').comp
          ((CochainComplex.HomComplex.Cochain.ofHom (f' ≫ CochainComplex.mappingCone.inr f')).comp
            (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)) (zero_add 1)).comp
          (CochainComplex.mappingCone.inl g') (add_neg_cancel 1) =
        -((CochainComplex.mappingCone.snd g').comp
            (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero 0)).comp d (add_zero 0) := by
      dsimp only [d]
      rw [CochainComplex.HomComplex.Cochain.comp_neg, neg_neg,
        CochainComplex.HomComplex.Cochain.ofHom_comp,
        CochainComplex.HomComplex.Cochain.comp_assoc (CochainComplex.HomComplex.Cochain.ofHom f') _ _
          (zero_add 0) (zero_add 1) (zero_add 1),
        ← CochainComplex.HomComplex.Cochain.comp_assoc (CochainComplex.mappingCone.snd g') _ _
          (add_zero 0) (zero_add 1) (zero_add 1),
        CochainComplex.HomComplex.Cochain.comp_assoc _ _ (CochainComplex.mappingCone.inl g')
          (zero_add 1) (add_neg_cancel 1) (by omega)]
      rfl
    have hterm1 : ((CochainComplex.mappingCone.fst g').1.comp
          ((CochainComplex.HomComplex.Cochain.ofHom g').comp u (zero_add 0)) (add_zero 1)).comp
          (CochainComplex.mappingCone.inl g') (add_neg_cancel 1) =
        ((CochainComplex.mappingCone.fst g').1.comp (CochainComplex.mappingCone.inl g') (add_neg_cancel 1) :
            CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj 0) -
          ((CochainComplex.mappingCone.fst g').1.comp (dgCoconeNullhomotopyCochain f) (add_neg_cancel 1)).comp
            d (zero_add 0) := by
      have hgu : (CochainComplex.HomComplex.Cochain.ofHom g').comp u (zero_add 0) =
          CochainComplex.HomComplex.Cochain.ofHom (𝟙 (dgMappingCoconeObject f).obj) +
            (dgCoconeNullhomotopyCochain f).comp
              ((CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')).comp
                (dgShiftToNegOneCochain (dgMappingConeObject f)) (zero_add 1)) (neg_add_cancel 1) := by
        dsimp only [u]
        change (CochainComplex.HomComplex.Cochain.ofHom (dgMappingCoconeFst f).hom).comp _ _ = _
        rw [dgMappingCoconeFst_ofHom,
          CochainComplex.HomComplex.Cochain.comp_assoc _ _ _
            (neg_add_cancel 1) (add_zero 1) (by omega),
          ← CochainComplex.HomComplex.Cochain.comp_assoc (CochainComplex.mappingCone.fst f').1
            (CochainComplex.mappingCone.inl f') _ (add_neg_cancel 1) (neg_add_cancel 1) (zero_add 1)]
        have hcone_id := CochainComplex.mappingCone.id f'
        have hfst_inl : (CochainComplex.mappingCone.fst f').1.comp
            (CochainComplex.mappingCone.inl f') (add_neg_cancel 1) =
            CochainComplex.HomComplex.Cochain.ofHom (𝟙 (CochainComplex.mappingCone f')) -
              (CochainComplex.mappingCone.snd f').comp
                (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr f')) (add_zero 0) :=
          eq_sub_of_add_eq hcone_id
        rw [hfst_inl, CochainComplex.HomComplex.Cochain.sub_comp,
          CochainComplex.HomComplex.Cochain.comp_sub]
        erw [cochain_ofHom_id_comp]
        rw [dgShiftFromNegOneCochain_comp_to]
        unfold dgCoconeNullhomotopyCochain
        rw [CochainComplex.HomComplex.Cochain.neg_comp, sub_eq_add_neg]
        congr 1
        rw [CochainComplex.HomComplex.Cochain.comp_assoc (CochainComplex.mappingCone.snd f') _ _
            (add_zero 0) (zero_add 1) (zero_add 1),
          ← CochainComplex.HomComplex.Cochain.comp_assoc (dgShiftFromNegOneCochain _) _ _
            (add_zero (-1)) (zero_add 1) (by omega)]
      rw [hgu, CochainComplex.HomComplex.Cochain.comp_add,
        CochainComplex.HomComplex.Cochain.add_comp]
      erw [cochain_comp_ofHom_id]
      rw [CochainComplex.HomComplex.Cochain.comp_assoc _ _ (CochainComplex.mappingCone.inl g')
          (add_zero 1) (zero_add (-1)) (by omega)]
      rw [sub_eq_add_neg]
      congr 1
      dsimp only [d]
      rw [CochainComplex.HomComplex.Cochain.comp_neg, neg_neg,
        CochainComplex.HomComplex.Cochain.comp_assoc (dgCoconeNullhomotopyCochain f) _ _
          (neg_add_cancel 1) (add_neg_cancel 1) (by omega),
        ← CochainComplex.HomComplex.Cochain.comp_assoc (CochainComplex.mappingCone.fst g').1 _ _
          (add_neg_cancel 1) (add_zero (-1)) (by omega)]
    rw [hterm1, hterm2, hterm3]
    have hφ_split : c =
        (CochainComplex.mappingCone.fst g').1.comp (dgCoconeNullhomotopyCochain f) (add_neg_cancel 1) +
          (CochainComplex.mappingCone.snd g').comp
            (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero 0) := by
      have h := CochainComplex.mappingCone.id g'
      have hc := congrArg (fun x ↦ x.comp c (zero_add 0)) h
      erw [cochain_ofHom_id_comp] at hc
      rw [CochainComplex.HomComplex.Cochain.add_comp,
        CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_neg_cancel 1) (add_zero (-1)) (by omega),
        CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (add_zero 0),
        CochainComplex.mappingCone.inl_descCochain,
        CochainComplex.mappingCone.inr_descCochain] at hc
      exact hc.symm
    rw [CochainComplex.HomComplex.Cochain.ofHom_comp, hφ_ofHom, hψ_ofHom, hφ_split,
      CochainComplex.HomComplex.Cochain.add_comp]
    have hid : CochainComplex.HomComplex.Cochain.ofHom (𝟙 (dgMappingConeObject g).obj) =
        ((CochainComplex.mappingCone.fst g').1.comp (CochainComplex.mappingCone.inl g')
          (add_neg_cancel 1) :
            CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj
              (dgMappingConeObject g).obj 0) +
        ((CochainComplex.mappingCone.snd g').comp
          (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr g'))
          (add_zero 0) :
            CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj
              (dgMappingConeObject g).obj 0) :=
      (CochainComplex.mappingCone.id g').symm
    rw [hid]
    let tA : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj 0 :=
      (CochainComplex.mappingCone.snd g').comp
        (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr g')) (add_zero 0)
    let tB : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj 0 :=
      ((CochainComplex.mappingCone.snd g').comp
        (CochainComplex.HomComplex.Cochain.ofHom f.hom) (add_zero 0)).comp d (add_zero 0)
    let tC : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj 0 :=
      (CochainComplex.mappingCone.fst g').1.comp (CochainComplex.mappingCone.inl g') (add_neg_cancel 1)
    let tD : CochainComplex.HomComplex.Cochain (dgMappingConeObject g).obj (dgMappingConeObject g).obj 0 :=
      ((CochainComplex.mappingCone.fst g').1.comp (dgCoconeNullhomotopyCochain f) (add_neg_cancel 1)).comp
        d (zero_add 0)
    change -(tA + (-tB - -(tC - tD))) = tD + tB - (tC + tA)
    abel
  exact
    { hom := φ
      inv := ψ
      homotopyHomInvId := (CochainComplex.HomComplex.Cochain.equivHomotopy (φ ≫ ψ)
        (𝟙 (dgMappingConeObject g).obj)).symm ⟨H, eq_add_of_sub_eq hδH.symm⟩
      homotopyInvHomId := Homotopy.ofEq hψφ }

/-- **Explicit chain homotopy equivalence `SpanPushout(CospanPullback(f, g)) ≃ Z`** for every
strict cospan `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
def dgSpanPushout_cospanPullback_homotopyEquiv
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HomotopyEquiv
      (dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)).obj Z.obj := by
  let e : Limits.biprod X Y ≅ Limits.biprod X Y :=
    { hom := Limits.biprod.lift Limits.biprod.fst (-Limits.biprod.snd)
      inv := Limits.biprod.lift Limits.biprod.fst (-Limits.biprod.snd)
      hom_inv_id := by
        apply Limits.biprod.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.biprod.hom_ext <;> simp }
  have hsq : dgSpanPushoutMorphism (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g) ≫ e.hom =
      dgMappingCoconeFst (dgCospanPullbackMorphism f g) := by
    apply Limits.biprod.hom_ext <;>
      simp [dgSpanPushoutMorphism, dgCospanPullbackFst, dgCospanPullbackSnd, e]
  have hsq' : dgMappingCoconeFst (dgCospanPullbackMorphism f g) ≫ e.inv =
      dgSpanPushoutMorphism (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g) := by
    rw [← hsq, Category.assoc, e.hom_inv_id, Category.comp_id]
  let eCone : (dgSpanPushoutObject (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)).obj ≅
      (dgMappingConeObject (dgMappingCoconeFst (dgCospanPullbackMorphism f g))).obj :=
    { hom := CochainComplex.mappingCone.map
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map
          (dgSpanPushoutMorphism (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)))
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map
          (dgMappingCoconeFst (dgCospanPullbackMorphism f g)))
        (𝟙 _) ((boundedCochainComplex MetrizableLCA.{0}).ι.map e.hom)
        (by simpa [Category.id_comp] using congrArg (fun k ↦ k.hom) hsq)
      inv := CochainComplex.mappingCone.map
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map
          (dgMappingCoconeFst (dgCospanPullbackMorphism f g)))
        ((boundedCochainComplex MetrizableLCA.{0}).ι.map
          (dgSpanPushoutMorphism (dgCospanPullbackFst f g) (dgCospanPullbackSnd f g)))
        (𝟙 _) ((boundedCochainComplex MetrizableLCA.{0}).ι.map e.inv)
        (by simpa [Category.id_comp] using congrArg (fun k ↦ k.hom) hsq')
      hom_inv_id := by
        apply CochainComplex.HomComplex.Cochain.ofHom_injective
        rw [CochainComplex.mappingCone.ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1)]
        constructor
        · rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
            ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add 0) (add_zero (-1))]
          simp only [CochainComplex.mappingCone.map, CochainComplex.mappingCone.inl_desc,
            cochain_ofHom_id_comp]
          erw [cochain_comp_ofHom_id]
        · rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
            ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0)]
          simp only [CochainComplex.mappingCone.map, ← CochainComplex.HomComplex.Cochain.ofHom_comp,
            CochainComplex.mappingCone.inr_desc, Category.assoc]
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
          erw [Category.comp_id]
      inv_hom_id := by
        apply CochainComplex.HomComplex.Cochain.ofHom_injective
        rw [CochainComplex.mappingCone.ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1)]
        constructor
        · rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
            ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add 0) (add_zero (-1))]
          simp only [CochainComplex.mappingCone.map, CochainComplex.mappingCone.inl_desc,
            cochain_ofHom_id_comp]
          erw [cochain_comp_ofHom_id]
        · rw [CochainComplex.HomComplex.Cochain.ofHom_comp,
            ← CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0)]
          simp only [CochainComplex.mappingCone.map, ← CochainComplex.HomComplex.Cochain.ofHom_comp,
            CochainComplex.mappingCone.inr_desc, Category.assoc]
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
          erw [Category.comp_id] }
  exact (HomotopyEquiv.ofIso eCone).trans
    (dgMappingCone_coconeFst_homotopyEquiv (dgCospanPullbackMorphism f g))

end DirectDGConeCoconeEquivalence

/-! ### Part 4: Lifting all direct-DG enriched-Hom universal properties to
`directDGEndpointFiberQCat` -/

section DirectDGEndpointFiberLifts

local instance directDGEndpointFiberHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Any simplicial set isomorphic to an enriched Hom complex of `DirectDGULiftSimplicialCategory`
is a quasicategory. -/
def directDGQCatOfEnrichedHomIso {K L : ComplexCategory} {S : SSet.{1}}
    (e : (directDGULiftObject K ⟶[SSet.{1}] directDGULiftObject L) ≅ S) :
    SSet.QCat.{1} :=
  letI : SSet.Quasicategory
      (directDGULiftObject K ⟶[SSet.{1}] directDGULiftObject L) := inferInstance
  ⟨S, quasicategory_ofIso e⟩

/-- Helper: lift any enriched-Hom isomorphism out of `DirectDGULiftSimplicialCategory` to a
bicategorical equivalence in `SSet.QCat` out of `directDGEndpointFiberQCat K L`. -/
theorem directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    {K L : ComplexCategory} {Z : SSet.QCat.{1}}
    (e : (directDGULiftObject K ⟶[SSet.{1}] directDGULiftObject L) ≅ Z.obj) :
    ∃ φ : directDGEndpointFiberQCat K L ⟶ Z,
      IsBicategoricalEquivalence φ := by
  obtain ⟨eqv, _⟩ :=
    directDG_enrichedHom_endpointFiber_isBicategoricalEquivalence K L
  let eQ : CoherentNerveMappingComparison.coherentHomQCat DirectDGULiftSimplicialCategory
      (directDGULiftObject K) (directDGULiftObject L) ≅ Z :=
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

/-- **Unconditional endpoint-fiber shift adjunction equivalence in
`directDGHomotopyCoherentNerveQCat`**: `Map(X[-1], Y) ≃ Map(X, Y[+1])`. -/
theorem directDG_endpointFiber_shiftAdjunction_isBicategoricalEquivalence
    (X Y : ComplexCategory) :
    ∃ φ : directDGEndpointFiberQCat (dgEnrichedShiftObject X (-1)) Y ⟶
      directDGEndpointFiberQCat X (dgEnrichedShiftObject Y 1),
      IsBicategoricalEquivalence φ := by
  obtain ⟨eq1, _⟩ :=
    directDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
      (dgEnrichedShiftObject X (-1)) Y
  obtain ⟨eq2, _⟩ :=
    directDG_enrichedHom_endpointFiber_isBicategoricalEquivalence
      X (dgEnrichedShiftObject Y 1)
  let eIso := directDGULiftShiftNegOneAdjunctionEnrichedHomIso X Y
  let eQ : CoherentNerveMappingComparison.coherentHomQCat DirectDGULiftSimplicialCategory
        (directDGULiftObject (dgEnrichedShiftObject X (-1)))
        (directDGULiftObject Y) ≅
      CoherentNerveMappingComparison.coherentHomQCat DirectDGULiftSimplicialCategory
        (directDGULiftObject X)
        (directDGULiftObject (dgEnrichedShiftObject Y 1)) :=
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

/-- **Unconditional endpoint-fiber universal property of `dgMappingConeObject`** in
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_mappingCone_isBicategoricalEquivalence
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    ∃ φ : directDGEndpointFiberQCat (dgMappingConeObject f) T ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftMappingConePathFiberEnrichedHomIso T f),
      IsBicategoricalEquivalence φ :=
  directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (directDGULiftMappingConePathFiberEnrichedHomIso T f)

/-- **Unconditional endpoint-fiber universal property of `dgMappingCoconeObject`** in
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_mappingCocone_isBicategoricalEquivalence
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    ∃ φ : directDGEndpointFiberQCat T (dgMappingCoconeObject f) ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftMappingCoconePathFiberEnrichedHomIso T f),
      IsBicategoricalEquivalence φ :=
  directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (directDGULiftMappingCoconePathFiberEnrichedHomIso T f)

/-- **Unconditional endpoint-fiber universal property of `dgCospanPullbackObject`** in
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_cospanPullback_isBicategoricalEquivalence
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ φ : directDGEndpointFiberQCat T (dgCospanPullbackObject f g) ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftCospanPullbackPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ :=
  directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (directDGULiftCospanPullbackPathPullbackEnrichedHomIso T f g)

/-- **Unconditional endpoint-fiber universal property of `dgSpanPushoutObject`** in
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_spanPushout_isBicategoricalEquivalence
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    ∃ φ : directDGEndpointFiberQCat (dgSpanPushoutObject f g) T ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftSpanPushoutPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ :=
  directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
    (directDGULiftSpanPushoutPathPullbackEnrichedHomIso T f g)

/-- **Unconditional endpoint-fiber simultaneous fiber/cofiber representation** in
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_simultaneousFiberCofiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (∃ φ : directDGEndpointFiberQCat T (dgMappingCoconeObject f) ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftMappingCoconePathFiberEnrichedHomIso T f),
      IsBicategoricalEquivalence φ) ∧
    (∃ ψ : directDGEndpointFiberQCat (dgMappingCoconeObject f) T ⟶
      directDGQCatOfEnrichedHomIso
        (directDGULiftShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T ≪≫
          directDGULiftMappingConePathFiberEnrichedHomIso (dgEnrichedShiftObject T 1) f),
      IsBicategoricalEquivalence ψ) :=
  ⟨directDG_endpointFiber_mappingCocone_isBicategoricalEquivalence T f,
   directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      (directDGULiftShiftNegOneAdjunctionEnrichedHomIso (dgMappingConeObject f) T ≪≫
        directDGULiftMappingConePathFiberEnrichedHomIso (dgEnrichedShiftObject T 1) f)⟩

/-- **Unconditional endpoint-fiber simultaneous pullback/pushout universal property for general
cospan pullbacks** in `directDGHomotopyCoherentNerveQCat`. -/
theorem directDG_endpointFiber_cospanPullback_simultaneous
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (∃ φ : directDGEndpointFiberQCat T (dgCospanPullbackObject f g) ⟶
      directDGQCatOfEnrichedHomIso (directDGULiftCospanPullbackPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ) ∧
    (∃ ψ : directDGEndpointFiberQCat (dgCospanPullbackObject f g) T ⟶
      directDGQCatOfEnrichedHomIso
        (directDGULiftShiftNegOneAdjunctionEnrichedHomIso
            (dgMappingConeObject (dgCospanPullbackMorphism f g)) T ≪≫
          directDGULiftMappingConePathFiberEnrichedHomIso
            (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g)),
      IsBicategoricalEquivalence ψ) :=
  ⟨directDG_endpointFiber_cospanPullback_isBicategoricalEquivalence T f g,
   directDG_endpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      (directDGULiftShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T ≪≫
        directDGULiftMappingConePathFiberEnrichedHomIso
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))⟩

end DirectDGEndpointFiberLifts

/-! ### Part 5: Unconditional strict representability of all 0-simplices, 1-simplices,
cospans, and spans in `directDGHomotopyCoherentNerve` -/

section DirectDGStrictRepresentability

local instance directDGStrictRepHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private lemma directDG_eId_comp_eqToHom_sHom
    {A B : DirectDGSimplicialCategory} (h : A = B) :
    CategoryTheory.eId SSet A ≫
      eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V) h h) =
      CategoryTheory.eId SSet B := by
  subst h; simp

private lemma directDG_eqToHom_sHom_app_heq
    {A A' B B' : DirectDGSimplicialCategory} (hA : A = A') (hB : B = B')
    (U : SimplexCategoryᵒᵖ) (x : (A ⟶[SSet] B).obj U) :
    HEq
      ((eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V) hA hB)).app U x)
      x := by
  subst hA; subst hB; rfl

/-- Strict equivalence between bounded-complex morphisms `K ⟶ L` and ordinary morphisms
`directDGObject K ⟶ directDGObject L` in `DirectDGSimplicialCategory`. -/
def directDGMorphismEquiv (K L : ComplexCategory) :
    (K ⟶ L) ≃ (directDGObject K ⟶ directDGObject L) :=
  (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).symm.trans
    (SimplicialCategory.homEquiv' (directDGObject K) (directDGObject L)).symm

/-- Every `0`-simplex of `directDGHomotopyCoherentNerve` is uniquely determined by its object in
`DirectDGSimplicialCategory`. -/
private theorem directDGCoherentVertex_ext
    {u v : directDGHomotopyCoherentNerve _⦋0⦌}
    (h : u.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
      v.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) :
    u = v := by
  have hobj : ∀ i : SimplicialThickening (ULift.{0, 0} (Fin 1)), u.obj i = v.obj i := by
    rintro ⟨⟨i⟩⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact h
  apply EnrichedFunctor.ext SSet hobj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst hi; subst hj
  let x0 : SimplicialThickening (ULift.{0, 0} (Fin 1)) :=
    SimplicialThickening.mk (ULift.up (0 : Fin 1))
  have : IsIso (CategoryTheory.eId SSet x0) :=
    (CoherentNervePathFiltration.Path.thickPathSelfEIdIso x0).isIso_hom
  apply (cancel_epi (CategoryTheory.eId SSet x0)).1
  rw [← Category.assoc, u.map_id, v.map_id]
  exact directDG_eId_comp_eqToHom_sHom (hobj x0)

/-- `directDGCoherentVertex K` agrees strictly with `TriangleData.coherentVertex`. -/
theorem directDGCoherentVertex_eq_triangleVertex (K : ComplexCategory) :
    directDGCoherentVertex K =
      CoherentNerveHomotopyInverse.TriangleData.coherentVertex
        DirectDGSimplicialCategory (directDGObject K) :=
  directDGCoherentVertex_ext rfl

/-- **Unconditional strict representability of every `0`-simplex** of
`directDGHomotopyCoherentNerve`: vertices are in bijection with bounded complexes. -/
def directDGCoherentVertexEquiv :
    ComplexCategory ≃ directDGHomotopyCoherentNerve _⦋0⦌ where
  toFun := directDGCoherentVertex
  invFun v := directDGObjectEquiv.symm
    (v.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1))))
  left_inv _ := rfl
  right_inv _ := directDGCoherentVertex_ext rfl

/-- The coherent-nerve `1`-simplex of `directDGHomotopyCoherentNerve` represented by a strict
bounded-complex morphism `f : K ⟶ L`. -/
def directDGCoherentEdgeSimplex {K L : ComplexCategory} (f : K ⟶ L) :
    directDGHomotopyCoherentNerve _⦋1⦌ :=
  CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex
    DirectDGSimplicialCategory (directDGMorphism f)

/-- Source face `δ₁` of `directDGCoherentEdgeSimplex f`. -/
theorem directDGCoherentEdgeSimplex_delta_one {K L : ComplexCategory} (f : K ⟶ L) :
    directDGHomotopyCoherentNerve.δ (1 : Fin 2) (directDGCoherentEdgeSimplex f) =
      directDGCoherentVertex K := by
  rw [directDGCoherentVertex_eq_triangleVertex]
  exact (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
    DirectDGSimplicialCategory (directDGMorphism f)).src_eq

/-- Target face `δ₀` of `directDGCoherentEdgeSimplex f`. -/
theorem directDGCoherentEdgeSimplex_delta_zero {K L : ComplexCategory} (f : K ⟶ L) :
    directDGHomotopyCoherentNerve.δ (0 : Fin 2) (directDGCoherentEdgeSimplex f) =
      directDGCoherentVertex L := by
  rw [directDGCoherentVertex_eq_triangleVertex]
  exact (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
    DirectDGSimplicialCategory (directDGMorphism f)).tgt_eq

/-- The coherent-nerve edge `directDGCoherentVertex K ⟶ directDGCoherentVertex L` represented by
a strict bounded-complex morphism `f : K ⟶ L`. -/
def directDGCoherentEdge {K L : ComplexCategory} (f : K ⟶ L) :
    SSet.Edge (directDGCoherentVertex K) (directDGCoherentVertex L) where
  edge := directDGCoherentEdgeSimplex f
  src_eq := directDGCoherentEdgeSimplex_delta_one f
  tgt_eq := directDGCoherentEdgeSimplex_delta_zero f

private theorem directDGCoherentEdgeSimplex_eval {K L : ComplexCategory} (f : K ⟶ L) :
    ((directDGCoherentEdgeSimplex f).map
      CoherentNerveHomotopyInverse.edgeZero
      CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
        CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex =
      (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).symm f := by
  have hcoh := OrdinaryToSimplicialNerve.ordinaryNerveToSimplicialNerve_edge
    DirectDGSimplicialCategory
    (ForgetEnrichment.homOf SSet (CategoryTheory.eHomEquiv SSet (directDGMorphism f)))
  have heval : ((directDGCoherentEdgeSimplex f).map
      CoherentNerveHomotopyInverse.edgeZero
      CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
        CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex =
      SimplicialCategory.homEquiv' (directDGObject K) (directDGObject L) (directDGMorphism f) :=
    congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) hcoh)
      CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex
  exact heval.trans (Equiv.apply_symm_apply _ _)

/-- **Unconditional strict representability of every edge** between `directDGCoherentVertex K`
and `directDGCoherentVertex L` in `directDGHomotopyCoherentNerve`, via
`dgMappingDirectZModuleVerticesEquivBoundedMorphisms`. -/
def directDGCoherentEdgeEquiv (K L : ComplexCategory) :
    (K ⟶ L) ≃ SSet.Edge (directDGCoherentVertex K) (directDGCoherentVertex L) where
  toFun := directDGCoherentEdge
  invFun e := by
    have h0 : e.edge.obj CoherentNerveHomotopyInverse.edgeZero = directDGObject K := by
      have hs := congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.src_eq
      exact hs
    have h1 : e.edge.obj CoherentNerveHomotopyInverse.edgeOne = directDGObject L := by
      have ht := congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.tgt_eq
      exact ht
    let v : (directDGObject K ⟶[SSet] directDGObject L).obj (op ⦋0⦌) :=
      (eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V) h0 h1)).app
        (op ⦋0⦌)
        ((e.edge.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
    exact dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L v
  left_inv f := by
    have h0 : (directDGCoherentEdge f).edge.obj CoherentNerveHomotopyInverse.edgeZero =
        directDGObject K :=
      congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) (directDGCoherentEdge f).src_eq
    have h1 : (directDGCoherentEdge f).edge.obj CoherentNerveHomotopyInverse.edgeOne =
        directDGObject L :=
      congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) (directDGCoherentEdge f).tgt_eq
    change dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
        ((eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V) h0 h1)).app
          (op ⦋0⦌)
          (((directDGCoherentEdgeSimplex f).map
            CoherentNerveHomotopyInverse.edgeZero
            CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
              CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)) = f
    have heq : (eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V)
        h0 h1)).app (op ⦋0⦌)
        (((directDGCoherentEdgeSimplex f).map
          CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex) =
      (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).symm f := by
      apply eq_of_heq
      exact (directDG_eqToHom_sHom_app_heq h0 h1 (op ⦋0⦌) _).trans
        (heq_of_eq (directDGCoherentEdgeSimplex_eval f))
    rw [heq]
    exact Equiv.apply_symm_apply _ _
  right_inv e := by
    apply SSet.Edge.ext
    have h0 : e.edge.obj CoherentNerveHomotopyInverse.edgeZero = directDGObject K :=
      congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.src_eq
    have h1 : e.edge.obj CoherentNerveHomotopyInverse.edgeOne = directDGObject L :=
      congrArg (fun F : EnrichedFunctor SSet _ DirectDGSimplicialCategory ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.tgt_eq
    let v : (directDGObject K ⟶[SSet] directDGObject L).obj (op ⦋0⦌) :=
      (eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V) h0 h1)).app
        (op ⦋0⦌)
        ((e.edge.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
    let f : K ⟶ L := dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L v
    change directDGCoherentEdgeSimplex f = e.edge
    have hobj : ∀ i : SimplicialThickening (ULift.{0, 0} (Fin 2)),
        (directDGCoherentEdgeSimplex f).obj i = e.edge.obj i := by
      rintro ⟨⟨i⟩⟩
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    apply EnrichedFunctor.ext SSet hobj
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
    fin_cases i <;> fin_cases j
    · change (directDGCoherentEdgeSimplex f).map
          CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeZero ≫
          eqToHom _ = e.edge.map CoherentNerveHomotopyInverse.edgeZero
            CoherentNerveHomotopyInverse.edgeZero
      have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeZero.{0}) :=
        (CoherentNervePathFiltration.Path.thickPathSelfEIdIso
          CoherentNerveHomotopyInverse.edgeZero.{0}).isIso_hom
      apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeZero.{0})).1
      rw [← Category.assoc, (directDGCoherentEdgeSimplex f).map_id, e.edge.map_id]
      exact directDG_eId_comp_eqToHom_sHom (hobj CoherentNerveHomotopyInverse.edgeZero)
    · apply CoherentNerveHomotopyInverse.TriangleData.edgePathNerve_ext_of_vertex
      have hf_map :
          ((directDGCoherentEdgeSimplex f).map
            CoherentNerveHomotopyInverse.edgeZero
            CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
              CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex = v :=
        (directDGCoherentEdgeSimplex_eval f).trans (Equiv.symm_apply_apply _ _)
      apply eq_of_heq
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      have hL : HEq
          ((eqToHom (congrArg₂ (fun U V : DirectDGSimplicialCategory ↦ U ⟶[SSet] V)
            (hobj CoherentNerveHomotopyInverse.edgeZero)
            (hobj CoherentNerveHomotopyInverse.edgeOne))).app (op ⦋0⦌)
            (((directDGCoherentEdgeSimplex f).map
              CoherentNerveHomotopyInverse.edgeZero
              CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
                CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex))
          v := by
        rw [hf_map]
        exact directDG_eqToHom_sHom_app_heq (hobj CoherentNerveHomotopyInverse.edgeZero)
          (hobj CoherentNerveHomotopyInverse.edgeOne) (op ⦋0⦌) v
      have hR : HEq
          ((e.edge.map CoherentNerveHomotopyInverse.edgeZero
            CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
              CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
          v := (directDG_eqToHom_sHom_app_heq h0 h1 (op ⦋0⦌) _).symm
      exact hL.trans hR.symm
    · ext U x
      exact ((by decide : ¬ (ULift.up (1 : Fin 2) : ULift.{0, 0} (Fin 2)) ≤ ULift.up 0)
        (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
    · change (directDGCoherentEdgeSimplex f).map
          CoherentNerveHomotopyInverse.edgeOne CoherentNerveHomotopyInverse.edgeOne ≫
          eqToHom _ = e.edge.map CoherentNerveHomotopyInverse.edgeOne
            CoherentNerveHomotopyInverse.edgeOne
      have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeOne.{0}) :=
        (CoherentNervePathFiltration.Path.thickPathSelfEIdIso
          CoherentNerveHomotopyInverse.edgeOne.{0}).isIso_hom
      apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeOne.{0})).1
      rw [← Category.assoc, (directDGCoherentEdgeSimplex f).map_id, e.edge.map_id]
      exact directDG_eId_comp_eqToHom_sHom (hobj CoherentNerveHomotopyInverse.edgeOne)

/-- **Unconditional strict representability of every `1`-simplex** in
`directDGHomotopyCoherentNerve`: every `1`-simplex is strictly `directDGCoherentEdgeSimplex f`
for a unique bounded-complex morphism `f : K ⟶ L`. -/
theorem directDGCoherentOneSimplex_exists_strict
    (σ : directDGHomotopyCoherentNerve _⦋1⦌) :
    ∃ (K L : ComplexCategory) (f : K ⟶ L), directDGCoherentEdgeSimplex f = σ := by
  let K := directDGCoherentVertexEquiv.symm (directDGHomotopyCoherentNerve.δ (1 : Fin 2) σ)
  let L := directDGCoherentVertexEquiv.symm (directDGHomotopyCoherentNerve.δ (0 : Fin 2) σ)
  let e : SSet.Edge (directDGCoherentVertex K) (directDGCoherentVertex L) :=
    { edge := σ
      src_eq := (directDGCoherentVertexEquiv.apply_symm_apply _).symm
      tgt_eq := (directDGCoherentVertexEquiv.apply_symm_apply _).symm }
  refine ⟨K, L, (directDGCoherentEdgeEquiv K L).symm e, ?_⟩
  exact congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv K L).apply_symm_apply e)

/-- The cospan diagram `PullbackCornerShape ⟶ directDGHomotopyCoherentNerve` determined by a
strict cospan `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
def directDGCospanCornerDiagram {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PullbackCornerShape.{1} ⟶ directDGHomotopyCoherentNerve :=
  pullbackCornerDiagramOfEdges
    (directDGCoherentEdgeSimplex f)
    (directDGCoherentEdgeSimplex g)
    (by rw [directDGCoherentEdgeSimplex_delta_zero, directDGCoherentEdgeSimplex_delta_zero])

/-- The cospan vertex in `functorQCat PullbackCornerShape directDGHomotopyCoherentNerveQCat _`
determined by a strict cospan `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
def directDGCospanCornerVertex {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌ :=
  pullbackCornerVertexOfEdges directDGHomotopyCoherentNerveQCat
    (directDGCoherentEdgeSimplex f)
    (directDGCoherentEdgeSimplex g)
    (by
      change directDGHomotopyCoherentNerve.δ (0 : Fin 2) (directDGCoherentEdgeSimplex f) =
        directDGHomotopyCoherentNerve.δ (0 : Fin 2) (directDGCoherentEdgeSimplex g)
      rw [directDGCoherentEdgeSimplex_delta_zero, directDGCoherentEdgeSimplex_delta_zero])

/-- The span diagram `PushoutCornerShape ⟶ directDGHomotopyCoherentNerve` determined by a
strict span `Y ←f-- X --g→ Z` in `ComplexCategory`. -/
def directDGSpanCornerDiagram {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    PushoutCornerShape.{1} ⟶ directDGHomotopyCoherentNerve :=
  pushoutCornerDiagramOfEdges
    (directDGCoherentEdgeSimplex f)
    (directDGCoherentEdgeSimplex g)
    (by rw [directDGCoherentEdgeSimplex_delta_one, directDGCoherentEdgeSimplex_delta_one])

/-- The span vertex in `functorQCat PushoutCornerShape directDGHomotopyCoherentNerveQCat _`
determined by a strict span `Y ←f-- X --g→ Z` in `ComplexCategory`. -/
def directDGSpanCornerVertex {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌ :=
  pushoutCornerVertexOfEdges directDGHomotopyCoherentNerveQCat
    (directDGCoherentEdgeSimplex f)
    (directDGCoherentEdgeSimplex g)
    (by
      change directDGHomotopyCoherentNerve.δ (1 : Fin 2) (directDGCoherentEdgeSimplex f) =
        directDGHomotopyCoherentNerve.δ (1 : Fin 2) (directDGCoherentEdgeSimplex g)
      rw [directDGCoherentEdgeSimplex_delta_one, directDGCoherentEdgeSimplex_delta_one])

private lemma directDG_yonedaEquiv_delta_comp_symm {Q : SSet.{1}} (i : Fin 2) (e : Q _⦋1⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e) = Q.δ i e := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
  rfl

/-- **Unconditional strict representability of every cospan**
`PullbackCornerShape ⟶ directDGHomotopyCoherentNerve`: every cospan in
`directDGHomotopyCoherentNerve` is strictly `directDGCospanCornerDiagram f g` for a strict
cospan `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
theorem directDGCospan_strictRepresentable
    (c : PullbackCornerShape.{1} ⟶ directDGHomotopyCoherentNerve) :
    ∃ (X Y Z : ComplexCategory) (f : X ⟶ Z) (g : Y ⟶ Z),
      directDGCospanCornerDiagram f g = c := by
  let eLeft : directDGHomotopyCoherentNerve _⦋1⦌ :=
    SSet.yonedaEquiv (pullbackCornerLeftInclusion.{1} ≫ c)
  let eRight : directDGHomotopyCoherentNerve _⦋1⦌ :=
    SSet.yonedaEquiv (pullbackCornerRightInclusion.{1} ≫ c)
  obtain ⟨X, Z₁, f, hf⟩ := directDGCoherentOneSimplex_exists_strict eLeft
  obtain ⟨Y, Z₂, g, hg⟩ := directDGCoherentOneSimplex_exists_strict eRight
  have hmatch : directDGHomotopyCoherentNerve.δ (0 : Fin 2) eLeft =
      directDGHomotopyCoherentNerve.δ (0 : Fin 2) eRight := by
    have hL : directDGHomotopyCoherentNerve.δ (0 : Fin 2) eLeft =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerLeftInclusion.{1} ≫ c) := by
      have h1 : SSet.yonedaEquiv.symm eLeft = pullbackCornerLeftInclusion.{1} ≫ c :=
        Equiv.symm_apply_apply _ _
      rw [← h1]
      exact (directDG_yonedaEquiv_delta_comp_symm (0 : Fin 2) eLeft).symm
    have hR : directDGHomotopyCoherentNerve.δ (0 : Fin 2) eRight =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerRightInclusion.{1} ≫ c) := by
      have h1 : SSet.yonedaEquiv.symm eRight = pullbackCornerRightInclusion.{1} ≫ c :=
        Equiv.symm_apply_apply _ _
      rw [← h1]
      exact (directDG_yonedaEquiv_delta_comp_symm (0 : Fin 2) eRight).symm
    rw [hL, hR, ← Category.assoc, pullbackCornerLeftInclusion_comp_delta_zero,
      ← Category.assoc, pullbackCornerRightInclusion_comp_delta_zero]
  have hZ : Z₁ = Z₂ := by
    apply directDGCoherentVertexEquiv.injective
    change directDGCoherentVertex Z₁ = directDGCoherentVertex Z₂
    rw [← directDGCoherentEdgeSimplex_delta_zero f, ← directDGCoherentEdgeSimplex_delta_zero g,
      hf, hg, hmatch]
  subst hZ
  refine ⟨X, Y, Z₁, f, g, ?_⟩
  apply pullbackCornerShape_isPushout.{1}.hom_ext
  · unfold directDGCospanCornerDiagram pullbackCornerDiagramOfEdges
    rw [pullbackCornerShape_isPushout.{1}.inl_desc, hf]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv (pullbackCornerLeftInclusion.{1} ≫ c)
  · unfold directDGCospanCornerDiagram pullbackCornerDiagramOfEdges
    rw [pullbackCornerShape_isPushout.{1}.inr_desc, hg]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv (pullbackCornerRightInclusion.{1} ≫ c)

/-- **Unconditional strict representability of every cospan vertex** in
`functorQCat PullbackCornerShape directDGHomotopyCoherentNerveQCat _`. -/
theorem directDGCospanVertex_strictRepresentable
    (b : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌) :
    ∃ (X Y Z : ComplexCategory) (f : X ⟶ Z) (g : Y ⟶ Z),
      directDGCospanCornerVertex f g = b := by
  obtain ⟨X, Y, Z, f, g, hfg⟩ := directDGCospan_strictRepresentable
    (functorQCatDiagramOfVertex (K := PullbackCornerShape.{1}) directDGHomotopyCoherentNerveQCat b)
  refine ⟨X, Y, Z, f, g, ?_⟩
  apply (SSet.unitHomEquiv
    ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerveQCat.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PullbackCornerShape.{1}).inv).mp
  change functorQCatDiagramOfVertex (K := PullbackCornerShape.{1}) directDGHomotopyCoherentNerveQCat
      (directDGCospanCornerVertex f g) =
    functorQCatDiagramOfVertex (K := PullbackCornerShape.{1}) directDGHomotopyCoherentNerveQCat b
  rw [directDGCospanCornerVertex, functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges]
  exact hfg

/-- **Unconditional strict representability of every span**
`PushoutCornerShape ⟶ directDGHomotopyCoherentNerve`: every span in
`directDGHomotopyCoherentNerve` is strictly `directDGSpanCornerDiagram f g` for a strict
span `Y ←f-- X --g→ Z` in `ComplexCategory`. -/
theorem directDGSpan_strictRepresentable
    (s : PushoutCornerShape.{1} ⟶ directDGHomotopyCoherentNerve) :
    ∃ (X Y Z : ComplexCategory) (f : X ⟶ Y) (g : X ⟶ Z),
      directDGSpanCornerDiagram f g = s := by
  let eLeft : directDGHomotopyCoherentNerve _⦋1⦌ :=
    SSet.yonedaEquiv (pushoutCornerLeftInclusion.{1} ≫ s)
  let eRight : directDGHomotopyCoherentNerve _⦋1⦌ :=
    SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫ s)
  obtain ⟨X₁, Y, f, hf⟩ := directDGCoherentOneSimplex_exists_strict eLeft
  obtain ⟨X₂, Z, g, hg⟩ := directDGCoherentOneSimplex_exists_strict eRight
  have hmatch : directDGHomotopyCoherentNerve.δ (1 : Fin 2) eLeft =
      directDGHomotopyCoherentNerve.δ (1 : Fin 2) eRight := by
    have hL : directDGHomotopyCoherentNerve.δ (1 : Fin 2) eLeft =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{1} ≫ s) := by
      have h1 : SSet.yonedaEquiv.symm eLeft = pushoutCornerLeftInclusion.{1} ≫ s :=
        Equiv.symm_apply_apply _ _
      rw [← h1]
      exact (directDG_yonedaEquiv_delta_comp_symm (1 : Fin 2) eLeft).symm
    have hR : directDGHomotopyCoherentNerve.δ (1 : Fin 2) eRight =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerRightInclusion.{1} ≫ s) := by
      have h1 : SSet.yonedaEquiv.symm eRight = pushoutCornerRightInclusion.{1} ≫ s :=
        Equiv.symm_apply_apply _ _
      rw [← h1]
      exact (directDG_yonedaEquiv_delta_comp_symm (1 : Fin 2) eRight).symm
    rw [hL, hR, ← Category.assoc, pushoutCornerLeftInclusion_comp_delta_one,
      ← Category.assoc, pushoutCornerRightInclusion_comp_delta_one]
  have hX : X₁ = X₂ := by
    apply directDGCoherentVertexEquiv.injective
    change directDGCoherentVertex X₁ = directDGCoherentVertex X₂
    rw [← directDGCoherentEdgeSimplex_delta_one f, ← directDGCoherentEdgeSimplex_delta_one g,
      hf, hg, hmatch]
  subst hX
  refine ⟨X₁, Y, Z, f, g, ?_⟩
  apply pushoutCornerShape_isPushout.{1}.hom_ext
  · unfold directDGSpanCornerDiagram pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{1}.inl_desc, hf]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv (pushoutCornerLeftInclusion.{1} ≫ s)
  · unfold directDGSpanCornerDiagram pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{1}.inr_desc, hg]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫ s)

/-- **Unconditional strict representability of every span vertex** in
`functorQCat PushoutCornerShape directDGHomotopyCoherentNerveQCat _`. -/
theorem directDGSpanVertex_strictRepresentable
    (b : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌) :
    ∃ (X Y Z : ComplexCategory) (f : X ⟶ Y) (g : X ⟶ Z),
      directDGSpanCornerVertex f g = b := by
  obtain ⟨X, Y, Z, f, g, hfg⟩ := directDGSpan_strictRepresentable
    (functorQCatDiagramOfVertex (K := PushoutCornerShape.{1}) directDGHomotopyCoherentNerveQCat b)
  refine ⟨X, Y, Z, f, g, ?_⟩
  apply (SSet.unitHomEquiv
    ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerveQCat.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PushoutCornerShape.{1}).inv).mp
  change functorQCatDiagramOfVertex (K := PushoutCornerShape.{1}) directDGHomotopyCoherentNerveQCat
      (directDGSpanCornerVertex f g) =
    functorQCatDiagramOfVertex (K := PushoutCornerShape.{1}) directDGHomotopyCoherentNerveQCat b
  rw [directDGSpanCornerVertex, functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
  exact hfg

end DirectDGStrictRepresentability

/-! ### Part 6: Direct-DG stable corner extension and recognition exports -/

section DirectDGStableCornerExports

local instance directDGCornerExportHomCategory (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The pullback restriction functor for `directDGHomotopyCoherentNerveQCat`. -/
abbrev directDGPullbackRestriction :=
  pullbackRestriction directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
    (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat)

/-- The pushout restriction functor for `directDGHomotopyCoherentNerveQCat`. -/
abbrev directDGPushoutRestriction :=
  pushoutRestriction directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)

/-- The universal-arrow pullback sub-quasicategory for `directDGHomotopyCoherentNerveQCat`. -/
def directDGPullbackUniversalSubQCat : SSet.QCat.{1} :=
  qcatCommaUniversal directDGPullbackRestriction

/-- The universal-arrow pushout sub-quasicategory for `directDGHomotopyCoherentNerveQCat`. -/
def directDGPushoutUniversalSubQCat : SSet.QCat.{1} :=
  qcatCocommaUniversal directDGPushoutRestriction

/-- Unconditional endpoint-fiber equivalence of the pullback universal-arrow projection for
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDGPullbackUniversalProj_endpointFiber_isBicategoricalEquivalence :
    EndpointFiberLocalEquivalenceInput
      (qcatCommaUniversalProj directDGPullbackRestriction)
      (endpointFiber_quasicategory directDGPullbackUniversalSubQCat)
      (endpointFiber_quasicategory
        (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat))) :=
  qcatCommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    directDGPullbackRestriction

/-- Unconditional endpoint-fiber equivalence of the pushout universal-arrow projection for
`directDGHomotopyCoherentNerveQCat`. -/
theorem directDGPushoutUniversalProj_endpointFiber_isBicategoricalEquivalence :
    EndpointFiberLocalEquivalenceInput
      (qcatCocommaUniversalProj directDGPushoutRestriction)
      (endpointFiber_quasicategory directDGPushoutUniversalSubQCat)
      (endpointFiber_quasicategory
        (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat))) :=
  qcatCocommaUniversalProj_endpointFiber_isBicategoricalEquivalence
    directDGPushoutRestriction

/-- Unconditional reduction of universal-arrow existence for ALL cospans in
`directDGHomotopyCoherentNerveQCat` to strict cospans `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
theorem directDGPullbackUniversal_exists_of_strictCospans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u)
          (directDGCospanCornerVertex f g),
          EdgeIsEquivalence e) :
    ∀ b : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e := by
  intro b
  obtain ⟨X, Y, Z, f, g, rfl⟩ := directDGCospanVertex_strictRepresentable b
  exact hStrict f g

/-- Unconditional essential surjectivity of `qcatCommaUniversalProj directDGPullbackRestriction`
on ALL cospans in `directDGHomotopyCoherentNerveQCat`, from strict cospans. -/
theorem directDGPullbackUniversalProj_essSurj_of_strictCospans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u)
          (directDGCospanCornerVertex f g),
          EdgeIsEquivalence e) :
    (SSet.hoFunctor.map
      (qcatCommaUniversalProj directDGPullbackRestriction).hom).toFunctor.EssSurj := by
  apply hoFunctorMap_essSurj_of_inEssentialImage
  intro b
  obtain ⟨u, hu, e, he⟩ := directDGPullbackUniversal_exists_of_strictCospans hStrict b
  exact ⟨⟨u, (mem_fullSubcomplexOnVertices_zero_iff _ _ _).2 hu⟩, e, he⟩

/-- Unconditional bicategorical equivalence of
`qcatCommaUniversalProj directDGPullbackRestriction` on ALL cospans in
`directDGHomotopyCoherentNerveQCat`, from strict cospans. -/
theorem directDGPullbackUniversalProj_isBicategoricalEquivalence_of_strictCospans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u)
          (directDGCospanCornerVertex f g),
          EdgeIsEquivalence e) :
    IsBicategoricalEquivalence (qcatCommaUniversalProj directDGPullbackRestriction) :=
  qcatCommaUniversalProj_isBicategoricalEquivalence directDGPullbackRestriction
    (directDGPullbackUniversal_exists_of_strictCospans hStrict)

/-- Unconditional reduction of universal-arrow existence for ALL spans in
`directDGHomotopyCoherentNerveQCat` to strict spans `Y ←f-- X --g→ Z` in `ComplexCategory`. -/
theorem directDGPushoutUniversal_exists_of_strictSpans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u)
          (directDGSpanCornerVertex f g),
          EdgeIsEquivalence e) :
    ∀ b : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e := by
  intro b
  obtain ⟨X, Y, Z, f, g, rfl⟩ := directDGSpanVertex_strictRepresentable b
  exact hStrict f g

/-- Unconditional essential surjectivity of `qcatCocommaUniversalProj directDGPushoutRestriction`
on ALL spans in `directDGHomotopyCoherentNerveQCat`, from strict spans. -/
theorem directDGPushoutUniversalProj_essSurj_of_strictSpans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u)
          (directDGSpanCornerVertex f g),
          EdgeIsEquivalence e) :
    (SSet.hoFunctor.map
      (qcatCocommaUniversalProj directDGPushoutRestriction).hom).toFunctor.EssSurj := by
  apply hoFunctorMap_essSurj_of_inEssentialImage
  intro b
  obtain ⟨u, hu, e, he⟩ := directDGPushoutUniversal_exists_of_strictSpans hStrict b
  exact ⟨⟨u, (mem_fullSubcomplexOnVertices_zero_iff _ _ _).2 hu⟩, e, he⟩

/-- Unconditional bicategorical equivalence of
`qcatCocommaUniversalProj directDGPushoutRestriction` on ALL spans in
`directDGHomotopyCoherentNerveQCat`, from strict spans. -/
theorem directDGPushoutUniversalProj_isBicategoricalEquivalence_of_strictSpans
    (hStrict : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u)
          (directDGSpanCornerVertex f g),
          EdgeIsEquivalence e) :
    IsBicategoricalEquivalence (qcatCocommaUniversalProj directDGPushoutRestriction) :=
  qcatCocommaUniversalProj_isBicategoricalEquivalence directDGPushoutRestriction
    (directDGPushoutUniversal_exists_of_strictSpans hStrict)

/-- Construct `StableCornerExtensionData directDGHomotopyCoherentNerveQCat` from universal-arrow
reflections/coreflections and pointwise universal-arrow existence (endpoint-fiber equivalence is
already unconditionally discharged). -/
def directDG_stableCornerExtensionData_of_universalReflections
    (r_pb : qcatComma directDGPullbackRestriction ⟶
      directDGPullbackUniversalSubQCat)
    (hAdj_pb : Bicategory.Adjunction r_pb
      (qcatCommaUniversalIncl directDGPullbackRestriction))
    (hEss_pb : ∀ b : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e)
    (hTri_pb : r_pb ≫ qcatCommaUniversalProj directDGPullbackRestriction ≅
      qcatCommaSnd directDGPullbackRestriction)
    (l_po : qcatCocomma directDGPushoutRestriction ⟶
      directDGPushoutUniversalSubQCat)
    (hAdj_po : Bicategory.Adjunction
      (qcatCocommaUniversalIncl directDGPushoutRestriction) l_po)
    (hEss_po : ∀ b : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u) b,
          EdgeIsEquivalence e)
    (hTri_po : l_po ≫ qcatCocommaUniversalProj directDGPushoutRestriction ≅
      qcatCocommaFst directDGPushoutRestriction) :
    StableCornerExtensionData directDGHomotopyCoherentNerveQCat :=
  StableCornerExtensionData.ofAdjointExistence
    (isLeftAdjoint_of_commaUniversalReflection directDGPullbackRestriction
      r_pb hAdj_pb hEss_pb hTri_pb)
    (isRightAdjoint_of_cocommaUniversalCoreflection directDGPushoutRestriction
      l_po hAdj_po hEss_po hTri_po)

/-- Construct `StableCornerExtensionData directDGHomotopyCoherentNerveQCat` from universal-arrow
reflections/coreflections and universal-arrow existence on strict cospans and strict spans alone
(using unconditional strict representability of all cospans and spans). -/
def directDG_stableCornerExtensionData_of_strictUniversalReflections
    (r_pb : qcatComma directDGPullbackRestriction ⟶
      directDGPullbackUniversalSubQCat)
    (hAdj_pb : Bicategory.Adjunction r_pb
      (qcatCommaUniversalIncl directDGPullbackRestriction))
    (hEss_pb : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃ u : (qcatComma directDGPullbackRestriction).obj _⦋0⦌,
        IsUniversalCommaObject directDGPullbackRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCommaSnd directDGPullbackRestriction).hom.app (op ⦋0⦌) u)
          (directDGCospanCornerVertex f g),
          EdgeIsEquivalence e)
    (hTri_pb : r_pb ≫ qcatCommaUniversalProj directDGPullbackRestriction ≅
      qcatCommaSnd directDGPullbackRestriction)
    (l_po : qcatCocomma directDGPushoutRestriction ⟶
      directDGPushoutUniversalSubQCat)
    (hAdj_po : Bicategory.Adjunction
      (qcatCocommaUniversalIncl directDGPushoutRestriction) l_po)
    (hEss_po : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ∃ u : (qcatCocomma directDGPushoutRestriction).obj _⦋0⦌,
        IsUniversalCocommaObject directDGPushoutRestriction u ∧
        ∃ e : SSet.Edge
          ((qcatCocommaFst directDGPushoutRestriction).hom.app (op ⦋0⦌) u)
          (directDGSpanCornerVertex f g),
          EdgeIsEquivalence e)
    (hTri_po : l_po ≫ qcatCocommaUniversalProj directDGPushoutRestriction ≅
      qcatCocommaFst directDGPushoutRestriction) :
    StableCornerExtensionData directDGHomotopyCoherentNerveQCat :=
  directDG_stableCornerExtensionData_of_universalReflections
    r_pb hAdj_pb (directDGPullbackUniversal_exists_of_strictCospans hEss_pb) hTri_pb
    l_po hAdj_po (directDGPushoutUniversal_exists_of_strictSpans hEss_po) hTri_po

/-- Specialization of `stableSquareRecognition_of_extensionBicartesian` to
`directDGHomotopyCoherentNerveQCat`. -/
def directDG_stableSquareRecognition_of_extensionBicartesian
    (extensions : StableCornerExtensionData directDGHomotopyCoherentNerveQCat)
    (hPbToPo : ∀ c : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      IsPushoutSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        extensions.pushoutKanExtension
        (mapVertex extensions.pullbackExtension c))
    (hPoToPb : ∀ s : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌,
      IsPullbackSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        extensions.pullbackKanExtension
        (mapVertex extensions.pushoutExtension s)) :
    StableSquareRecognition extensions :=
  stableSquareRecognition_of_extensionBicartesian extensions hPbToPo hPoToPb

/-- Strict-corner specialization of `directDG_stableSquareRecognition_of_extensionBicartesian`:
it suffices to verify bicartesianness on strict cospans and strict spans in `ComplexCategory`. -/
def directDG_stableSquareRecognition_of_strictExtensionBicartesian
    (extensions : StableCornerExtensionData directDGHomotopyCoherentNerveQCat)
    (hPbToPo : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      IsPushoutSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        extensions.pushoutKanExtension
        (mapVertex extensions.pullbackExtension (directDGCospanCornerVertex f g)))
    (hPoToPb : ∀ {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      IsPullbackSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        extensions.pullbackKanExtension
        (mapVertex extensions.pushoutExtension (directDGSpanCornerVertex f g))) :
    StableSquareRecognition extensions :=
  directDG_stableSquareRecognition_of_extensionBicartesian extensions
    (fun c ↦ by
      obtain ⟨X, Y, Z, f, g, rfl⟩ := directDGCospanVertex_strictRepresentable c
      exact hPbToPo f g)
    (fun s ↦ by
      obtain ⟨X, Y, Z, f, g, rfl⟩ := directDGSpanVertex_strictRepresentable s
      exact hPoToPb f g)

end DirectDGStableCornerExports

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
