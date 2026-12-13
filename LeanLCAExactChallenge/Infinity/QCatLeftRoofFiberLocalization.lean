/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.QCatFullSubcomplexLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer
import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts

/-!
# General Fiber Retractions, Horn-Extension Criteria, and Left/Right-Roof Fiber Groupoidification

This module discharges the general quasicategory fiberwise ingredients needed to close `hcart`,
`hcoCart`, and `hfib` across both level `0` (`ell : A ⟶ L`) and level `1`
(`functorQCatPostcomp Δ[1] ell`):

1. **Pullback-pasting transfer** of target/source fiber retractions and adjoint right/left
   horn-extension properties from a base fibration `p : E ⟶ B` to any pullback `pullback.fst f p`.
2. **Unconditional strict fiber retractions** for `arrowDom = internalHomPrecomp (δ 1) A.obj`
   and `arrowCod = internalHomPrecomp (δ 0) A.obj` (and their pullbacks along any map `f`),
   constructed via the inner-anodyne pushout-product of `Λ[2, 1] ↪ Δ[2]` with the fiber inclusion.
3. **Adjoint horn-extension criteria** reducing the right/left horn-extension hypotheses of
   `hcart_*` / `hcoCart_*` to inner-anodyne pullback inclusions or bicategorical equivalence of
   the horn-pullback restriction functor.
4. **Pullback transfer of fiber retractions** for `underSliceLeftRoofRightEval` and
   `overSliceRightRoofLeftEval`.
5. **Groupoidification `hfib` infrastructure** for left-roof and right-roof fibers:
   unconditional Kan-edge property (`underSliceLeftRoofFiberL_allEdgesEquiv` /
   `overSliceRightRoofFiberL_allEdgesEquiv`), `InvertsMarkedEdges (allEdges _)`, fiberwise
   identification with `Map_L(ell x, ell b)` / `Map_L(ell b, ell x)`, and target-equivalence
   2-out-of-3 invariance for `MappingQuasicategoryLocalizationProperty`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace LeftRoofFiberLocalization

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial MonoidalCategory
open LeftRoofRightPullbackEquiv UnderSliceLeftRoofFibration UnderSliceLocalization

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Pullback-Pasting Transfer of Fiber Retractions & Adjoint Horn Extensions -/

section PullbackPastingTransfer

/-- Helper: `yonedaEquiv.symm (B.δ i e) = stdSimplex.δ i ≫ yonedaEquiv.symm e`. -/
private lemma yonedaEquiv_symm_delta_fl {B : SSet.{u}} (i : Fin 2) (e : B _⦋1⦌) :
    SSet.yonedaEquiv.symm (B.δ i e) =
      (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

/-- Helper: `yonedaEquiv.symm (f.app (op ⦋n⦌) x) = yonedaEquiv.symm x ≫ f`. -/
private lemma yonedaEquiv_symm_map_fl {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ} (x : A _⦋n⦌) :
    SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) x) = SSet.yonedaEquiv.symm x ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Canonical inclusion of the target fiber `pullback (yonedaEquiv.symm (B.δ 0 e)) p` into
`pullback (yonedaEquiv.symm e) p`. -/
def targetFiberIncl {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm e) p :=
  pullback.lift
    (pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2))
    (pullback.snd _ p)
    (by rw [Category.assoc, yonedaEquiv_symm_delta_fl, pullback.condition])

/-- Canonical inclusion of the source fiber `pullback (yonedaEquiv.symm (B.δ 1 e)) p` into
`pullback (yonedaEquiv.symm e) p`. -/
def sourceFiberIncl {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm e) p :=
  pullback.lift
    (pullback.fst _ p ≫ SSet.stdSimplex.δ (1 : Fin 2))
    (pullback.snd _ p)
    (by rw [Category.assoc, yonedaEquiv_symm_delta_fl, pullback.condition])

/-- Pullback-pasting isomorphism `pullback (i ≫ g) p ≅ pullback i (pullback.fst g p)`. -/
def pullbackCompIso {E B X Y : SSet.{u}} (p : E ⟶ B) (i : X ⟶ Y) (g : Y ⟶ B) :
    pullback (i ≫ g) p ≅ pullback i (pullback.fst g p) where
  hom := pullback.lift
    (pullback.fst (i ≫ g) p)
    (pullback.lift (pullback.fst (i ≫ g) p ≫ i) (pullback.snd (i ≫ g) p)
      (by rw [Category.assoc]; exact pullback.condition))
    (by rw [pullback.lift_fst])
  inv := pullback.lift
    (pullback.fst i (pullback.fst g p))
    (pullback.snd i (pullback.fst g p) ≫ pullback.snd g p)
    (by
      rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
        ← Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp

/-- **Pullback-pasting transfer of target-fiber retractions**. -/
theorem pullback_targetFiber_retraction_of_base
    {E B A : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B) (e : A _⦋1⦌)
    (r : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (hr : targetFiberIncl p (f.app (op ⦋1⦌) e) ≫ r = 𝟙 _) :
    ∃ r' : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
        pullback (SSet.yonedaEquiv.symm (A.δ (0 : Fin 2) e)) (pullback.fst f p),
      targetFiberIncl (pullback.fst f p) e ≫ r' = 𝟙 _ := by
  have he : SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e) = SSet.yonedaEquiv.symm e ≫ f :=
    yonedaEquiv_symm_map_fl f e
  have hδ0 : SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) (f.app (op ⦋1⦌) e)) =
      SSet.yonedaEquiv.symm (A.δ (0 : Fin 2) e) ≫ f := by
    rw [yonedaEquiv_symm_delta_fl, he, ← Category.assoc, ← yonedaEquiv_symm_delta_fl]
  let isoE : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ≅
      pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p :=
    { hom := pullback.lift
        (pullback.fst _ (pullback.fst f p))
        (pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p)
        (by rw [he, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      inv := pullback.lift
        (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ SSet.yonedaEquiv.symm e) (pullback.snd _ p)
          (by rw [Category.assoc, ← he, pullback.condition]))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let iso0 : pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p ≅
      pullback (SSet.yonedaEquiv.symm (A.δ (0 : Fin 2) e)) (pullback.fst f p) :=
    { hom := pullback.lift
        (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (A.δ (0 : Fin 2) e))
          (pullback.snd _ p) (by rw [Category.assoc, ← hδ0, pullback.condition]))
        (by rw [pullback.lift_fst])
      inv := pullback.lift
        (pullback.fst _ (pullback.fst f p))
        (pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p)
        (by rw [hδ0, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp }
  have hincl : targetFiberIncl (pullback.fst f p) e ≫ isoE.hom =
      iso0.inv ≫ targetFiberIncl p (f.app (op ⦋1⦌) e) := by
    apply pullback.hom_ext <;> simp [isoE, iso0, targetFiberIncl]
  refine ⟨isoE.hom ≫ r ≫ iso0.hom, ?_⟩
  rw [← Category.assoc, hincl, Category.assoc, ← Category.assoc (targetFiberIncl _ _),
    hr, Category.id_comp, iso0.inv_hom_id]

/-- **Pullback-pasting transfer of source-fiber retractions**. -/
theorem pullback_sourceFiber_retraction_of_base
    {E B A : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B) (e : A _⦋1⦌)
    (r : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (hr : sourceFiberIncl p (f.app (op ⦋1⦌) e) ≫ r = 𝟙 _) :
    ∃ r' : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
        pullback (SSet.yonedaEquiv.symm (A.δ (1 : Fin 2) e)) (pullback.fst f p),
      sourceFiberIncl (pullback.fst f p) e ≫ r' = 𝟙 _ := by
  have he : SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e) = SSet.yonedaEquiv.symm e ≫ f :=
    yonedaEquiv_symm_map_fl f e
  have hδ1 : SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) (f.app (op ⦋1⦌) e)) =
      SSet.yonedaEquiv.symm (A.δ (1 : Fin 2) e) ≫ f := by
    rw [yonedaEquiv_symm_delta_fl, he, ← Category.assoc, ← yonedaEquiv_symm_delta_fl]
  let isoE : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ≅
      pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p :=
    { hom := pullback.lift
        (pullback.fst _ (pullback.fst f p))
        (pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p)
        (by rw [he, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      inv := pullback.lift
        (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ SSet.yonedaEquiv.symm e) (pullback.snd _ p)
          (by rw [Category.assoc, ← he, pullback.condition]))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let iso1 : pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p ≅
      pullback (SSet.yonedaEquiv.symm (A.δ (1 : Fin 2) e)) (pullback.fst f p) :=
    { hom := pullback.lift
        (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (A.δ (1 : Fin 2) e))
          (pullback.snd _ p) (by rw [Category.assoc, ← hδ1, pullback.condition]))
        (by rw [pullback.lift_fst])
      inv := pullback.lift
        (pullback.fst _ (pullback.fst f p))
        (pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p)
        (by rw [hδ1, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp }
  have hincl : sourceFiberIncl (pullback.fst f p) e ≫ isoE.hom =
      iso1.inv ≫ sourceFiberIncl p (f.app (op ⦋1⦌) e) := by
    apply pullback.hom_ext <;> simp [isoE, iso1, sourceFiberIncl]
  refine ⟨isoE.hom ≫ r ≫ iso1.hom, ?_⟩
  rw [← Category.assoc, hincl, Category.assoc, ← Category.assoc (sourceFiberIncl _ _),
    hr, Category.id_comp, iso1.inv_hom_id]

end PullbackPastingTransfer

/-! ## Section 2: Unconditional Strict Fiber Retractions for `arrowDom` and `arrowCod` -/

section ArrowDomAndCodRetractions

/-- Helper: uncurrying a map postcomposed with `internalHomPrecomp g Z` whiskered on the left. -/
private lemma uncurry_comp_internalHomPrecomp {X Y Z W : SSet.{u}}
    (g : X ⟶ Y) (f : W ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry (f ≫ internalHomPrecomp g Z) =
      (g ▷ W) ≫ MonoidalClosed.uncurry f := by
  dsimp only [internalHomPrecomp]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
  rfl

/-- `max : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` on the standard `1`-simplex. -/
private def maxDeltaOne : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun k ↦ max ((SSet.stdSimplex.objEquiv p.1).toOrderHom k)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom k),
          fun _ _ h ↦ max_le_max ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
                                 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; rfl

/-- `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` on the standard `1`-simplex. -/
private def minDeltaOne : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun k ↦ min ((SSet.stdSimplex.objEquiv p.1).toOrderHom k)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom k),
          fun _ _ h ↦ min_le_min ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
                                 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; rfl

/-- Any simplex of `Λ[2, 1]` avoids either vertex `2` or vertex `0`. -/
private lemma horn21_mem_cases {U : SimplexCategoryᵒᵖ}
    (t : (SSet.horn.{u} 2 (1 : Fin 3)).obj U) :
    (∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2) ∨
    (∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0) := by
  rcases U with ⟨⟨n⟩⟩
  have hmem := (SSet.mem_horn_iff_notMem_range t.1 (1 : Fin 3)).1 t.2
  rcases hmem with ⟨i, hi1, hnr⟩
  fin_cases i
  · right; intro k hk; exact hnr ⟨k, hk⟩
  · exact absurd rfl hi1
  · left; intro k hk; exact hnr ⟨k, hk⟩

/-- Factor a simplex `t` of `Δ[2]` avoiding vertex `2` through `δ 2 : Δ[1] ⟶ Δ[2]`. -/
private def factorAvoid2 {U : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj U)
    (h : ∀ k, (SSet.stdSimplex.objEquiv t).toOrderHom k ≠ 2) : (Δ[1] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun k ↦ ⟨((SSet.stdSimplex.objEquiv t).toOrderHom k).val, by
          have hlt := ((SSet.stdSimplex.objEquiv t).toOrderHom k).isLt
          have hne : ((SSet.stdSimplex.objEquiv t).toOrderHom k).val ≠ 2 := fun hv ↦
            h k (Fin.ext hv)
          dsimp only [SimplexCategory.len_mk] at hlt ⊢
          omega⟩,
        fun a b hab ↦ (SSet.stdSimplex.objEquiv t).toOrderHom.monotone hab⟩)

/-- Factor a simplex `t` of `Δ[2]` avoiding vertex `0` through `δ 0 : Δ[1] ⟶ Δ[2]`. -/
private def factorAvoid0 {U : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj U)
    (h : ∀ k, (SSet.stdSimplex.objEquiv t).toOrderHom k ≠ 0) : (Δ[1] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun k ↦ ⟨((SSet.stdSimplex.objEquiv t).toOrderHom k).val - 1, by
          have hlt := ((SSet.stdSimplex.objEquiv t).toOrderHom k).isLt
          have hne : ((SSet.stdSimplex.objEquiv t).toOrderHom k).val ≠ 0 := fun hv ↦
            h k (Fin.ext hv)
          dsimp only [SimplexCategory.len_mk] at hlt ⊢
          omega⟩,
        fun a b hab ↦ Nat.sub_le_sub_right ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone hab) 1⟩)

/-- **Unconditional strict source-fiber retraction for `arrowDom = internalHomPrecomp (δ 1) A.obj`**:
for any quasicategory `A` and any edge `e : ((ihom Δ[0]).obj A.obj) _⦋1⦌`, the source fiber
inclusion `sourceFiberIncl (internalHomPrecomp (δ 1) A.obj) e` has a strict retraction `r`
with `sourceFiberIncl _ e ≫ r = 𝟙 _`. -/
theorem arrowDom_sourceFiber_retraction
    (A : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) p,
      sourceFiberIncl p e ≫ r = 𝟙 _ := by
  have : SSet.Quasicategory A.obj := A.property
  let B := (ihom (Δ[0] : SSet.{u})).obj A.obj
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let E' := pullback (SSet.yonedaEquiv.symm e) p
  let E₀ := pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p
  let i : E₀ ⟶ E' := sourceFiberIncl p e
  have hi : Mono i := by
    have hmonoδ1 : Mono (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      inferInstance
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply pullback.hom_ext
    · have h1 := congrArg (· ≫ pullback.fst (SSet.yonedaEquiv.symm e) p) hfg
      simp only [i, sourceFiberIncl, Category.assoc, pullback.lift_fst] at h1
      rw [← Category.assoc, ← Category.assoc] at h1
      exact (cancel_mono (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).1 h1
    · have h2 := congrArg (· ≫ pullback.snd (SSet.yonedaEquiv.symm e) p) hfg
      simpa only [i, sourceFiberIncl, Category.assoc, pullback.lift_snd] using h2
  let eA : (Δ[1] : SSet.{u}) ⟶ A.obj :=
    SSet.yonedaEquiv.symm e ≫ (ihomDeltaZeroIso A.obj).hom
  let ev' : (Δ[1] : SSet.{u}) ⊗ E' ⟶ A.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p)
  let ev₀ : (Δ[1] : SSet.{u}) ⊗ E₀ ⟶ A.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p)
  have hev₀_eq : ((Δ[1] : SSet.{u}) ◁ i) ≫ ev' = ev₀ := by
    dsimp only [ev', ev₀]
    rw [← MonoidalClosed.uncurry_natural_left]
    congr 1
    exact pullback.lift_snd _ _ _
  have hev'_zero : (SSet.stdSimplex.δ (1 : Fin 2) ▷ E') ≫ ev' =
      SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
        pullback.fst (SSet.yonedaEquiv.symm e) p ≫ eA := by
    dsimp only [ev', eA]
    have hcond : pullback.snd (SSet.yonedaEquiv.symm e) p ≫ p =
        pullback.fst (SSet.yonedaEquiv.symm e) p ≫ SSet.yonedaEquiv.symm e :=
      pullback.condition.symm
    have h1 := congrArg (fun φ ↦ MonoidalClosed.uncurry φ) hcond
    have hlhs : MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p ≫ p) =
        (SSet.stdSimplex.δ (1 : Fin 2) ▷ E') ≫
          MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p) := by
      exact uncurry_comp_internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) _
    have hrhs : MonoidalClosed.uncurry (pullback.fst (SSet.yonedaEquiv.symm e) p ≫
          SSet.yonedaEquiv.symm e) =
        SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
          pullback.fst (SSet.yonedaEquiv.symm e) p ≫
            SSet.yonedaEquiv.symm e ≫ (ihomDeltaZeroIso A.obj).hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
      change (((ihom.ev (Δ[0] : SSet.{u})).app A.obj).app U
        (t, (SSet.yonedaEquiv.symm e).app U ((pullback.fst _ p).app U x))) = _
      have ht : t = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _
      rw [ht]; rfl
    rw [← hlhs, h1, hrhs]
  let j : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
    (SSet.horn.{u} 2 (1 : Fin 3)).ι
  have hj_anod : SSet.innerAnodyneExtensions j :=
    SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hbox : SSet.innerAnodyneExtensions (Arrow.mk j □ Arrow.mk i).hom :=
    innerAnodyneCartesianPushoutProduct j i hj_anod hi
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j i
  have hsq_anod : SSet.innerAnodyneExtensions sq.ι := hbox
  have hA_inner : SSet.InnerFibration (terminal.from A.obj) := inferInstance
  have hlift : HasLiftingProperty sq.ι (terminal.from A.obj) :=
    hsq_anod _ hA_inner.mem
  let leg1 : (Δ[2] : SSet.{u}) ⊗ E₀ ⟶ A.obj :=
    (SSet.stdSimplex.σ (0 : Fin 2) ▷ E₀) ≫ ev₀
  have hoverlap : ∀ {U : SimplexCategoryᵒᵖ} (t : (SSet.horn.{u} 2 (1 : Fin 3)).obj U)
      (h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2)
      (h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0)
      (x : E'.obj U),
      eA.app U (minDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid2 t.1 h2)) =
      ev'.app U (factorAvoid0 t.1 h0, x) := by
    intro U t h2 h0 x
    have ht1 : ∀ k, ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val = 1 := by
      intro k
      have hlt := ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).isLt
      have hne0 : ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val ≠ 0 := fun hv ↦
        h0 k (Fin.ext hv)
      have hne2 : ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val ≠ 2 := fun hv ↦
        h2 k (Fin.ext hv)
      dsimp only [SimplexCategory.len_mk] at hlt
      omega
    have hmin : minDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid2 t.1 h2) = (pullback.fst (SSet.yonedaEquiv.symm e) p).app U x := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      have hf2 : (SSet.stdSimplex.objEquiv (factorAvoid2 t.1 h2)).toOrderHom k = 1 :=
        Fin.ext (ht1 k)
      change min ((SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U x)).toOrderHom k)
        ((SSet.stdSimplex.objEquiv (factorAvoid2 t.1 h2)).toOrderHom k) = _
      rw [hf2]; exact min_eq_left (Fin.le_last _)
    have hf0 : factorAvoid0 t.1 h0 =
        (SSet.stdSimplex.δ (1 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      apply Fin.ext
      change ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val - 1 = 0
      rw [ht1 k]
    rw [hmin, hf0]
    have hzero := congrArg (fun φ ↦ φ.app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), x)) hev'_zero
    exact hzero.symm
  let leg2 : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E' ⟶ A.obj :=
    { app := fun U ↦ TypeCat.ofHom fun q ↦
        if h2 : ∀ k, (SSet.stdSimplex.objEquiv q.1.1).toOrderHom k ≠ 2 then
          eA.app U (minDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U q.2,
            factorAvoid2 q.1.1 h2))
        else
          ev'.app U (factorAvoid0 q.1.1 ((horn21_mem_cases q.1).resolve_left h2), q.2)
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
        by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2
        · have h2' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 :=
            fun k ↦ h2 (φ.unop.toOrderHom k)
          change (if h : ∀ k, (SSet.stdSimplex.objEquiv
                (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 then _ else _) =
            A.obj.map φ (if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _)
          rw [dite_eq_left_of_eq_true (eq_true h2'), dite_eq_left_of_eq_true (eq_true h2)]
          have hnat := congrArg (fun g ↦ g
            ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid2 t.1 h2))
            ((minDeltaOne ≫ eA).naturality φ)
          have hfst := NatTrans.naturality_apply (pullback.fst (SSet.yonedaEquiv.symm e) p) φ x
          change eA.app V (minDeltaOne.app V
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app V (E'.map φ x),
                factorAvoid2 (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1) h2')) =
            A.obj.map φ (eA.app U (minDeltaOne.app U
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid2 t.1 h2)))
          rw [hfst]
          exact hnat
        · have h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 :=
            (horn21_mem_cases t).resolve_left h2
          have h0' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 0 :=
            fun k ↦ h0 (φ.unop.toOrderHom k)
          change (if h : ∀ k, (SSet.stdSimplex.objEquiv
                (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 then _ else _) =
            A.obj.map φ (if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _)
          rw [dite_eq_right_of_eq_false (eq_false h2)]
          by_cases h2' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2
          · rw [dite_eq_left_of_eq_true (eq_true h2')]
            change eA.app V (minDeltaOne.app V
                ((pullback.fst (SSet.yonedaEquiv.symm e) p).app V (E'.map φ x),
                  factorAvoid2 (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1) h2')) =
              A.obj.map φ (ev'.app U (factorAvoid0 t.1 h0, x))
            rw [hoverlap _ h2' h0']
            exact congrArg (fun g ↦ g (factorAvoid0 t.1 h0, x)) (ev'.naturality φ)
          · rw [dite_eq_right_of_eq_false (eq_false h2')]
            exact congrArg (fun g ↦ g (factorAvoid0 t.1 h0, x)) (ev'.naturality φ) }
  have hcompat : (j ▷ E₀) ≫ leg1 = ((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ◁ i) ≫ leg2 := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
    change ev₀.app U ((SSet.stdSimplex.σ (0 : Fin 2)).app U t.1, x) =
      leg2.app U (t, i.app U x)
    have hfst0 : (pullback.fst (SSet.yonedaEquiv.symm e) p).app U (i.app U x) =
        (SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x) :=
      congrArg (fun φ ↦ φ.app U x)
        (pullback.lift_fst (pullback.fst _ p ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.snd _ p) _)
    by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2
    · change _ = if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      have hmin0 : minDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U (i.app U x),
          factorAvoid2 t.1 h2) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x) := by
        rw [hfst0]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hδ1k : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x))).toOrderHom k = 0 := by
          have hz : (SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x)).toOrderHom k = 0 :=
            Fin.eq_zero _
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x)).toOrderHom k) = 0
          rw [hz]; rfl
        change min _ _ = _
        rw [hδ1k]; exact min_eq_left (Fin.zero_le _)
      have hσ0 : (SSet.stdSimplex.σ (0 : Fin 2)).app U t.1 =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hne2 : (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 := h2 k
        change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t.1).toOrderHom k) = 0
        generalize hv : (SSet.stdSimplex.objEquiv t.1).toOrderHom k = v
        rw [hv] at hne2
        fin_cases v
        · rfl
        · rfl
        · exact absurd rfl hne2
      rw [hmin0, hσ0]
      have h1 := congrArg (fun φ ↦ φ.app U
        ((SSet.stdSimplex.δ (1 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)), x)) hev₀_eq
      rw [← h1]
      have h2' := congrArg (fun φ ↦ φ.app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), i.app U x)) hev'_zero
      change ev'.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)), i.app U x) =
        eA.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).app U x))
      rw [← hfst0]
      exact h2'
    · have h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 :=
        (horn21_mem_cases t).resolve_left h2
      change _ = if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _
      rw [dite_eq_right_of_eq_false (eq_false h2)]
      have hσf0 : (SSet.stdSimplex.σ (0 : Fin 2)).app U t.1 = factorAvoid0 t.1 h0 := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hne0 : (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 := h0 k
        apply Fin.ext
        change ((SimplexCategory.σ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv t.1).toOrderHom k)).val =
          ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val - 1
        generalize hv : (SSet.stdSimplex.objEquiv t.1).toOrderHom k = v
        rw [hv] at hne0
        fin_cases v
        · exact absurd rfl hne0
        · rfl
        · rfl
      rw [hσf0]
      exact (congrArg (fun φ ↦ φ.app U (factorAvoid0 t.1 h0, x)) hev₀_eq).symm
  let top := sq.isPushout.desc leg1 leg2 hcompat
  have hcommSq : CommSq top sq.ι (terminal.from A.obj) (terminal.from ((Δ[2] : SSet.{u}) ⊗ E')) :=
    ⟨terminal.hom_ext _ _⟩
  let H : (Δ[2] : SSet.{u}) ⊗ E' ⟶ A.obj := hcommSq.lift
  let R : (Δ[1] : SSet.{u}) ⊗ E' ⟶ A.obj := (SSet.stdSimplex.δ (1 : Fin 3) ▷ E') ≫ H
  have hR_E₀ : ((Δ[1] : SSet.{u}) ◁ i) ≫ R = ev₀ := by
    dsimp only [R]
    have hinl : ((Δ[2] : SSet.{u}) ◁ i) ≫ H = leg1 := by
      have h1 := congrArg (sq.inl ≫ ·) hcommSq.fac_left
      rw [← Category.assoc, sq.inl_ι, sq.isPushout.inl_desc] at h1
      exact h1
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hinl]
    dsimp only [leg1]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    have hδ1σ0 : (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom k)) =
        (SSet.stdSimplex.objEquiv s).toOrderHom k
      generalize hv : (SSet.stdSimplex.objEquiv s).toOrderHom k = v
      fin_cases v <;> rfl
    rw [hδ1σ0, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hR_zero : (SSet.stdSimplex.δ (1 : Fin 2) ▷ E') ≫ R =
      SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
        SSet.stdSimplex.isTerminalObj₀.from E' ≫
          SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
    dsimp only [R]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) :=
      SSet.Subcomplex.lift ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])) (by
        rintro ⟨⟨m⟩⟩ z ⟨w, rfl⟩
        refine (SSet.mem_horn_iff_notMem_range _ (1 : Fin 3)).2 ⟨2, by decide, ?_⟩
        rintro ⟨k, hk⟩
        have hw : (SSet.stdSimplex.objEquiv w).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv w).toOrderHom k)) = 2 at hk
        rw [hw] at hk; exact absurd hk (by decide))
    have hv0_j : v0 ≫ j = (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :=
      SSet.Subcomplex.lift_ι _ _
    rw [← hv0_j, MonoidalCategory.comp_whiskerRight, Category.assoc]
    have hinr : (j ▷ E') ≫ H = leg2 := by
      have h1 := congrArg (sq.inr ≫ ·) hcommSq.fac_left
      rw [← Category.assoc, sq.inr_ι, sq.isPushout.inr_desc] at h1
      exact h1
    rw [hinr]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
    have hv0_ne2 : ∀ k, (SSet.stdSimplex.objEquiv (v0.app U t).1).toOrderHom k ≠ 2 := by
      intro k hk
      have hz : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k)) = 2 at hk
      rw [hz] at hk; exact absurd hk (by decide)
    change leg2.app U (v0.app U t, x) = _
    change (if h : ∀ k, (SSet.stdSimplex.objEquiv (v0.app U t).1).toOrderHom k ≠ 2 then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hv0_ne2)]
    have hmin_eq : minDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid2 (v0.app U t).1 hv0_ne2) =
        (SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x) := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      have hf2z : (SSet.stdSimplex.objEquiv (factorAvoid2 (v0.app U t).1 hv0_ne2)).toOrderHom k = 0 := by
        apply Fin.ext
        have hz : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
        change ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k))).val = 0
        rw [hz]; rfl
      have hrz : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x))).toOrderHom k = 0 := by
        have hz : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k = 0 :=
          Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k) = 0
        rw [hz]; rfl
      change min _ _ = _
      rw [hf2z, hrz]; exact min_eq_right (Fin.zero_le _)
    rw [hmin_eq]
    have hcomp : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ eA =
        SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
      dsimp only [eA]
      rw [← Category.assoc, ← yonedaEquiv_symm_delta_fl]
    exact congrArg (fun φ ↦ φ.app U ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)) hcomp
  let rHom : E' ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    MonoidalClosed.curry R
  have hrHom_p : rHom ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from E' ≫ SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) := by
    have hinj : ∀ {f g : E' ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj},
        MonoidalClosed.uncurry f = MonoidalClosed.uncurry g → f = g := fun {f g} h ↦ by
      rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry g, h]
    apply hinj
    have hlhs : MonoidalClosed.uncurry (rHom ≫ p) =
        (SSet.stdSimplex.δ (1 : Fin 2) ▷ E') ≫ R := by
      rw [uncurry_comp_internalHomPrecomp]
      dsimp only [rHom]
      rw [MonoidalClosed.uncurry_curry]
    have hrhs : MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from E' ≫
          SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) =
        SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
          SSet.stdSimplex.isTerminalObj₀.from E' ≫
            SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
      change (((ihom.ev (Δ[0] : SSet.{u})).app A.obj).app U
        (t, (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x))) = _
      have ht : t = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _
      rw [ht]; rfl
    exact hlhs.trans (hR_zero.trans hrhs.symm)
  let r : E' ⟶ E₀ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E') rHom hrHom_p.symm
  refine ⟨r, ?_⟩
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    have hinj : ∀ {f g : E₀ ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj},
        MonoidalClosed.uncurry f = MonoidalClosed.uncurry g → f = g := fun {f g} h ↦ by
      rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry g, h]
    apply hinj
    dsimp only [rHom]
    change MonoidalClosed.uncurry (i ≫ MonoidalClosed.curry R) =
      MonoidalClosed.uncurry (pullback.snd _ p)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact hR_E₀

/-- **Unconditional strict source-fiber retraction for the pullback of `arrowDom`**. -/
theorem arrowDom_pullback_sourceFiber_retraction
    {B : SSet.{u}} (L : SSet.QCat.{u})
    (f : B ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj)
    (e : B _⦋1⦌) :
    let p := pullback.fst f
      (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p,
      sourceFiberIncl p e ≫ r = 𝟙 _ := by
  obtain ⟨r, hr⟩ := arrowDom_sourceFiber_retraction L (f.app (op ⦋1⦌) e)
  exact pullback_sourceFiber_retraction_of_base f _ e r hr

/-- **Unconditional strict target-fiber retraction for `arrowCod = internalHomPrecomp (δ 0) A.obj`**. -/
theorem arrowCod_targetFiber_retraction
    (A : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) p,
      targetFiberIncl p e ≫ r = 𝟙 _ := by
  have : SSet.Quasicategory A.obj := A.property
  let B := (ihom (Δ[0] : SSet.{u})).obj A.obj
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let E' := pullback (SSet.yonedaEquiv.symm e) p
  let E₁ := pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p
  let i : E₁ ⟶ E' := targetFiberIncl p e
  have hi : Mono i := by
    have hmonoδ0 : Mono (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      inferInstance
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply pullback.hom_ext
    · have h1 := congrArg (· ≫ pullback.fst (SSet.yonedaEquiv.symm e) p) hfg
      simp only [i, targetFiberIncl, Category.assoc, pullback.lift_fst] at h1
      rw [← Category.assoc, ← Category.assoc] at h1
      exact (cancel_mono (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).1 h1
    · have h2 := congrArg (· ≫ pullback.snd (SSet.yonedaEquiv.symm e) p) hfg
      simpa only [i, targetFiberIncl, Category.assoc, pullback.lift_snd] using h2
  let eA : (Δ[1] : SSet.{u}) ⟶ A.obj :=
    SSet.yonedaEquiv.symm e ≫ (ihomDeltaZeroIso A.obj).hom
  let ev' : (Δ[1] : SSet.{u}) ⊗ E' ⟶ A.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p)
  let ev₁ : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ A.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p)
  have hev₁_eq : ((Δ[1] : SSet.{u}) ◁ i) ≫ ev' = ev₁ := by
    dsimp only [ev', ev₁]
    rw [← MonoidalClosed.uncurry_natural_left]
    congr 1
    exact pullback.lift_snd _ _ _
  have hev'_one : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E') ≫ ev' =
      SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
        pullback.fst (SSet.yonedaEquiv.symm e) p ≫ eA := by
    dsimp only [ev', eA]
    have hcond : pullback.snd (SSet.yonedaEquiv.symm e) p ≫ p =
        pullback.fst (SSet.yonedaEquiv.symm e) p ≫ SSet.yonedaEquiv.symm e :=
      pullback.condition.symm
    have h1 := congrArg (fun φ ↦ MonoidalClosed.uncurry φ) hcond
    have hlhs : MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p ≫ p) =
        (SSet.stdSimplex.δ (0 : Fin 2) ▷ E') ≫
          MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p) := by
      exact uncurry_comp_internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) _
    have hrhs : MonoidalClosed.uncurry (pullback.fst (SSet.yonedaEquiv.symm e) p ≫
          SSet.yonedaEquiv.symm e) =
        SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
          pullback.fst (SSet.yonedaEquiv.symm e) p ≫
            SSet.yonedaEquiv.symm e ≫ (ihomDeltaZeroIso A.obj).hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
      change (((ihom.ev (Δ[0] : SSet.{u})).app A.obj).app U
        (t, (SSet.yonedaEquiv.symm e).app U ((pullback.fst _ p).app U x))) = _
      have ht : t = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _
      rw [ht]; rfl
    rw [← hlhs, h1, hrhs]
  let j : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
    (SSet.horn.{u} 2 (1 : Fin 3)).ι
  have hj_anod : SSet.innerAnodyneExtensions j :=
    SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hbox : SSet.innerAnodyneExtensions (Arrow.mk j □ Arrow.mk i).hom :=
    innerAnodyneCartesianPushoutProduct j i hj_anod hi
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j i
  have hsq_anod : SSet.innerAnodyneExtensions sq.ι := hbox
  have hA_inner : SSet.InnerFibration (terminal.from A.obj) := inferInstance
  have hlift : HasLiftingProperty sq.ι (terminal.from A.obj) :=
    hsq_anod _ hA_inner.mem
  let leg1 : (Δ[2] : SSet.{u}) ⊗ E₁ ⟶ A.obj :=
    (SSet.stdSimplex.σ (1 : Fin 2) ▷ E₁) ≫ ev₁
  have hoverlap : ∀ {U : SimplexCategoryᵒᵖ} (t : (SSet.horn.{u} 2 (1 : Fin 3)).obj U)
      (h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2)
      (h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0)
      (x : E'.obj U),
      ev'.app U (factorAvoid2 t.1 h2, x) =
      eA.app U (maxDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid0 t.1 h0)) := by
    intro U t h2 h0 x
    have ht1 : ∀ k, ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val = 1 := by
      intro k
      have hlt := ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).isLt
      have hne0 : ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val ≠ 0 := fun hv ↦
        h0 k (Fin.ext hv)
      have hne2 : ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val ≠ 2 := fun hv ↦
        h2 k (Fin.ext hv)
      dsimp only [SimplexCategory.len_mk] at hlt
      omega
    have hmax : maxDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid0 t.1 h0) = (pullback.fst (SSet.yonedaEquiv.symm e) p).app U x := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      have hf0 : (SSet.stdSimplex.objEquiv (factorAvoid0 t.1 h0)).toOrderHom k = 0 := by
        apply Fin.ext
        change ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val - 1 = 0
        rw [ht1 k]
      change max ((SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U x)).toOrderHom k)
        ((SSet.stdSimplex.objEquiv (factorAvoid0 t.1 h0)).toOrderHom k) = _
      rw [hf0]; exact max_eq_left (Fin.zero_le _)
    have hf2 : factorAvoid2 t.1 h2 =
        (SSet.stdSimplex.δ (0 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      apply Fin.ext
      change ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val = 1
      exact ht1 k
    rw [hmax, hf2]
    exact congrArg (fun φ ↦ φ.app U
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), x)) hev'_one
  let leg2 : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E' ⟶ A.obj :=
    { app := fun U ↦ TypeCat.ofHom fun q ↦
        if h2 : ∀ k, (SSet.stdSimplex.objEquiv q.1.1).toOrderHom k ≠ 2 then
          ev'.app U (factorAvoid2 q.1.1 h2, q.2)
        else
          eA.app U (maxDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U q.2,
            factorAvoid0 q.1.1 ((horn21_mem_cases q.1).resolve_left h2)))
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
        by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2
        · have h2' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 :=
            fun k ↦ h2 (φ.unop.toOrderHom k)
          change (if h : ∀ k, (SSet.stdSimplex.objEquiv
                (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 then _ else _) =
            A.obj.map φ (if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _)
          rw [dite_eq_left_of_eq_true (eq_true h2'), dite_eq_left_of_eq_true (eq_true h2)]
          exact congrArg (fun g ↦ g (factorAvoid2 t.1 h2, x)) (ev'.naturality φ)
        · have h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 :=
            (horn21_mem_cases t).resolve_left h2
          have h0' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 0 :=
            fun k ↦ h0 (φ.unop.toOrderHom k)
          change (if h : ∀ k, (SSet.stdSimplex.objEquiv
                (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2 then _ else _) =
            A.obj.map φ (if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _)
          rw [dite_eq_right_of_eq_false (eq_false h2)]
          by_cases h2' : ∀ k, (SSet.stdSimplex.objEquiv
              (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1)).toOrderHom k ≠ 2
          · rw [dite_eq_left_of_eq_true (eq_true h2')]
            change ev'.app V (factorAvoid2 (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1) h2',
                E'.map φ x) =
              A.obj.map φ (eA.app U (maxDeltaOne.app U
                ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid0 t.1 h0)))
            rw [hoverlap _ h2' h0']
            have hnat := congrArg (fun g ↦ g
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid0 t.1 h0))
              ((maxDeltaOne ≫ eA).naturality φ)
            have hfst := NatTrans.naturality_apply (pullback.fst (SSet.yonedaEquiv.symm e) p) φ x
            rw [hfst]
            exact hnat
          · rw [dite_eq_right_of_eq_false (eq_false h2')]
            change eA.app V (maxDeltaOne.app V
                ((pullback.fst (SSet.yonedaEquiv.symm e) p).app V (E'.map φ x),
                  factorAvoid0 (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ t).1) h0')) =
              A.obj.map φ (eA.app U (maxDeltaOne.app U
                ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid0 t.1 h0)))
            have hnat := congrArg (fun g ↦ g
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x, factorAvoid0 t.1 h0))
              ((maxDeltaOne ≫ eA).naturality φ)
            have hfst := NatTrans.naturality_apply (pullback.fst (SSet.yonedaEquiv.symm e) p) φ x
            rw [hfst]
            exact hnat }
  have hcompat : (j ▷ E₁) ≫ leg1 = ((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ◁ i) ≫ leg2 := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
    change ev₁.app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U t.1, x) =
      leg2.app U (t, i.app U x)
    have hfst1 : (pullback.fst (SSet.yonedaEquiv.symm e) p).app U (i.app U x) =
        (SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x) :=
      congrArg (fun φ ↦ φ.app U x)
        (pullback.lift_fst (pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2))
          (pullback.snd _ p) _)
    by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2
    · change _ = if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      have hσf2 : (SSet.stdSimplex.σ (1 : Fin 2)).app U t.1 = factorAvoid2 t.1 h2 := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hne2 : (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 := h2 k
        apply Fin.ext
        change ((SimplexCategory.σ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv t.1).toOrderHom k)).val =
          ((SSet.stdSimplex.objEquiv t.1).toOrderHom k).val
        generalize hv : (SSet.stdSimplex.objEquiv t.1).toOrderHom k = v
        rw [hv] at hne2
        fin_cases v
        · rfl
        · rfl
        · exact absurd rfl hne2
      rw [hσf2]
      exact (congrArg (fun φ ↦ φ.app U (factorAvoid2 t.1 h2, x)) hev₁_eq).symm
    · have h0 : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 :=
        (horn21_mem_cases t).resolve_left h2
      change _ = if h : ∀ k, (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 2 then _ else _
      rw [dite_eq_right_of_eq_false (eq_false h2)]
      have hmax1 : maxDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U (i.app U x),
          factorAvoid0 t.1 h0) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x) := by
        rw [hfst1]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hδ0k : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x))).toOrderHom k = 1 := by
          have hz : (SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x)).toOrderHom k = 0 :=
            Fin.eq_zero _
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x)).toOrderHom k) = 1
          rw [hz]; rfl
        change max _ _ = _
        rw [hδ0k]; exact max_eq_left (Fin.le_last _)
      have hσ1 : (SSet.stdSimplex.σ (1 : Fin 2)).app U t.1 =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k
        have hne0 : (SSet.stdSimplex.objEquiv t.1).toOrderHom k ≠ 0 := h0 k
        change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t.1).toOrderHom k) = 1
        generalize hv : (SSet.stdSimplex.objEquiv t.1).toOrderHom k = v
        rw [hv] at hne0
        fin_cases v
        · exact absurd rfl hne0
        · rfl
        · rfl
      rw [hmax1, hσ1]
      have h1 := congrArg (fun φ ↦ φ.app U
        ((SSet.stdSimplex.δ (0 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)), x)) hev₁_eq
      rw [← h1]
      have h2' := congrArg (fun φ ↦ φ.app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0), i.app U x)) hev'_one
      change ev'.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)), i.app U x) =
        eA.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p).app U x))
      rw [← hfst1]
      exact h2'
  let top := sq.isPushout.desc leg1 leg2 hcompat
  have hcommSq : CommSq top sq.ι (terminal.from A.obj) (terminal.from ((Δ[2] : SSet.{u}) ⊗ E')) :=
    ⟨terminal.hom_ext _ _⟩
  let H : (Δ[2] : SSet.{u}) ⊗ E' ⟶ A.obj := hcommSq.lift
  let R : (Δ[1] : SSet.{u}) ⊗ E' ⟶ A.obj := (SSet.stdSimplex.δ (1 : Fin 3) ▷ E') ≫ H
  have hR_E₁ : ((Δ[1] : SSet.{u}) ◁ i) ≫ R = ev₁ := by
    dsimp only [R]
    have hinl : ((Δ[2] : SSet.{u}) ◁ i) ≫ H = leg1 := by
      have h1 := congrArg (sq.inl ≫ ·) hcommSq.fac_left
      rw [← Category.assoc, sq.inl_ι, sq.isPushout.inl_desc] at h1
      exact h1
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hinl]
    dsimp only [leg1]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    have hδ1σ1 : (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv s).toOrderHom k)) =
        (SSet.stdSimplex.objEquiv s).toOrderHom k
      generalize hv : (SSet.stdSimplex.objEquiv s).toOrderHom k = v
      fin_cases v <;> rfl
    rw [hδ1σ1, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hR_one : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E') ≫ R =
      SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
        SSet.stdSimplex.isTerminalObj₀.from E' ≫
          SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
    dsimp only [R]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    let v2 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) :=
      SSet.Subcomplex.lift ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])) (by
        rintro ⟨⟨m⟩⟩ z ⟨w, rfl⟩
        refine (SSet.mem_horn_iff_notMem_range _ (1 : Fin 3)).2 ⟨0, by decide, ?_⟩
        rintro ⟨k, hk⟩
        have hw : (SSet.stdSimplex.objEquiv w).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
          ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv w).toOrderHom k)) = 0 at hk
        rw [hw] at hk; exact absurd hk (by decide))
    have hv2_j : v2 ≫ j = (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :=
      SSet.Subcomplex.lift_ι _ _
    rw [← hv2_j, MonoidalCategory.comp_whiskerRight, Category.assoc]
    have hinr : (j ▷ E') ≫ H = leg2 := by
      have h1 := congrArg (sq.inr ≫ ·) hcommSq.fac_left
      rw [← Category.assoc, sq.inr_ι, sq.isPushout.inr_desc] at h1
      exact h1
    rw [hinr]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
    have hv2_ne0 : ∀ k, (SSet.stdSimplex.objEquiv (v2.app U t).1).toOrderHom k ≠ 0 := by
      intro k hk
      have hz : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k)) = 0 at hk
      rw [hz] at hk; exact absurd hk (by decide)
    have hv2_eq2 : ∀ k, (SSet.stdSimplex.objEquiv (v2.app U t).1).toOrderHom k = 2 := by
      intro k
      have hz : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k)) = 2
      rw [hz]; rfl
    have hnot2 : ¬ ∀ k, (SSet.stdSimplex.objEquiv (v2.app U t).1).toOrderHom k ≠ 2 := by
      intro hall
      exact hall ⟨0, Nat.zero_lt_succ _⟩ (hv2_eq2 _)
    change leg2.app U (v2.app U t, x) = _
    change (if h : ∀ k, (SSet.stdSimplex.objEquiv (v2.app U t).1).toOrderHom k ≠ 2 then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hnot2)]
    have hmax_eq : maxDeltaOne.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x,
        factorAvoid0 (v2.app U t).1 hv2_ne0) =
        (SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x) := by
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext k
      have hf01 : (SSet.stdSimplex.objEquiv (factorAvoid0 (v2.app U t).1 hv2_ne0)).toOrderHom k = 1 := by
        apply Fin.ext
        change ((SSet.stdSimplex.objEquiv (v2.app U t).1).toOrderHom k).val - 1 = 1
        rw [hv2_eq2 k]; rfl
      have hr1 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x))).toOrderHom k = 1 := by
        have hz : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k = 0 :=
          Fin.eq_zero _
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k) = 1
        rw [hz]; rfl
      change max _ _ = _
      rw [hf01, hr1]; exact max_eq_right (Fin.le_last _)
    rw [hmax_eq]
    have hcomp : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ eA =
        SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
      dsimp only [eA]
      rw [← Category.assoc, ← yonedaEquiv_symm_delta_fl]
    exact congrArg (fun φ ↦ φ.app U ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)) hcomp
  let rHom : E' ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    MonoidalClosed.curry R
  have hrHom_p : rHom ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from E' ≫ SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) := by
    have hinj : ∀ {f g : E' ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj},
        MonoidalClosed.uncurry f = MonoidalClosed.uncurry g → f = g := fun {f g} h ↦ by
      rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry g, h]
    apply hinj
    have hlhs : MonoidalClosed.uncurry (rHom ≫ p) =
        (SSet.stdSimplex.δ (0 : Fin 2) ▷ E') ≫ R := by
      rw [uncurry_comp_internalHomPrecomp]
      dsimp only [rHom]
      rw [MonoidalClosed.uncurry_curry]
    have hrhs : MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from E' ≫
          SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) =
        SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E' ≫
          SSet.stdSimplex.isTerminalObj₀.from E' ≫
            SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) ≫ (ihomDeltaZeroIso A.obj).hom := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, x⟩
      change (((ihom.ev (Δ[0] : SSet.{u})).app A.obj).app U
        (t, (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)).app U
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x))) = _
      have ht : t = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) := by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _
      rw [ht]; rfl
    exact hlhs.trans (hR_one.trans hrhs.symm)
  let r : E' ⟶ E₁ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E') rHom hrHom_p.symm
  refine ⟨r, ?_⟩
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    have hinj : ∀ {f g : E₁ ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj},
        MonoidalClosed.uncurry f = MonoidalClosed.uncurry g → f = g := fun {f g} h ↦ by
      rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry g, h]
    apply hinj
    dsimp only [rHom]
    change MonoidalClosed.uncurry (i ≫ MonoidalClosed.curry R) =
      MonoidalClosed.uncurry (pullback.snd _ p)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact hR_E₁

/-- **Unconditional strict target-fiber retraction for the pullback of `arrowCod`**. -/
theorem arrowCod_pullback_targetFiber_retraction
    {B : SSet.{u}} (L : SSet.QCat.{u})
    (f : B ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj)
    (e : B _⦋1⦌) :
    let p := pullback.fst f
      (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p,
      targetFiberIncl p e ≫ r = 𝟙 _ := by
  obtain ⟨r, hr⟩ := arrowCod_targetFiber_retraction L (f.app (op ⦋1⦌) e)
  exact pullback_targetFiber_retraction_of_base f _ e r hr

end ArrowDomAndCodRetractions

/-! ## Section 3: Adjoint Horn-Extension Criteria from Anodyne & Equivalence Pullbacks -/

section AdjointHornExtensionCriteria

/-- General extension along a monomorphism `j : X ⟶ Y` into a quasicategory `Q` whenever
`functorQCatRestriction j Q` is a bicategorical equivalence. -/
theorem exists_extension_of_functorQCatRestriction_isBicategoricalEquivalence
    {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] (Q : SSet.QCat.{u})
    (hEquiv : IsBicategoricalEquivalence (functorQCatRestriction j Q))
    (f : X ⟶ Q.obj) :
    ∃ lHat : Y ⟶ Q.obj, j ≫ lHat = f := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hIsoFib : QCatIsofibration (functorQCatRestriction j Q).hom :=
    qcatIsofibration_functorQCatRestriction j Q
  have hSurj := surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    (functorQCatRestriction j Q).hom hIsoFib hEquiv
  let fVert : ((ihom X).obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom X).obj Q.obj) (MonoidalClosed.curry' f)
  obtain ⟨yVert, hy⟩ := hSurj fVert
  change (internalHomPrecomp j Q.obj).app (op ⦋0⦌) yVert = fVert at hy
  refine ⟨internalHomVertexMap Y Q.obj yVert, ?_⟩
  rw [← internalHomVertexMap_precomp j yVert, hy]
  unfold internalHomVertexMap fVert
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

/-- General extension along any `innerAnodyneExtensions` morphism `j : X ⟶ Y` into a
quasicategory `Q`. -/
theorem exists_extension_of_innerAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : SSet.innerAnodyneExtensions j) (Q : SSet.QCat.{u})
    (f : X ⟶ Q.obj) :
    ∃ lHat : Y ⟶ Q.obj, j ≫ lHat = f := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hA_inner : SSet.InnerFibration (terminal.from Q.obj) := inferInstance
  have hlift : HasLiftingProperty j (terminal.from Q.obj) := hj _ hA_inner.mem
  have hsq : CommSq f j (terminal.from Q.obj) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨hsq.lift, hsq.fac_left⟩

/-- Canonical pasting isomorphism `pullback ι (pullback.fst g (pullback.fst f p)) ≅
pullback ι (pullback.fst (g ≫ f) p)`. -/
def pullbackHornPasteIso
    {E B A K : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B)
    {n : ℕ} (ι : K ⟶ (Δ[n + 2] : SSet.{u})) (g : (Δ[n + 2] : SSet.{u}) ⟶ A) :
    pullback ι (pullback.fst g (pullback.fst f p)) ≅
      pullback ι (pullback.fst (g ≫ f) p) where
  hom := pullback.lift
    (pullback.fst ι (pullback.fst g (pullback.fst f p)))
    (pullback.lift
      (pullback.snd ι (pullback.fst g (pullback.fst f p)) ≫ pullback.fst g (pullback.fst f p))
      (pullback.snd ι (pullback.fst g (pullback.fst f p)) ≫
        pullback.snd g (pullback.fst f p) ≫ pullback.snd f p)
      (by
        rw [Category.assoc, ← Category.assoc (pullback.fst g (pullback.fst f p)),
          pullback.condition, Category.assoc, pullback.condition,
          Category.assoc, Category.assoc]))
    (by rw [pullback.lift_fst, pullback.condition])
  inv := pullback.lift
    (pullback.fst ι (pullback.fst (g ≫ f) p))
    (pullback.lift
      (pullback.snd ι (pullback.fst (g ≫ f) p) ≫ pullback.fst (g ≫ f) p)
      (pullback.lift
        (pullback.snd ι (pullback.fst (g ≫ f) p) ≫ pullback.fst (g ≫ f) p ≫ g)
        (pullback.snd ι (pullback.fst (g ≫ f) p) ≫ pullback.snd (g ≫ f) p)
        (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]))
      (by rw [pullback.lift_fst, Category.assoc]))
    (by rw [pullback.lift_fst, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp
      · apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, Category.id_comp]
          rw [pullback.condition]
        · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext <;> simp

/-- **Pullback-pasting transfer of adjoint horn extensions**:
for any horn inclusion `ι : K ⟶ Δ[n + 2]`, if a map `φ` on the horn-pullback extends along
the pullback of `ι` along `p` over `g ≫ f`, then it extends along the pullback of `ι` along
`pullback.fst f p` over `g`. -/
theorem exists_pullback_horn_extension_of_base
    {E B A K : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B) (Q : SSet.{u})
    {n : ℕ} (ι : K ⟶ (Δ[n + 2] : SSet.{u})) (g : (Δ[n + 2] : SSet.{u}) ⟶ A)
    (φ : pullback ι (pullback.fst g (pullback.fst f p)) ⟶ Q)
    (hbase : ∃ lBase : pullback (g ≫ f) p ⟶ Q,
      pullback.snd ι (pullback.fst (g ≫ f) p) ≫ lBase =
        (pullbackHornPasteIso f p ι g).inv ≫ φ) :
    ∃ lHat : pullback g (pullback.fst f p) ⟶ Q,
      pullback.snd ι (pullback.fst g (pullback.fst f p)) ≫ lHat = φ := by
  obtain ⟨lBase, hlBase⟩ := hbase
  let isoG : pullback g (pullback.fst f p) ≅ pullback (g ≫ f) p :=
    (pullbackCompIso p g f).symm
  refine ⟨isoG.hom ≫ lBase, ?_⟩
  have hnat : pullback.snd ι (pullback.fst g (pullback.fst f p)) ≫ isoG.hom =
      (pullbackHornPasteIso f p ι g).hom ≫ pullback.snd ι (pullback.fst (g ≫ f) p) := by
    apply pullback.hom_ext <;> simp [isoG, pullbackCompIso, pullbackHornPasteIso]
  rw [← Category.assoc, hnat, Category.assoc, hlBase, Iso.hom_inv_id_assoc]

end AdjointHornExtensionCriteria

/-! ## Section 4: Pullback Transfer of Fiber Retractions for Roof Projections -/

section RoofAndEndpointRetractions

/-- Pullback-pasting transfer of target-fiber retractions for `underSliceLeftRoofRightEval`
along any functor `ell : A ⟶ L`. -/
theorem underSliceLeftRoofRightEval_pullback_targetFiber_retraction_of_base
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (e : A.obj _⦋1⦌)
    (r : pullback (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) e))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e)))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (hr : targetFiberIncl
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (ell.hom.app (op ⦋1⦌) e) ≫ r = 𝟙 _) :
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    ∃ r' : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e)) p₂,
      targetFiberIncl p₂ e ≫ r' = 𝟙 _ :=
  pullback_targetFiber_retraction_of_base ell.hom _ e r hr

/-- Pullback-pasting transfer of source-fiber retractions for `overSliceRightRoofLeftEval`
along any functor `ell : A ⟶ L`. -/
theorem overSliceRightRoofLeftEval_pullback_sourceFiber_retraction_of_base
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (e : A.obj _⦋1⦌)
    (r : pullback (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) e))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e)))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (hr : sourceFiberIncl
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (ell.hom.app (op ⦋1⦌) e) ≫ r = 𝟙 _) :
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    ∃ r' : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e)) p₂,
      sourceFiberIncl p₂ e ≫ r' = 𝟙 _ :=
  pullback_sourceFiber_retraction_of_base ell.hom _ e r hr

end RoofAndEndpointRetractions

/-! ## Section 5: Groupoidification `hfib` Infrastructure for Left-Roof & Right-Roof Fibers -/

section FiberwiseGroupoidification

private lemma isBicategoricalEquivalence_of_iso_lrfl {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-- If `f : X ⟶ Y` is a bicategorical equivalence and every `1`-simplex in `X` is an equivalence,
then every `1`-simplex in `Y` is an equivalence. -/
theorem allEdgesEquiv_of_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} (f : X ⟶ Y) (hf : IsBicategoricalEquivalence f)
    (hX : ∀ e : X.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    ∀ e : Y.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : (SSet.hoFunctor.map f.hom).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hf
  let E := (SSet.hoFunctor.map f.hom).toFunctor.asEquivalence
  intro e
  let m := edgeHomotopyClass (SSet.Edge.mk' e)
  have hInvIso : IsIso (E.inverse.map m) := by
    obtain ⟨a, ha⟩ := SSet.Truncated.HomotopyCategory.mk_surjective
      (E.inverse.obj (homotopyObject (Y.obj.δ (1 : Fin 2) e)))
    obtain ⟨b, hb⟩ := SSet.Truncated.HomotopyCategory.mk_surjective
      (E.inverse.obj (homotopyObject (Y.obj.δ (0 : Fin 2) e)))
    let m' : homotopyObject a ⟶ homotopyObject b :=
      eqToHom ha ≫ E.inverse.map m ≫ eqToHom hb.symm
    obtain ⟨eTr, heTr⟩ := homotopyCategory_homMk_surjective_of_quasicategory m'
    have hIso' : IsIso m' := by
      rw [← heTr]
      exact edgeIsEquivalence_of_edge_eq (SSet.Edge.ofTruncated eTr)
        (SSet.Edge.mk' (SSet.Edge.ofTruncated eTr).edge) rfl
        (hX (SSet.Edge.ofTruncated eTr).edge)
    have hEq : E.inverse.map m = eqToHom ha.symm ≫ m' ≫ eqToHom hb := by
      simp [m']
    rw [hEq]
    infer_instance
  exact isIso_of_reflects_iso m E.inverse

/-- **Unconditional fiberwise identification of the target fiber of `underSliceLeftRoof` with the
left mapping space `pullback (endpointVertex L.obj y) (edgeSourceFiberTarget L.obj xL)`**. -/
theorem edgeSourceFiberToUnderSliceLeftRoof_fiber_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (xL y : L.obj _⦋0⦌) :
    have : SSet.Quasicategory L.obj := L.property
    let pE := edgeSourceFiberTarget L.obj xL
    let pU := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL
    let f := edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pE) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pE
        (qcatIsofibration_of_leftFibration pE)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pU) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pU
        (underSliceLeftRoofRightEval_qcatIsofibration L xL)).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pE) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pE)
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pU) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pU)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex L.obj y) pE)
          (pullback.snd (endpointVertex L.obj y) pE ≫ f)
          (by
            rw [Category.assoc,
              edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj) xL,
              pullback.condition])) :
        (⟨pullback (endpointVertex L.obj y) pE, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj y) pU, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have hf_eq := edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence L xL
  let pE := edgeSourceFiberTarget L.obj xL
  let pU := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL
  let f := edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL
  have hcomm : f ≫ pU = pE :=
    edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj) xL
  have : SSet.InnerFibration pE := (qcatIsofibration_of_leftFibration pE).innerFibration
  have : SSet.Quasicategory (edgeSourceFiber L.obj xL) :=
    SSet.quasicategory_of_innerFibration pE
  have : SSet.InnerFibration pU := (underSliceLeftRoofRightEval_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) xL) :=
    SSet.quasicategory_of_innerFibration pU
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback (endpointVertex L.obj y) pE)
    (IsPullback.of_hasPullback (endpointVertex L.obj y) pU)
    (qcatIsofibration_of_leftFibration pE)
    (underSliceLeftRoofRightEval_qcatIsofibration L xL)
    (𝟙 (Δ[0] : SSet.{u})) f (𝟙 L.obj)
    (by simp) (by simpa using hcomm)
    (isBicategoricalEquivalence_id ⟨(Δ[0] : SSet.{u}), inferInstance⟩)
    hf_eq
    (isBicategoricalEquivalence_id L)
  dsimp only
  convert hres using 1
  apply ObjectProperty.hom_ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ _ =
      (IsPullback.of_hasPullback (endpointVertex L.obj y) pU).lift _ _ _ ≫ _
    rw [pullback.lift_fst, IsPullback.lift_fst, Category.comp_id]
  · change pullback.lift _ _ _ ≫ _ =
      (IsPullback.of_hasPullback (endpointVertex L.obj y) pU).lift _ _ _ ≫ _
    rw [pullback.lift_snd, IsPullback.lift_snd]

/-- **Unconditional dual fiberwise identification of the target fiber of `overSliceRightRoof` with
the right mapping space `pullback (endpointVertex L.obj y) (edgeTargetFiberSource L.obj xL)`**. -/
theorem edgeTargetFiberToOverSliceRightRoof_fiber_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (xL y : L.obj _⦋0⦌) :
    have : SSet.Quasicategory L.obj := L.property
    let pE := edgeTargetFiberSource L.obj xL
    let pO := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL
    let f := edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pE) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pE
        (edgeTargetFiberSource_qcatIsofibration L xL)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pO) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pO
        (overSliceRightRoofLeftEval_qcatIsofibration L xL)).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pE) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pE)
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pO) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pO)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex L.obj y) pE)
          (pullback.snd (endpointVertex L.obj y) pE ≫ f)
          (by
            rw [Category.assoc,
              edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj) xL,
              pullback.condition])) :
        (⟨pullback (endpointVertex L.obj y) pE, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj y) pO, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have hf_eq := edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence L xL
  let pE := edgeTargetFiberSource L.obj xL
  let pO := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL
  let f := edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL
  have hcomm : f ≫ pO = pE :=
    edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj) xL
  have : SSet.InnerFibration pE := (edgeTargetFiberSource_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (edgeTargetFiber L.obj xL) :=
    SSet.quasicategory_of_innerFibration pE
  have : SSet.InnerFibration pO := (overSliceRightRoofLeftEval_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) xL) :=
    SSet.quasicategory_of_innerFibration pO
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback (endpointVertex L.obj y) pE)
    (IsPullback.of_hasPullback (endpointVertex L.obj y) pO)
    (edgeTargetFiberSource_qcatIsofibration L xL)
    (overSliceRightRoofLeftEval_qcatIsofibration L xL)
    (𝟙 (Δ[0] : SSet.{u})) f (𝟙 L.obj)
    (by simp) (by simpa using hcomm)
    (isBicategoricalEquivalence_id ⟨(Δ[0] : SSet.{u}), inferInstance⟩)
    hf_eq
    (isBicategoricalEquivalence_id L)
  dsimp only
  convert hres using 1
  apply ObjectProperty.hom_ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ _ =
      (IsPullback.of_hasPullback (endpointVertex L.obj y) pO).lift _ _ _ ≫ _
    rw [pullback.lift_fst, IsPullback.lift_fst, Category.comp_id]
  · change pullback.lift _ _ _ ≫ _ =
      (IsPullback.of_hasPullback (endpointVertex L.obj y) pO).lift _ _ _ ≫ _
    rw [pullback.lift_snd, IsPullback.lift_snd]

/-- Every `1`-simplex in the fiber of `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL`
over any vertex `y : L.obj _⦋0⦌` is an equivalence in that fiber. -/
theorem underSliceLeftRoofFiberL_allEdgesEquiv
    (L : SSet.QCat.{u}) (xL y : L.obj _⦋0⦌) :
    let pL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pL) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pL
        (underSliceLeftRoofRightEval_qcatIsofibration L xL)).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pL) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pL)
    ∀ e : (pullback (endpointVertex L.obj y) pL) _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) := by
  have : SSet.Quasicategory L.obj := L.property
  let pE := edgeSourceFiberTarget L.obj xL
  have : LeftFibration (pullback.fst (endpointVertex L.obj y) pE) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex L.obj y) pE)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pE) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pE
      (qcatIsofibration_of_leftFibration pE)).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pE) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pE)
  have hEq := edgeSourceFiberToUnderSliceLeftRoof_fiber_isBicategoricalEquivalence L xL y
  refine allEdgesEquiv_of_isBicategoricalEquivalence _ hEq (fun e ↦ ?_)
  exact LeftFibration.edgeIsEquivalence_of_map
    (pullback.fst (endpointVertex L.obj y) pE) (SSet.Edge.mk' e)
    (edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _)
      (edgeIsEquivalence_id _))

/-- Dual: every `1`-simplex in the fiber of
`overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL` over any vertex `y : L.obj _⦋0⦌`
is an equivalence in that fiber. -/
theorem overSliceRightRoofFiberL_allEdgesEquiv
    (L : SSet.QCat.{u}) (xL y : L.obj _⦋0⦌) :
    let pL := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL
    have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pL) :=
      (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pL
        (overSliceRightRoofLeftEval_qcatIsofibration L xL)).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pL) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pL)
    ∀ e : (pullback (endpointVertex L.obj y) pL) _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) := by
  have : SSet.Quasicategory L.obj := L.property
  let pE := edgeTargetFiberSource L.obj xL
  have : RightFibration pE := edgeTargetFiberSource_rightFibration L.obj xL
  have : RightFibration (pullback.fst (endpointVertex L.obj y) pE) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex L.obj y) pE)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj y) pE) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj y) pE
      (edgeTargetFiberSource_qcatIsofibration L xL)).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj y) pE) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex L.obj y) pE)
  have hEq := edgeTargetFiberToOverSliceRightRoof_fiber_isBicategoricalEquivalence L xL y
  refine allEdgesEquiv_of_isBicategoricalEquivalence _ hEq (fun e ↦ ?_)
  exact RightFibration.edgeIsEquivalence_of_map
    (pullback.fst (endpointVertex L.obj y) pE) (SSet.Edge.mk' e)
    (edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (by
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext k; exact Fin.eq_zero _)
      (edgeIsEquivalence_id _))

/-- **Target-equivalence 2-out-of-3 for `MappingQuasicategoryLocalizationProperty` at any
marking `W`** (in particular `allEdges X`). -/
theorem mappingLocalization_iff_of_bicategoricalEquivalence_right
    {X Y Z : SSet.QCat.{u}} (W : EdgeMarking X.obj) (g : X ⟶ Y) (h : Y ⟶ Z)
    (hh : IsBicategoricalEquivalence h) :
    MappingQuasicategoryLocalizationProperty W g ↔
      MappingQuasicategoryLocalizationProperty W (g ≫ h) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory Z.obj := Z.property
  have hInvIff : InvertsMarkedEdges W g.hom ↔ InvertsMarkedEdges W (g ≫ h).hom := by
    constructor
    · intro hg e he
      exact edgeIsEquivalence_of_edge_eq _ (((SSet.Edge.mk' e).map g.hom).map h.hom) rfl
        ((hg e he).map h.hom)
    · intro hgh e he
      have : (SSet.hoFunctor.map h.hom).toFunctor.IsEquivalence :=
        IsBicategoricalEquivalence.hoFunctor_isEquivalence hh
      have hmap : EdgeIsEquivalence (((SSet.Edge.mk' e).map g.hom).map h.hom) :=
        edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e).map (g ≫ h).hom) rfl (hgh e he)
      have : IsIso ((SSet.hoFunctor.map h.hom).toFunctor.map
          (edgeHomotopyClass ((SSet.Edge.mk' e).map g.hom))) := hmap
      exact isIso_of_reflects_iso _ (SSet.hoFunctor.map h.hom).toFunctor
  constructor
  · intro hg
    refine ⟨hInvIff.1 hg.1, fun Q ↦ ?_⟩
    have : SSet.Quasicategory Q.obj := Q.property
    have hgData := (hg.2 Q).some
    have hgQ : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W g.hom Q.obj hg.1) :
          internalHomQCat Y.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory W Q.obj)) := by
      convert hgData.isEquivalence using 1
      apply ObjectProperty.hom_ext
      apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
      exact (internalHomPrecompToRelative_comp_inclusion W g.hom Q.obj hg.1).trans
        hgData.comparison_comp_inclusion.symm
    have hhQ : IsBicategoricalEquivalence (functorQCatRestriction h.hom Q) :=
      internalHomPrecomp_isBicategoricalEquivalence hh Q
    have hcomp : IsBicategoricalEquivalence
        (functorQCatRestriction h.hom Q ≫
          (ObjectProperty.homMk (internalHomPrecompToRelative W g.hom Q.obj hg.1) :
            internalHomQCat Y.obj Q.obj inferInstance ⟶
              relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory W Q.obj))) :=
      hhQ.comp hgQ
    have hEq : functorQCatRestriction h.hom Q ≫
        (ObjectProperty.homMk (internalHomPrecompToRelative W g.hom Q.obj hg.1) :
          internalHomQCat Y.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory W Q.obj)) =
        ObjectProperty.homMk (internalHomPrecompToRelative W (g ≫ h).hom Q.obj (hInvIff.1 hg.1)) := by
      apply ObjectProperty.hom_ext
      apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
      change (internalHomPrecomp h.hom Q.obj ≫
        internalHomPrecompToRelative W g.hom Q.obj hg.1) ≫ (relativeInternalHom W Q.obj).ι =
        internalHomPrecompToRelative W (g ≫ h).hom Q.obj (hInvIff.1 hg.1) ≫
          (relativeInternalHom W Q.obj).ι
      rw [Category.assoc, internalHomPrecompToRelative_comp_inclusion,
        internalHomPrecompToRelative_comp_inclusion]
      change internalHomPrecomp h.hom Q.obj ≫ internalHomPrecomp g.hom Q.obj =
        internalHomPrecomp (g.hom ≫ h.hom) Q.obj
      exact (internalHomPrecomp_comp g.hom h.hom Q.obj).symm
    rw [hEq] at hcomp
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W (g ≫ h) Q (hInvIff.1 hg.1)
      inferInstance hcomp⟩
  · intro hgh
    refine ⟨hInvIff.2 hgh.1, fun Q ↦ ?_⟩
    have : SSet.Quasicategory Q.obj := Q.property
    have hghData := (hgh.2 Q).some
    have hghQ : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W (g ≫ h).hom Q.obj hgh.1) :
          internalHomQCat Z.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory W Q.obj)) := by
      convert hghData.isEquivalence using 1
      apply ObjectProperty.hom_ext
      apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
      exact (internalHomPrecompToRelative_comp_inclusion W (g ≫ h).hom Q.obj hgh.1).trans
        hghData.comparison_comp_inclusion.symm
    have hhQ : IsBicategoricalEquivalence (functorQCatRestriction h.hom Q) :=
      internalHomPrecomp_isBicategoricalEquivalence hh Q
    have hEq : functorQCatRestriction h.hom Q ≫
        (ObjectProperty.homMk (internalHomPrecompToRelative W g.hom Q.obj (hInvIff.2 hgh.1)) :
          internalHomQCat Y.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W Q.obj (relativeInternalHom_quasicategory W Q.obj)) =
        ObjectProperty.homMk (internalHomPrecompToRelative W (g ≫ h).hom Q.obj hgh.1) := by
      apply ObjectProperty.hom_ext
      apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
      change (internalHomPrecomp h.hom Q.obj ≫
        internalHomPrecompToRelative W g.hom Q.obj (hInvIff.2 hgh.1)) ≫
          (relativeInternalHom W Q.obj).ι =
        internalHomPrecompToRelative W (g ≫ h).hom Q.obj hgh.1 ≫
          (relativeInternalHom W Q.obj).ι
      rw [Category.assoc, internalHomPrecompToRelative_comp_inclusion,
        internalHomPrecompToRelative_comp_inclusion]
      change internalHomPrecomp h.hom Q.obj ≫ internalHomPrecomp g.hom Q.obj =
        internalHomPrecomp (g.hom ≫ h.hom) Q.obj
      exact (internalHomPrecomp_comp g.hom h.hom Q.obj).symm
    rw [← hEq] at hghQ
    have hgQ := IsBicategoricalEquivalence.of_comp_left hhQ hghQ
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W g Q (hInvIff.2 hgh.1)
      inferInstance hgQ⟩

/-- **Unconditional `InvertsMarkedEdges` at `allEdges` for any map into a quasicategory whose
edges are all equivalences**. -/
theorem invertsMarkedEdges_allEdges_of_allEdgesEquiv
    {X Y : SSet.QCat.{u}} (f : X ⟶ Y)
    (hY : ∀ e : Y.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    InvertsMarkedEdges (allEdges X.obj) f.hom :=
  fun e _ ↦ edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (f.hom.app (op ⦋1⦌) e)) rfl
    (hY (f.hom.app (op ⦋1⦌) e))

/-- **Unconditional `InvertsMarkedEdges` at `allEdges`** for the fiber map
`underSliceLeftRoof(A, W_sat, x)_b ⟶ underSliceLeftRoofPullback(ell, x)_b`. -/
theorem underSliceLeftRoofFiberMap_inverts_allEdges
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    InvertsMarkedEdges
      (allEdges (pullback (endpointVertex A.obj b) p₁))
      (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
        (pullback.snd (endpointVertex A.obj b) p₁ ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
        (by
          rw [Category.assoc]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
            dsimp only [underSliceLeftRoofToRightPullback, p₂, p₁]
            exact pullback.lift_fst _ _ _
          rw [hφ, pullback.condition])) := by
  dsimp only
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
  let pL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  let p₂ := pullback.fst ell.hom pL
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
      (qcatIsofibration_pullback_fst _ _
        (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  let isoFib : pullback (endpointVertex A.obj b) p₂ ≅
      pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL :=
    { hom := pullback.lift
        (pullback.fst _ p₂)
        (pullback.snd _ p₂ ≫ pullback.snd ell.hom pL)
        (by rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      inv := pullback.lift
        (pullback.fst _ pL)
        (pullback.lift (pullback.fst _ pL ≫ endpointVertex A.obj b) (pullback.snd _ pL)
          (by rw [Category.assoc, hcomp, pullback.condition]))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  intro e _
  let e' := (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
    (pullback.snd (endpointVertex A.obj b) p₁ ≫
      underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x)
    (by
      rw [Category.assoc]
      have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
        dsimp only [underSliceLeftRoofToRightPullback, p₂, p₁]
        exact pullback.lift_fst _ _ _
      rw [hφ, pullback.condition])).app (op ⦋1⦌) e
  have heL := underSliceLeftRoofFiberL_allEdgesEquiv L
    (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)
    (isoFib.hom.app (op ⦋1⦌) e')
  exact edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' (isoFib.hom.app (op ⦋1⦌) e')).map isoFib.inv)
    (by
      dsimp only; change e' = (isoFib.hom ≫ isoFib.inv).app (op ⦋1⦌) e'
      rw [isoFib.hom_inv_id]; rfl)
    (heL.map isoFib.inv)

/-- **Unconditional dual `InvertsMarkedEdges` at `allEdges`** for the fiber map
`overSliceRightRoof(A, W_sat, x)_b ⟶ overSliceRightRoofPullback(ell, x)_b`. -/
theorem overSliceRightRoofFiberMap_inverts_allEdges
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    InvertsMarkedEdges
      (allEdges (pullback (endpointVertex A.obj b) p₁))
      (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
        (pullback.snd (endpointVertex A.obj b) p₁ ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
        (by
          rw [Category.assoc]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
            dsimp only [overSliceRightRoofToLeftPullback, p₂, p₁]
            exact pullback.lift_fst _ _ _
          rw [hφ, pullback.condition])) := by
  dsimp only
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
  let pL := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  let p₂ := pullback.fst ell.hom pL
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
      (qcatIsofibration_pullback_fst _ _
        (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  let isoFib : pullback (endpointVertex A.obj b) p₂ ≅
      pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL :=
    { hom := pullback.lift
        (pullback.fst _ p₂)
        (pullback.snd _ p₂ ≫ pullback.snd ell.hom pL)
        (by rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
      inv := pullback.lift
        (pullback.fst _ pL)
        (pullback.lift (pullback.fst _ pL ≫ endpointVertex A.obj b) (pullback.snd _ pL)
          (by rw [Category.assoc, hcomp, pullback.condition]))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  intro e _
  let e' := (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
    (pullback.snd (endpointVertex A.obj b) p₁ ≫
      overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x)
    (by
      rw [Category.assoc]
      have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
        dsimp only [overSliceRightRoofToLeftPullback, p₂, p₁]
        exact pullback.lift_fst _ _ _
      rw [hφ, pullback.condition])).app (op ⦋1⦌) e
  have heL := overSliceRightRoofFiberL_allEdgesEquiv L
    (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)
    (isoFib.hom.app (op ⦋1⦌) e')
  exact edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' (isoFib.hom.app (op ⦋1⦌) e')).map isoFib.inv)
    (by
      dsimp only; change e' = (isoFib.hom ≫ isoFib.inv).app (op ⦋1⦌) e'
      rw [isoFib.hom_inv_id]; rfl)
    (heL.map isoFib.inv)

/-- **Wave-51 groupoidification plug-in (left-roof / under-slice)**:
to prove `MappingQuasicategoryLocalizationProperty (allEdges _)` for the fiber map
`underSliceLeftRoof(A, W_sat, x)_b ⟶ underSliceLeftRoofPullback(ell, x)_b` (the `hfib` input
of `underSliceLeftRoof_hfib_of_allEdges_localization`), it suffices to exhibit a map
`g : underSliceLeftRoof(A, W_sat, x)_b ⟶ Map_L(ell x, ell b)` into the left mapping space
`pullback (endpointVertex L.obj (ell b)) (edgeSourceFiberTarget L.obj (ell x))` that is an
`allEdges`-localization (groupoidification) and commutes with the canonical fiberwise equivalence
`Map_L(ell x, ell b) ≃ underSliceLeftRoof(L, Equiv, ell x)_{ell b} ≅ underSliceLeftRoofPullback(ell, x)_b`. -/
theorem underSliceLeftRoof_allEdges_hfib_of_leftMappingSpace_groupoidification
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hQCatFibA : SSet.Quasicategory
      (pullback (endpointVertex A.obj b)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
    (g : (⟨pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x), hQCatFibA⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_of_leftFibration _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hgLoc : MappingQuasicategoryLocalizationProperty
      (allEdges (pullback (endpointVertex A.obj b)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))) g)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (allEdges (pullback (endpointVertex A.obj b) p₁))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
              dsimp only [underSliceLeftRoofToRightPullback, p₂, p₁]
              exact pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, hQCatFibA⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
  let pL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  let p₂ := pullback.fst ell.hom pL
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
      (qcatIsofibration_pullback_fst _ _
        (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  let isoFib : (⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (pullback.lift
        (pullback.fst _ p₂)
        (pullback.snd _ p₂ ≫ pullback.snd ell.hom pL)
        (by rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc]))
      inv := ObjectProperty.homMk (pullback.lift
        (pullback.fst _ pL)
        (pullback.lift (pullback.fst _ pL ≫ endpointVertex A.obj b) (pullback.snd _ pL)
          (by rw [Category.assoc, hcomp, pullback.condition]))
        (by rw [pullback.lift_fst]))
      hom_inv_id := by
        apply ObjectProperty.hom_ext; apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫
                pullback.snd _ p₂ ≫ pullback.fst ell.hom pL =
              𝟙 _ ≫ pullback.snd _ p₂ ≫ pullback.fst ell.hom pL
            rw [Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply ObjectProperty.hom_ext; apply pullback.hom_ext <;> simp }
  have hEquivFib := edgeSourceFiberToUnderSliceLeftRoof_fiber_isBicategoricalEquivalence L
    (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)
  have hLocComp := (mappingLocalization_iff_of_bicategoricalEquivalence_right
    (allEdges _) g _ hEquivFib).1 hgLoc
  refine (mappingLocalization_iff_of_bicategoricalEquivalence_right
    (allEdges _) _ isoFib.hom (isBicategoricalEquivalence_of_iso_lrfl isoFib)).2 ?_
  convert hLocComp using 1
  apply ObjectProperty.hom_ext
  change pullback.lift _ _ _ ≫ pullback.lift _ _ _ = g.hom ≫ pullback.lift _ _ _
  rw [hcomm]
  dsimp only [p₁, p₂, pL]
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- **Dual Wave-51 groupoidification plug-in (right-roof / over-slice)**:
to prove `MappingQuasicategoryLocalizationProperty (allEdges _)` for the fiber map
`overSliceRightRoof(A, W_sat, x)_b ⟶ overSliceRightRoofPullback(ell, x)_b`, it suffices to
exhibit an `allEdges`-localization `g : overSliceRightRoof(A, W_sat, x)_b ⟶ Map_L(ell b, ell x)`
commuting with the canonical fiberwise equivalence
`Map_L(ell b, ell x) ≃ overSliceRightRoof(L, Equiv, ell x)_{ell b} ≅ overSliceRightRoofPullback(ell, x)_b`. -/
theorem overSliceRightRoof_allEdges_hfib_of_rightMappingSpace_groupoidification
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hQCatFibA : SSet.Quasicategory
      (pullback (endpointVertex A.obj b)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
    (g : (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x), hQCatFibA⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hgLoc : MappingQuasicategoryLocalizationProperty
      (allEdges (pullback (endpointVertex A.obj b)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))) g)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (allEdges (pullback (endpointVertex A.obj b) p₁))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := by
              dsimp only [overSliceRightRoofToLeftPullback, p₂, p₁]
              exact pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, hQCatFibA⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
  let pL := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  let p₂ := pullback.fst ell.hom pL
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
      (qcatIsofibration_pullback_fst _ _
        (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  let isoFib : (⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (pullback.lift
        (pullback.fst _ p₂)
        (pullback.snd _ p₂ ≫ pullback.snd ell.hom pL)
        (by rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc]))
      inv := ObjectProperty.homMk (pullback.lift
        (pullback.fst _ pL)
        (pullback.lift (pullback.fst _ pL ≫ endpointVertex A.obj b) (pullback.snd _ pL)
          (by rw [Category.assoc, hcomp, pullback.condition]))
        (by rw [pullback.lift_fst]))
      hom_inv_id := by
        apply ObjectProperty.hom_ext; apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫
                pullback.snd _ p₂ ≫ pullback.fst ell.hom pL =
              𝟙 _ ≫ pullback.snd _ p₂ ≫ pullback.fst ell.hom pL
            rw [Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, Category.id_comp]
            exact pullback.condition
          · simp
      inv_hom_id := by apply ObjectProperty.hom_ext; apply pullback.hom_ext <;> simp }
  have hEquivFib := edgeTargetFiberToOverSliceRightRoof_fiber_isBicategoricalEquivalence L
    (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)
  have hLocComp := (mappingLocalization_iff_of_bicategoricalEquivalence_right
    (allEdges _) g _ hEquivFib).1 hgLoc
  refine (mappingLocalization_iff_of_bicategoricalEquivalence_right
    (allEdges _) _ isoFib.hom (isBicategoricalEquivalence_of_iso_lrfl isoFib)).2 ?_
  convert hLocComp using 1
  apply ObjectProperty.hom_ext
  change pullback.lift _ _ _ ≫ pullback.lift _ _ _ = g.hom ≫ pullback.lift _ _ _
  rw [hcomm]
  dsimp only [p₁, p₂, pL]
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_snd_assoc]

end FiberwiseGroupoidification

/-! ## Section 6: Direct `QCatMarkedCartesianLifts` Wiring & Directed Homotopy-Retract Groupoidification -/

section DirectedHomotopyRetractGroupoidification

/-- `MarkedCartesianLifts.allEdgesMarking X` and `allEdges X` coincide definitionally. -/
lemma allEdgesMarking_eq_allEdges (X : SSet.{u}) :
    MarkedCartesianLifts.allEdgesMarking X = allEdges X := rfl

set_option maxHeartbeats 800000 in
/-- **Unconditional general groupoidification theorem for directed homotopy retracts**:
if `f : X ⟶ K` is a morphism of quasicategories whose target `K` has all `1`-simplices as
equivalences (i.e., `K` is a Kan complex / `∞`-groupoid), `r : K ⟶ X` is a section (`r ≫ f = 𝟙 K`),
and there is ANY directed simplicial homotopy `H : Δ[1] ⊗ X.obj ⟶ X.obj` between `𝟙 X.obj` and
`f.hom ≫ r.hom` (in either direction: reflective `𝟙 X ⟶ f ≫ r` or coreflective `f ≫ r ⟶ 𝟙 X`),
then `f` is a mapping quasicategory localization at `allEdgesMarking X.obj` (groupoidification). -/
theorem allEdges_localization_of_directed_homotopy_retract
    {X K : SSet.QCat.{u}} (f : X ⟶ K)
    (hK : ∀ e : K.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e))
    (r : K ⟶ X) (hrf : r ≫ f = 𝟙 K)
    (hHom :
      (∃ (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ X.obj),
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = 𝟙 X.obj ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H =
          f.hom ≫ r.hom) ∨
      (∃ (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ X.obj),
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H =
          f.hom ≫ r.hom ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = 𝟙 X.obj)) :
    MappingQuasicategoryLocalizationProperty (MarkedCartesianLifts.allEdgesMarking X.obj) f := by
  rw [allEdgesMarking_eq_allEdges]
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory K.obj := K.property
  have hfInv : InvertsMarkedEdges (allEdges X.obj) f.hom :=
    invertsMarkedEdges_allEdges_of_allEdgesEquiv f hK
  refine ⟨hfInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  let R : SSet.QCat.{u} :=
    relativeInternalHomQCat (allEdges X.obj) Q.obj (relativeInternalHom_quasicategory _ _)
  let FK : SSet.QCat.{u} := internalHomQCat K.obj Q.obj inferInstance
  let ι : R.obj ⟶ (ihom X.obj).obj Q.obj := (relativeInternalHom (allEdges X.obj) Q.obj).ι
  let F : FK ⟶ R := ObjectProperty.homMk (internalHomPrecompToRelative (allEdges X.obj) f.hom Q.obj hfInv)
  let G : R ⟶ FK := ObjectProperty.homMk (ι ≫ internalHomPrecomp r.hom Q.obj)
  have hFG : F ≫ G = 𝟙 FK := by
    apply ObjectProperty.hom_ext
    change internalHomPrecompToRelative (allEdges X.obj) f.hom Q.obj hfInv ≫
      (ι ≫ internalHomPrecomp r.hom Q.obj) = 𝟙 _
    rw [← Category.assoc, internalHomPrecompToRelative_comp_inclusion]
    have hrf' : r.hom ≫ f.hom = 𝟙 K.obj := congrArg (fun m : K ⟶ K ↦ m.hom) hrf
    change internalHomPrecomp f.hom Q.obj ≫ internalHomPrecomp r.hom Q.obj = 𝟙 _
    rw [internalHomPrecomp_comp, hrf']
    change (MonoidalClosed.pre (𝟙 K.obj)).app Q.obj = 𝟙 _
    rw [MonoidalClosed.pre_id]; rfl
  -- Helper: given any homotopy `H : Δ[1] ⊗ X ⟶ X` with endpoints `g₀, g₁ : X ⟶ X` both in
  -- `{𝟙 X, f ≫ r}`, lift the induced homotopy `Δ[1] ⊗ R ⟶ R` and show its vertex components
  -- are equivalences in `R`.
  have mkHomotopy :
      ∀ (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ X.obj) (g₀ g₁ : R ⟶ R),
        (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = 𝟙 X.obj ∧
            g₀ = 𝟙 R ∨
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H =
            f.hom ≫ r.hom ∧ g₀ = G ≫ F) →
        (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = 𝟙 X.obj ∧
            g₁ = 𝟙 R ∨
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H =
            f.hom ≫ r.hom ∧ g₁ = G ≫ F) →
        ∃ (Θ : (Δ[1] : SSet.{u}) ⊗ R.obj ⟶ R.obj),
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 R.obj) ≫ Θ = g₀.hom ∧
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 R.obj) ≫ Θ = g₁.hom ∧
          ∀ v : R.obj _⦋0⦌, EdgeIsEquivalence (SSet.Edge.mk'
            (Θ.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v))) := by
    intro H g₀ g₁ hg₀ hg₁
    let Θ_amb : (Δ[1] : SSet.{u}) ⊗ R.obj ⟶ (ihom X.obj).obj Q.obj :=
      MonoidalClosed.curry
        ((α_ X.obj (Δ[1] : SSet.{u}) R.obj).inv ≫
          ((β_ X.obj (Δ[1] : SSet.{u})).hom ▷ R.obj) ≫
          (H ▷ R.obj) ≫ (X.obj ◁ ι) ≫ (ihom.ev X.obj).app Q.obj)
    -- Evaluating `Θ_amb` at vertex `t : Δ[1] _⦋0⦌` gives `ι ≫ internalHomPrecomp (H_t) Q.obj`.
    have hΘ_at_pt : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : X.obj ⟶ X.obj),
        CartesianMonoidalCategory.lift (SSet.const t) (𝟙 X.obj) ≫ H = k →
        CartesianMonoidalCategory.lift (SSet.const t) (𝟙 R.obj) ≫ Θ_amb =
          ι ≫ internalHomPrecomp k Q.obj := by
      intro t k hk
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [Θ_amb]
      rw [MonoidalClosed.uncurry_curry]
      have hpre : MonoidalClosed.uncurry (ι ≫ internalHomPrecomp k Q.obj) =
          (k ▷ R.obj) ≫ (X.obj ◁ ι) ≫ (ihom.ev X.obj).app Q.obj := by
        rw [uncurry_comp_internalHomPrecomp, MonoidalClosed.uncurry_eq]
      rw [hpre]
      rw [← hk, MonoidalCategory.comp_whiskerRight]
      simp only [← Category.assoc]
      refine congrArg (fun m ↦ m ≫ (H ▷ R.obj) ≫ (X.obj ◁ ι) ≫ (ihom.ev X.obj).app Q.obj) ?_
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
    have hGF_ι : (G ≫ F).hom ≫ ι = ι ≫ internalHomPrecomp (f.hom ≫ r.hom) Q.obj := by
      change (ι ≫ internalHomPrecomp r.hom Q.obj) ≫
        internalHomPrecompToRelative (allEdges X.obj) f.hom Q.obj hfInv ≫ ι = _
      rw [Category.assoc, internalHomPrecompToRelative_comp_inclusion]
      rw [← internalHomPrecomp_comp]
    have hidPre : internalHomPrecomp (𝟙 X.obj) Q.obj = 𝟙 _ := by
      change (MonoidalClosed.pre (𝟙 X.obj)).app Q.obj = 𝟙 _
      rw [MonoidalClosed.pre_id]; rfl
    have hΘ0_amb : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 R.obj) ≫ Θ_amb =
        g₀.hom ≫ ι := by
      rcases hg₀ with ⟨hH0, rfl⟩ | ⟨hH0, rfl⟩
      · rw [hΘ_at_pt _ _ hH0, hidPre, Category.comp_id]; exact (Category.id_comp ι).symm
      · rw [hΘ_at_pt _ _ hH0, ← hGF_ι]
    have hΘ1_amb : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 R.obj) ≫ Θ_amb =
        g₁.hom ≫ ι := by
      rcases hg₁ with ⟨hH1, rfl⟩ | ⟨hH1, rfl⟩
      · rw [hΘ_at_pt _ _ hH1, hidPre, Category.comp_id]; exact (Category.id_comp ι).symm
      · rw [hΘ_at_pt _ _ hH1, ← hGF_ι]
    -- `Θ_amb` lands in the full subcomplex `R = relativeInternalHom (allEdges X.obj) Q.obj`.
    have hrange : SSet.Subcomplex.range Θ_amb ≤ relativeInternalHom (allEdges X.obj) Q.obj := by
      rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
      dsimp only [relativeInternalHom]
      rw [mem_fullSubcomplexOnVertices_iff]
      intro i
      rw [← NatTrans.naturality_apply Θ_amb (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x]
      let y : ((Δ[1] : SSet.{u}) ⊗ R.obj).obj (op ⦋0⦌) :=
        ((Δ[1] : SSet.{u}) ⊗ R.obj).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x
      let t₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := y.1
      let v₀ : R.obj _⦋0⦌ := y.2
      change InvertsMarkedEdges (allEdges X.obj)
        (internalHomVertexMap X.obj Q.obj (Θ_amb.app (op ⦋0⦌) (t₀, v₀)))
      have ht_cases : t₀ = stdSimplex1Vertex0 ∨ t₀ = stdSimplex1Vertex1 := by
        have hlt : ((SSet.stdSimplex.objEquiv t₀).toOrderHom 0).val < 2 :=
          ((SSet.stdSimplex.objEquiv t₀).toOrderHom 0).isLt
        have hval : ((SSet.stdSimplex.objEquiv t₀).toOrderHom 0).val = 0 ∨
            ((SSet.stdSimplex.objEquiv t₀).toOrderHom 0).val = 1 := by omega
        rcases hval with h0v | h1v
        · left; apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext a; fin_cases a; exact Fin.ext h0v
        · right; apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext a; fin_cases a; exact Fin.ext h1v
      rcases ht_cases with ht0 | ht1
      · rw [ht0]
        have hpt : Θ_amb.app (op ⦋0⦌) (stdSimplex1Vertex0, v₀) =
            (g₀.hom ≫ ι).app (op ⦋0⦌) v₀ := by
          have := congrArg (fun m ↦ m.app (op ⦋0⦌) v₀) hΘ0_amb
          exact this
        rw [hpt]
        exact (mem_relativeInternalHom_zero_iff (allEdges X.obj) Q.obj _).1 (g₀.hom.app (op ⦋0⦌) v₀).2
      · rw [ht1]
        have hpt : Θ_amb.app (op ⦋0⦌) (stdSimplex1Vertex1, v₀) =
            (g₁.hom ≫ ι).app (op ⦋0⦌) v₀ := by
          have := congrArg (fun m ↦ m.app (op ⦋0⦌) v₀) hΘ1_amb
          exact this
        rw [hpt]
        exact (mem_relativeInternalHom_zero_iff (allEdges X.obj) Q.obj _).1 (g₁.hom.app (op ⦋0⦌) v₀).2
    let Θ : (Δ[1] : SSet.{u}) ⊗ R.obj ⟶ R.obj := SSet.Subcomplex.lift Θ_amb hrange
    have hΘι : Θ ≫ ι = Θ_amb := SSet.Subcomplex.lift_ι Θ_amb hrange
    refine ⟨Θ, ?_, ?_, ?_⟩
    · apply (cancel_mono ι).1; rw [Category.assoc, hΘι]; exact hΘ0_amb
    · apply (cancel_mono ι).1; rw [Category.assoc, hΘι]; exact hΘ1_amb
    · intro v
      rw [fullSubcomplexOnVertices_edgeIsEquivalence_iff]
      let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Q.obj :=
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫ Θ_amb
      have heSimp : SSet.yonedaEquiv eMap =
          ι.app (op ⦋1⦌) (Θ.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)) := by
        have : (Θ ≫ ι).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) =
          Θ_amb.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :=
          congrArg (fun m : (Δ[1] : SSet.{u}) ⊗ R.obj ⟶ (ihom X.obj).obj Q.obj ↦
            m.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)) hΘι
        exact this.symm
      let srcF : X ⟶ Q := ObjectProperty.homMk
        (internalHomVertexMap X.obj Q.obj (((ihom X.obj).obj Q.obj).δ (1 : Fin 2) (SSet.yonedaEquiv eMap)))
      let tgtF : X ⟶ Q := ObjectProperty.homMk
        (internalHomVertexMap X.obj Q.obj (((ihom X.obj).obj Q.obj).δ (0 : Fin 2) (SSet.yonedaEquiv eMap)))
      have hsrcEq : ((ihom X.obj).obj Q.obj).δ (1 : Fin 2) (SSet.yonedaEquiv eMap) =
          SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' srcF.hom) := by
        change _ = SSet.unitHomEquiv ((ihom X.obj).obj Q.obj)
          (MonoidalClosed.curry' (MonoidalClosed.uncurry' _))
        rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
      have htgtEq : ((ihom X.obj).obj Q.obj).δ (0 : Fin 2) (SSet.yonedaEquiv eMap) =
          SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' tgtF.hom) := by
        change _ = SSet.unitHomEquiv ((ihom X.obj).obj Q.obj)
          (MonoidalClosed.curry' (MonoidalClosed.uncurry' _))
        rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
      let eAmb : SSet.Edge
          (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' srcF.hom))
          (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' tgtF.hom)) :=
        SSet.Edge.mk (SSet.yonedaEquiv eMap) hsrcEq htgtEq
      refine edgeIsEquivalence_of_edge_eq
        ((SSet.Edge.mk' (Θ.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v))).map ι)
        eAmb heSimp.symm ?_
      refine internalHomPointwiseEquivalence eAmb fun x ↦ ?_
      have hFvInv : InvertsMarkedEdges (allEdges X.obj) (internalHomVertexMap X.obj Q.obj v.1) :=
        (mem_relativeInternalHom_zero_iff (allEdges X.obj) Q.obj v.1).1 v.2
      have hEvalEq : (internalHomEdgeApp eAmb x).edge =
          (internalHomVertexMap X.obj Q.obj v.1).app (op ⦋1⦌)
            (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)) := by
        have hApp : (internalHomEdgeApp eAmb x).edge =
            (internalHomEvaluationAtVertex X.obj Q.obj x).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) := by
          simp [internalHomEdgeApp, eAmb]
        rw [hApp, ← SSet.yonedaEquiv_comp]
        have hev : eMap ≫ internalHomEvaluationAtVertex X.obj Q.obj x =
            CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫
              H ≫ internalHomVertexMap X.obj Q.obj v.1 := by
          unfold internalHomEvaluationAtVertex eMap Θ_amb
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
          have hcur : (X.obj.unitHomEquiv.symm x ⊗ₘ 𝟙 ((ihom X.obj).obj Q.obj)) =
              (X.obj.unitHomEquiv.symm x ▷ ((ihom X.obj).obj Q.obj)) :=
            MonoidalCategory.tensorHom_id _ _
          rw [hcur]
          let fEv : X.obj ⊗ ((Δ[1] : SSet.{u}) ⊗ R.obj) ⟶ Q.obj :=
            (α_ X.obj (Δ[1] : SSet.{u}) R.obj).inv ≫
              ((β_ X.obj (Δ[1] : SSet.{u})).hom ▷ R.obj) ≫
              (H ▷ R.obj) ≫ (X.obj ◁ ι) ≫ (ihom.ev X.obj).app Q.obj
          have h1' : (𝟙_ SSet.{u} ◁ (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫
              MonoidalClosed.curry fEv)) ≫
              (X.obj.unitHomEquiv.symm x ▷ ((ihom X.obj).obj Q.obj)) ≫
              (ihom.ev X.obj).app Q.obj =
            (X.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
              (X.obj ◁ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v)) ≫
              fEv := by
            have hexch : (𝟙_ SSet.{u} ◁ (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫
                MonoidalClosed.curry fEv)) ≫ (X.obj.unitHomEquiv.symm x ▷ ((ihom X.obj).obj Q.obj)) =
              (X.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
                (X.obj ◁ (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫
                  MonoidalClosed.curry fEv)) :=
              (MonoidalCategory.whisker_exchange (X.obj.unitHomEquiv.symm x)
                (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) ≫
                  MonoidalClosed.curry fEv)).symm
            rw [← Category.assoc, hexch, Category.assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          rw [h1']; dsimp only [fEv]
          unfold internalHomVertexMap MonoidalClosed.uncurry'
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc, ← Category.assoc, ← Category.assoc]
          -- Both sides evaluate `(ihom.ev X.obj).app Q.obj` on `(H(t, x), v.1)`.
          simp only [Category.assoc]
          have hmid : (λ_ (Δ[1] : SSet.{u})).inv ≫
              (X.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
              (X.obj ◁ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v)) ≫
              (α_ X.obj (Δ[1] : SSet.{u}) R.obj).inv ≫
              ((β_ X.obj (Δ[1] : SSet.{u})).hom ▷ R.obj) ≫
              (H ▷ R.obj) ≫ (X.obj ◁ ι) =
            CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H ≫
              (ρ_ X.obj).inv ≫ (X.obj ◁ ((ihom X.obj).obj Q.obj).unitHomEquiv.symm v.1) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
              change H.app U (t, (X.obj.unitHomEquiv.symm x).app U PUnit.unit) =
                H.app U (t, X.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x)
              rfl
            · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
              change ι.app U (R.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op v) =
                ((ihom X.obj).obj Q.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v.1
              rfl
          rw [MonoidalClosed.uncurry_eq]
          simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev X.obj).app Q.obj) hmid
        rw [hev]; rfl
      exact edgeIsEquivalence_of_edge_eq (internalHomEdgeApp eAmb x)
        ((SSet.Edge.mk' (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))).map
            (internalHomVertexMap X.obj Q.obj v.1))
        hEvalEq (hFvInv _ trivial)
  have hF_eq : IsBicategoricalEquivalence F := by
    refine (isBicategoricalEquivalence_of_equivHomotopyRetract F G hFG ?_).1
    rcases hHom with ⟨H, h0, h1⟩ | ⟨H, h0, h1⟩
    · exact Or.inl (mkHomotopy H (𝟙 R) (G ≫ F) (Or.inl ⟨h0, rfl⟩) (Or.inr ⟨h1, rfl⟩))
    · exact Or.inr (mkHomotopy H (G ≫ F) (𝟙 R) (Or.inr ⟨h0, rfl⟩) (Or.inl ⟨h1, rfl⟩))
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical (allEdges X.obj) f Q hfInv
    inferInstance hF_eq⟩

/-- **Direct `QCatMarkedCartesianLifts` wiring for `hfib` (left-roof / under-slice)**:
reduces the exact `hfib` hypothesis of
`underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence` directly to a
groupoidification map `g : underSliceLeftRoof(A, W_sat, x)_b ⟶ Map_L(ell x, ell b)`. -/
theorem underSliceLeftRoof_hfib_of_leftMappingSpace_groupoidification
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (g : (⟨pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_of_leftFibration _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hgLoc : MappingQuasicategoryLocalizationProperty
      (MarkedCartesianLifts.allEdgesMarking (pullback (endpointVertex A.obj b)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))) g)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.underSliceLeftRoof_hfib_of_allEdges_localization ell x b ?_
  exact underSliceLeftRoof_allEdges_hfib_of_leftMappingSpace_groupoidification ell x b _ g hgLoc hcomm

/-- **Dual direct `QCatMarkedCartesianLifts` wiring for `hfib` (right-roof / over-slice)**:
reduces the exact `hfib` hypothesis of
`overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence` directly to a
groupoidification map `g : overSliceRightRoof(A, W_sat, x)_b ⟶ Map_L(ell b, ell x)`. -/
theorem overSliceRightRoof_hfib_of_rightMappingSpace_groupoidification
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (g : (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hgLoc : MappingQuasicategoryLocalizationProperty
      (MarkedCartesianLifts.allEdgesMarking (pullback (endpointVertex A.obj b)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))) g)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.overSliceRightRoof_hfib_of_allEdges_localization ell x b ?_
  exact overSliceRightRoof_allEdges_hfib_of_rightMappingSpace_groupoidification ell x b _ g hgLoc hcomm

end DirectedHomotopyRetractGroupoidification

end LeftRoofFiberLocalization
end Infinity
end LeanLCAExactChallenge
