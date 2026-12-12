/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveLeftExtractionRetract
import LeanLCAExactChallenge.Infinity.EndpointFiberCounitSection

/-! # Higher-dimensional mapping-space equivalence for homotopy coherent nerves

This module advances `coherentArrowRightMappingSpaceMap C` for a simplicial category `C`
(and in particular a Kan-enriched simplicial category `C`):
- establishes general `n`-dimensional simplicial naturality `rightMappingSpaceSimplex_map`
  and the non-cone identity / composition-factorization laws for `rightMappingSpaceSimplex C`;
- decomposes every `2`-simplex of `rightMappingSpace (SimplicialNerve C) x y` into an upper
  and lower triangle in `X ⟶[SSet] Y` sharing a common diagonal;
- proves that `SSet.hoFunctor.map (coherentArrowRightMappingSpaceMap C)` is a strict
  isomorphism in `Cat` (hence an equivalence of homotopy categories and a bijection on `π₀`),
  without even requiring Kan enrichment;
- for quasicategory-enriched (in particular Kan-enriched) `C`, proves exact `∂Δ[2]` boundary lifting
  (`coherentArrowRightMappingSpaceMap_exists_boundary_lift_two` and
  `coherentArrowRightMappingSpaceMap_boundary_two_lift`) via inner `3`-horn fills;
- packages the mapping-cylinder RLP reduction to
  `IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory HomotopicalAlgebra
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

section GeneralSimplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

/-! ## Section 1: Simplicial naturality and factorization of `rightMappingSpaceSimplex` -/

private theorem yonedaEquiv_stdSimplex_map_comp' {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (g : SSet.stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ g) = X.map f.op (SSet.yonedaEquiv g) := by
  have hnat := ConcreteCategory.congr_hom (g.naturality f.op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  have hstep :
      (SSet.stdSimplex.map f).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.obj n).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) := by
    change ULift.up (𝟙 m ≫ f) = ULift.up (f ≫ 𝟙 n)
    simp
  change g.app (op m) ((SSet.stdSimplex.map f).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    X.map f.op (g.app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
  rw [hstep]
  exact hnat

/-- Unpacking a simplex of `rightMappingSpace (SimplicialNerve C)` commutes with all simplicial
structure maps via `finalAdjoinHom`. -/
theorem rightMappingSpaceSimplex_map {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightMappingSpaceSimplex C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) =
      (CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f).op
        (rightMappingSpaceSimplex C z) := by
  let u_n := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) z
  let u_m := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app (op (SimplexCategory.mk m))
      ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)
  have hu : u_m = (overSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C Y)).map f.op u_n := by
    have hnat := ConcreteCategory.congr_hom
      ((rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).naturality f.op) z
    simpa only [u_m, u_n, NatTrans.comp_app, ConcreteCategory.comp_apply] using hnat
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let ψ_n := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀)
    (SSet.yonedaEquiv.symm (SSet.opObjEquiv u_n))
  let ψ_m := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[m] : SSet.{u}) a₀)
    (SSet.yonedaEquiv.symm (SSet.opObjEquiv u_m))
  have hop_u :
      SSet.yonedaEquiv.symm (SSet.opObjEquiv u_m) =
        SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
          SSet.yonedaEquiv.symm (SSet.opObjEquiv u_n) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp', Equiv.apply_symm_apply]
    rw [hu]
    exact SSet.op_map _ f.op u_n
  let j_n : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    forgetAugmentation.{u}.map ψ_n.1
  let j_m : simplicialJoin (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    forgetAugmentation.{u}.map ψ_m.1
  have hψ :
      j_m =
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.rev.map f)) ≫
          j_n := by
    have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F G a₀
      (SSet.stdSimplex.map (SimplexCategory.rev.map f))
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv u_n))
    have hψ' : ψ_m.1 =
        ((relativeDaySliceOverMapFixedBaseEquiv F G (Δ[m] : SSet.{u}) a₀)
          (SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
            SSet.yonedaEquiv.symm (SSet.opObjEquiv u_n))).1 :=
      congrArg Subtype.val
        (congrArg (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[m] : SSet.{u}) a₀) hop_u)
    have hmap := congrArg forgetAugmentation.{u}.map (hψ'.trans hpre)
    rw [Functor.map_comp] at hmap
    refine hmap.trans ?_
    congr 1
    · unfold augmentedDayTensorLeft simplicialJoinMap
      rw [CategoryTheory.Functor.map_id]
      rfl
  have hiso :
      (rightConeUnderStdSimplexIso m).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.rev.map f)) =
        SSet.stdSimplex.map (SimplexCategory.rev.map (finalAdjoinHom f)) ≫
          (rightConeUnderStdSimplexIso n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact rightConeUnderStdSimplexIso_map f.op
  unfold rightMappingSpaceSimplex
  change SSet.opObjEquiv (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso m).inv ≫ j_m)) =
    (CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f).op
      (SSet.opObjEquiv (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso n).inv ≫ j_n)))
  rw [hψ, ← Category.assoc, hiso, Category.assoc, yonedaEquiv_stdSimplex_map_comp']
  have hrev_inv :
      SimplexCategory.rev.map (SimplexCategory.rev.map (finalAdjoinHom f)) =
        finalAdjoinHom f := by
    apply SimplexCategory.Hom.ext
    ext i
    change (((finalAdjoinHom f).toOrderHom i.rev.rev).rev.rev).val =
      ((finalAdjoinHom f).toOrderHom i).val
    rw [Fin.rev_rev, Fin.rev_rev]
  change SSet.opObjEquiv
      ((CategoryTheory.SimplicialNerve C).op.map
        (SimplexCategory.rev.map (finalAdjoinHom f)).op
        (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso n).inv ≫ j_n))) = _
  rw [SSet.op_map]
  change (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.rev.map (SimplexCategory.rev.map (finalAdjoinHom f))).op _ = _
  rw [hrev_inv]
  rfl

/-- Raw extraction is a left inverse to `coherentArrowRightMappingSpaceMap C` in every dimension. -/
theorem rightMappingSpaceRawExtraction_forward {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceRawExtraction C
        ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h) = h := by
  dsimp only [rightMappingSpaceRawExtraction]
  have hfor := rightMappingSpaceSimplex_forward C h
  apply eq_of_heq
  have h1 :
      HEq
        ((eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (rightMappingSpaceSimplex_obj_castSucc C
            ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h) 0)
          (rightMappingSpaceSimplex_obj_last C
            ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h)))).app
          (op (SimplexCategory.mk n))
          (((rightMappingSpaceSimplex C
            ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h)).map
            (extractionFirst.{u} n) (extractionLast.{u} n)).app
              (op (SimplexCategory.mk n)) (extractionPathSimplex n)))
        (((rightMappingSpaceSimplex C
          ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h)).map
          (extractionFirst.{u} n) (extractionLast.{u} n)).app
            (op (SimplexCategory.mk n)) (extractionPathSimplex n)) := by
    have heq_app : ∀ {A B : SSet.{u}} (e : A = B) (k : SimplexCategoryᵒᵖ) (x : A.obj k),
        HEq ((eqToHom e).app k x) x := by
      rintro A _ rfl _ _; rfl
    exact heq_app _ _ _
  have h2 :
      HEq
        (((rightMappingSpaceSimplex C
          ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h)).map
          (extractionFirst.{u} n) (extractionLast.{u} n)).app
            (op (SimplexCategory.mk n)) (extractionPathSimplex n))
        (((coherentArrowRightConeSimplex C h).map
          (extractionFirst.{u} n) (extractionLast.{u} n)).app
            (op (SimplexCategory.mk n)) (extractionPathSimplex n)) := by
    rw [hfor]
  exact h1.trans (h2.trans (rightConeExtraction_heq C h))

private theorem eqToHom_app_heq' {A B : SSet.{u}} (e : A = B) (k : SimplexCategoryᵒᵖ)
    (x : A.obj k) : HEq ((eqToHom e).app k x) x := by
  subst e; rfl

private theorem map_app_heq_of_obj_eq' {α : Type u} [LinearOrder α]
    (F : CategoryTheory.EnrichedFunctor SSet (CategoryTheory.SimplicialThickening α) C)
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U)
    (hp : HEq p₁ p₂) :
    HEq ((F.map x₁ y₁).app U p₁) ((F.map x₂ y₂).app U p₂) := by
  subst hx; subst hy
  cases eq_of_heq hp
  rfl

private theorem path_nerve_heq_of_obj_eq {α : Type u} [LinearOrder α]
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U)
    (hI : ∀ a : Fin (U.unop.len + 1), (p₁.obj a).I = (p₂.obj a).I) :
    HEq p₁ p₂ := by
  subst hx; subst hy
  exact heq_of_eq (CategoryTheory.Functor.ext
    (fun a ↦ CategoryTheory.SimplicialThickening.Path.ext (hI a))
    (fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _))

private theorem subsingleton_path_heq' {α : Type u} [LinearOrder α]
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) [Subsingleton (x₂ ⟶ y₂)]
    (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U) :
    HEq p₁ p₂ := by
  subst hx; subst hy
  exact heq_of_eq (CategoryTheory.Functor.ext
    (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _))

/-- Every morphism between non-cone vertices of `rightMappingSpaceSimplex C z` is constant at
the enriched identity `eId SSet X`. -/
theorem rightMappingSpaceSimplex_map_nonCone_eq_eId {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (i j : Fin (n + 1)) (U : SimplexCategoryᵒᵖ)
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj U) :
    HEq
      (((rightMappingSpaceSimplex C z).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))).app U p)
      ((CategoryTheory.eId SSet X).app U PUnit.unit) := by
  let σ := rightMappingSpaceSimplex C z
  have hface := rightMappingSpaceSimplex_last_face C z
  let i' : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 1))) :=
    CategoryTheory.SimplicialThickening.mk (ULift.up i)
  let j' : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 1))) :=
    CategoryTheory.SimplicialThickening.mk (ULift.up j)
  let G := CategoryTheory.SimplicialThickening.functor
    (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap
  have hGi : G.obj i' = CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) := by
    change CategoryTheory.SimplicialThickening.mk
      (ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i)) = _
    simp [SimplexCategory.δ, Fin.succAbove_last]
  have hGj : G.obj j' = CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc) := by
    change CategoryTheory.SimplicialThickening.mk
      (ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom j)) = _
    simp [SimplexCategory.δ, Fin.succAbove_last]
  have hmem_lt : ∀ (P : CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶
      CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
      (k : ULift.{u, 0} (Fin (n + 2))), k ∈ P.I → k.down ≠ Fin.last (n + 1) := by
    intro P k hk hlast
    have hle : k ≤ ULift.up j.castSucc := P.le_right k hk
    have hle' : k.down.val ≤ j.val := hle
    rw [hlast] at hle'
    simp only [Fin.val_last] at hle'
    omega
  let pullPath :
      (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶
        CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)) →
      (i' ⟶ j') := fun P ↦
    { I := {k : ULift.{u, 0} (Fin (n + 1)) | ULift.up k.down.castSucc ∈ P.I}
      left := P.left
      right := P.right
      left_le := fun k hk ↦ P.left_le (ULift.up k.down.castSucc) hk
      le_right := fun k hk ↦ P.le_right (ULift.up k.down.castSucc) hk }
  let q : (i' ⟶[SSet] j').obj U :=
    { obj := fun a ↦ pullPath (p.obj a)
      map := fun {a b} f ↦ ⟨⟨⟨fun k hk ↦ (p.map f).1.1.1 hk⟩⟩⟩
      map_id := fun _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
      map_comp := fun _ _ ↦
        (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _ }
  have hGq_heq :
      HEq
        ((CategoryTheory.nerveMap
          (CategoryTheory.SimplicialThickening.functorMap
            (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap i' j')).app U q)
        p := by
    apply path_nerve_heq_of_obj_eq hGi hGj U
    intro a
    ext k
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : ULift.up t.down.castSucc ∈ (p.obj a).I := ht
      have hsucc : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap t =
          ULift.up t.down.castSucc := by
        apply ULift.ext
        simp [SimplexCategory.δ, Fin.succAbove_last]
      rw [hsucc]
      exact ht'
    · intro hk
      have hne : k.down ≠ Fin.last (n + 1) := hmem_lt (p.obj a) k hk
      refine ⟨ULift.up (k.down.castPred hne), ?_, ?_⟩
      · change ULift.up (k.down.castPred hne).castSucc ∈ (p.obj a).I
        simpa using hk
      · apply ULift.ext
        simp [SimplexCategory.δ, Fin.succAbove_last]
  have hL :
      HEq
        ((((CategoryTheory.SimplicialNerve C).map
            (SimplexCategory.δ (Fin.last (n + 1))).op σ).map i' j').app U q)
        ((σ.map
          (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
          (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))).app U p) := by
    exact map_app_heq_of_obj_eq' C σ hGi hGj U _ p hGq_heq
  have hmap_heq :
      HEq
        ((((CategoryTheory.SimplicialNerve C).map
            (SimplexCategory.δ (Fin.last (n + 1))).op σ).map i' j').app U q)
        ((((SSet.const (coherentNerveVertex C X)).app
            (op (SimplexCategory.mk n)) (zeroSimplex n)).map i' j').app U q) := by
    rw [hface]
  have hR :
      HEq
        ((((SSet.const (coherentNerveVertex C X)).app
            (op (SimplexCategory.mk n)) (zeroSimplex n)).map i' j').app U q)
        ((CategoryTheory.eId SSet X).app U PUnit.unit) := by
    let z0 : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin 1)) :=
      CategoryTheory.SimplicialThickening.mk (ULift.up 0)
    have hid :
        ((coherentNerveVertex C X).map z0 z0).app U
          ((CategoryTheory.eId SSet z0).app U PUnit.unit) =
        (CategoryTheory.eId SSet X).app U PUnit.unit :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app ((coherentNerveVertex C X).map_id z0) U) PUnit.unit
    rw [← hid]
    have : Subsingleton (z0 ⟶ z0) := by
      constructor
      intro P Q
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext t
      obtain ⟨t⟩ := t
      fin_cases t
      exact ⟨fun _ ↦ Q.left, fun _ ↦ P.left⟩
    let H := CategoryTheory.SimplicialThickening.functor
      (SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0).toOrderHom.uliftMap
    have hx : H.obj i' = z0 := rfl
    have hy : H.obj j' = z0 := rfl
    apply map_app_heq_of_obj_eq' C (coherentNerveVertex C X) hx hy
    exact subsingleton_path_heq' hx hy U _ _
  exact hL.symm.trans (hmap_heq.trans hR)

/-- Enriched composition with `eId SSet X` on the left is the identity at any simplicial level. -/
theorem eComp_eId_app {X Y : C} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (CategoryTheory.eComp SSet X X Y).app U
      ((CategoryTheory.eId SSet X).app U PUnit.unit, f) = f :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (CategoryTheory.EnrichedCategory.id_comp (V := SSet) X Y) U) f

private theorem eComp_eId_app_heq {A B D X : C}
    (hA : A = X) (hB : B = X) (U : SimplexCategoryᵒᵖ)
    (e : (A ⟶[SSet] B).obj U) (f : (B ⟶[SSet] D).obj U)
    (he : HEq e ((CategoryTheory.eId SSet X).app U PUnit.unit)) :
    HEq ((CategoryTheory.eComp SSet A B D).app U (e, f)) f := by
  subst hA; subst hB
  rw [eq_of_heq he]
  exact heq_of_eq (eComp_eId_app C U f)

/-- For any `n`-simplex `z` of `rightMappingSpace (SimplicialNerve C)`, paths from `i` to the
cone vertex `n + 1` that factor through a non-cone vertex `j` evaluate identically to their
suffix from `j` to `n + 1`. -/
theorem rightMappingSpaceSimplex_map_factor_through_middle {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (i j : Fin (n + 1)) (U : SimplexCategoryᵒᵖ)
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj U)
    (q : (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj U) :
    HEq
      (((rightMappingSpaceSimplex C z).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n)).app U
        ((CategoryTheory.eComp SSet
          (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
          (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
          (extractionLast.{u} n)).app U (p, q)))
      (((rightMappingSpaceSimplex C z).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
        (extractionLast.{u} n)).app U q) := by
  let σ := rightMappingSpaceSimplex C z
  have hcomp := congrArg (fun k ↦ k.app U (p, q))
    (σ.map_comp
      (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
      (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
      (extractionLast.{u} n))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcomp
  change HEq
    ((σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
      (extractionLast.{u} n)).app U
      ((CategoryTheory.eComp SSet _ _ _).app U (p, q)))
    ((σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
      (extractionLast.{u} n)).app U q)
  rw [hcomp]
  exact eComp_eId_app_heq C
    (rightMappingSpaceSimplex_obj_castSucc C z i)
    (rightMappingSpaceSimplex_obj_castSucc C z j) U _ _
    (rightMappingSpaceSimplex_map_nonCone_eq_eId C z i j U p)

/-! ## Section 2: Dimension `2` square decomposition of `rightMappingSpaceSimplex` -/

/-- The path `{0, 2, 3}` in `extractionFirst 2 ⟶ extractionLast 2`. -/
def lowerTriangleMiddlePath :
    extractionFirst.{u} 2 ⟶ extractionLast.{u} 2 where
  I := {k | k.down = 0 ∨ k.down = 2 ∨ k.down = 3}
  left := Or.inl rfl
  right := Or.inr (Or.inr rfl)
  left_le := by
    rintro ⟨k⟩ (hk | hk | hk) <;> subst hk <;> decide
  le_right := by
    rintro ⟨k⟩ (hk | hk | hk) <;> subst hk <;> decide

/-- The lower triangle `2`-simplex `{0, 3} ⊆ {0, 2, 3} ⊆ {0, 1, 2, 3}` in
`N(extractionFirst 2 ⟶ extractionLast 2)`. -/
def lowerTrianglePathSimplex :
    (extractionFirst.{u} 2 ⟶[SSet] extractionLast.{u} 2).obj (op (SimplexCategory.mk 2)) where
  obj
    | ⟨0, _⟩ => extractionPath.{u} (n := 2) 0
    | ⟨1, _⟩ => lowerTriangleMiddlePath.{u}
    | ⟨2, _⟩ => extractionPath.{u} (n := 2) 2
  map {a b} f := by
    have hab : a.val ≤ b.val := leOfHom f
    refine ⟨⟨⟨?_⟩⟩⟩
    intro k hk
    fin_cases a <;> fin_cases b
    · exact hk
    · rcases hk with hk | hk
      · exact Or.inl (by
          have : k.down.val ≤ 0 := hk
          exact Fin.ext (Nat.eq_zero_of_le_zero this))
      · exact Or.inr (Or.inr hk)
    · rcases hk with hk | hk
      · exact Or.inl (le_trans hk (by decide))
      · exact Or.inr hk
    · exact absurd hab (by decide)
    · exact hk
    · rcases hk with hk | hk | hk
      · exact Or.inl (by rw [hk]; decide)
      · exact Or.inl (by rw [hk]; decide)
      · exact Or.inr hk
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact hk
  map_id _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
  map_comp _ _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- The upper triangle `2`-simplex in `X ⟶[SSet] Y` extracted from a `2`-simplex of
`rightMappingSpace (SimplicialNerve C)`. -/
def rightMappingSpaceUpperTriangle {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).obj (op (SimplexCategory.mk 2)) :=
  rightMappingSpaceRawExtraction C z

/-- The lower triangle `2`-simplex in `X ⟶[SSet] Y` extracted from a `2`-simplex of
`rightMappingSpace (SimplicialNerve C)`. -/
def rightMappingSpaceLowerTriangle {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).obj (op (SimplexCategory.mk 2)) :=
  (eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
    (rightMappingSpaceSimplex_obj_castSucc C z 0)
    (rightMappingSpaceSimplex_obj_last C z))).app (op (SimplexCategory.mk 2))
    (((rightMappingSpaceSimplex C z).map
      (extractionFirst.{u} 2) (extractionLast.{u} 2)).app
        (op (SimplexCategory.mk 2)) lowerTrianglePathSimplex)

private theorem map_eqToHom_app {A B : SSet.{u}} (e : A = B) {m n : SimplexCategory}
    (f : m ⟶ n) (x : A.obj (op n)) :
    B.map f.op ((eqToHom e).app (op n) x) = (eqToHom e).app (op m) (A.map f.op x) := by
  subst e; rfl

/-- The upper and lower extracted triangles share the same `d₁` diagonal edge. -/
theorem rightMappingSpaceUpperLower_d1 {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op
        (rightMappingSpaceUpperTriangle C z) =
      (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op
        (rightMappingSpaceLowerTriangle C z) := by
  dsimp only [rightMappingSpaceUpperTriangle, rightMappingSpaceRawExtraction,
    rightMappingSpaceLowerTriangle]
  rw [map_eqToHom_app, map_eqToHom_app]
  congr 1
  have h1 := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (1 : Fin 3)).op) (extractionPathSimplex 2)
  have h2 := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (1 : Fin 3)).op) lowerTrianglePathSimplex
  simp only [ConcreteCategory.comp_apply] at h1 h2
  have hpath :
      (extractionFirst.{u} 2 ⟶[SSet] extractionLast.{u} 2).map (SimplexCategory.δ (1 : Fin 3)).op
          (extractionPathSimplex 2) =
        (extractionFirst.{u} 2 ⟶[SSet] extractionLast.{u} 2).map (SimplexCategory.δ (1 : Fin 3)).op
          lowerTrianglePathSimplex := by
    refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
      (h_map := fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
    fin_cases a <;> rfl
  exact h1.symm.trans ((congrArg _ hpath).trans h2)

/-- The `d₂` face of the upper triangle equals the raw extraction of `d₂ z`. -/
theorem rightMappingSpaceUpperTriangle_d2 {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op
        (rightMappingSpaceUpperTriangle C z) =
      rightMappingSpaceRawExtraction C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
            (SimplexCategory.δ (2 : Fin 3)).op z) := by
  apply eq_of_heq
  dsimp only [rightMappingSpaceUpperTriangle, rightMappingSpaceRawExtraction]
  rw [map_eqToHom_app]
  refine (eqToHom_app_heq' _ _ _).trans ?_
  refine HEq.trans ?_ (eqToHom_app_heq' _ _ _).symm
  have hnat := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (2 : Fin 3)).op) (extractionPathSimplex 2)
  simp only [ConcreteCategory.comp_apply] at hnat
  refine (heq_of_eq hnat.symm).trans ?_
  have hmap := rightMappingSpaceSimplex_map C (SimplexCategory.δ (2 : Fin 3)) z
  have hR :
      HEq
        (((rightMappingSpaceSimplex C
            ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
                (SimplexCategory.δ (2 : Fin 3)).op z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1))
        ((((CategoryTheory.SimplicialNerve C).map
            (finalAdjoinHom (SimplexCategory.δ (2 : Fin 3))).op
              (rightMappingSpaceSimplex C z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1)) := by
    rw [hmap]
  refine HEq.trans ?_ hR.symm
  let G := CategoryTheory.SimplicialThickening.functor
    (finalAdjoinHom (SimplexCategory.δ (2 : Fin 3))).toOrderHom.uliftMap
  have hx : G.obj (extractionFirst.{u} 1) = extractionFirst.{u} 2 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  have hy : G.obj (extractionLast.{u} 1) = extractionLast.{u} 2 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  refine (map_app_heq_of_obj_eq' C (rightMappingSpaceSimplex C z) hx hy
    (op (SimplexCategory.mk 1)) _ _ ?_).symm
  apply path_nerve_heq_of_obj_eq hx hy (op (SimplexCategory.mk 1))
  intro a
  ext ⟨k⟩
  change (∃ t : ULift.{u, 0} (Fin 3),
      t ∈ (extractionPath.{u} (n := 1) a).I ∧
      (finalAdjoinHom (SimplexCategory.δ (2 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
    ULift.up k ∈ (extractionPath.{u} (n := 2) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a)).I
  rw [show (∃ t : ULift.{u, 0} (Fin 3),
        t ∈ (extractionPath.{u} (n := 1) a).I ∧
        (finalAdjoinHom (SimplexCategory.δ (2 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
      (∃ t : Fin 3, (t ≤ a.castSucc ∨ t = Fin.last 2) ∧
        (finalAdjoinHom (SimplexCategory.δ (2 : Fin 3))).toOrderHom t = k) from
    ⟨fun ⟨⟨t⟩, ht, htk⟩ ↦ ⟨t, ht, congrArg ULift.down htk⟩,
     fun ⟨t, ht, htk⟩ ↦ ⟨ULift.up t, ht, congrArg ULift.up htk⟩⟩]
  change _ ↔ (k ≤ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a).castSucc ∨ k = Fin.last 3)
  revert a k
  decide

/-- The `d₂` face of the lower triangle equals the raw extraction of `d₁ z`. -/
theorem rightMappingSpaceLowerTriangle_d2 {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op
        (rightMappingSpaceLowerTriangle C z) =
      rightMappingSpaceRawExtraction C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
            (SimplexCategory.δ (1 : Fin 3)).op z) := by
  apply eq_of_heq
  dsimp only [rightMappingSpaceLowerTriangle, rightMappingSpaceRawExtraction]
  rw [map_eqToHom_app]
  refine (eqToHom_app_heq' _ _ _).trans ?_
  refine HEq.trans ?_ (eqToHom_app_heq' _ _ _).symm
  have hnat := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (2 : Fin 3)).op) lowerTrianglePathSimplex
  simp only [ConcreteCategory.comp_apply] at hnat
  refine (heq_of_eq hnat.symm).trans ?_
  have hmap := rightMappingSpaceSimplex_map C (SimplexCategory.δ (1 : Fin 3)) z
  have hR :
      HEq
        (((rightMappingSpaceSimplex C
            ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
                (SimplexCategory.δ (1 : Fin 3)).op z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1))
        ((((CategoryTheory.SimplicialNerve C).map
            (finalAdjoinHom (SimplexCategory.δ (1 : Fin 3))).op
              (rightMappingSpaceSimplex C z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1)) := by
    rw [hmap]
  refine HEq.trans ?_ hR.symm
  let G := CategoryTheory.SimplicialThickening.functor
    (finalAdjoinHom (SimplexCategory.δ (1 : Fin 3))).toOrderHom.uliftMap
  have hx : G.obj (extractionFirst.{u} 1) = extractionFirst.{u} 2 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  have hy : G.obj (extractionLast.{u} 1) = extractionLast.{u} 2 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  refine (map_app_heq_of_obj_eq' C (rightMappingSpaceSimplex C z) hx hy
    (op (SimplexCategory.mk 1)) _ _ ?_).symm
  apply path_nerve_heq_of_obj_eq hx hy (op (SimplexCategory.mk 1))
  intro a
  ext ⟨k⟩
  change (∃ t : ULift.{u, 0} (Fin 3),
      t ∈ (extractionPath.{u} (n := 1) a).I ∧
      (finalAdjoinHom (SimplexCategory.δ (1 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
    ULift.up k ∈ (lowerTrianglePathSimplex.{u}.obj ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a)).I
  rw [show (∃ t : ULift.{u, 0} (Fin 3),
        t ∈ (extractionPath.{u} (n := 1) a).I ∧
        (finalAdjoinHom (SimplexCategory.δ (1 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
      (∃ t : Fin 3, (t ≤ a.castSucc ∨ t = Fin.last 2) ∧
        (finalAdjoinHom (SimplexCategory.δ (1 : Fin 3))).toOrderHom t = k) from
    ⟨fun ⟨⟨t⟩, ht, htk⟩ ↦ ⟨t, ht, congrArg ULift.down htk⟩,
     fun ⟨t, ht, htk⟩ ↦ ⟨ULift.up t, ht, congrArg ULift.up htk⟩⟩]
  fin_cases a
  · change _ ↔ (k ≤ (0 : Fin 3).castSucc ∨ k = Fin.last 3)
    revert k; decide
  · change _ ↔ (k = 0 ∨ k = 2 ∨ k = 3)
    revert k; decide

/-- The `d₀` face of the upper triangle equals the raw extraction of `d₀ z`. -/
theorem rightMappingSpaceUpperTriangle_d0 {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op
        (rightMappingSpaceUpperTriangle C z) =
      rightMappingSpaceRawExtraction C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
            (SimplexCategory.δ (0 : Fin 3)).op z) := by
  apply eq_of_heq
  dsimp only [rightMappingSpaceUpperTriangle, rightMappingSpaceRawExtraction]
  rw [map_eqToHom_app]
  refine (eqToHom_app_heq' _ _ _).trans ?_
  refine HEq.trans ?_ (eqToHom_app_heq' _ _ _).symm
  have hnat := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (0 : Fin 3)).op) (extractionPathSimplex 2)
  simp only [ConcreteCategory.comp_apply] at hnat
  refine (heq_of_eq hnat.symm).trans ?_
  let v0 := CategoryTheory.SimplicialThickening.mk (ULift.up ((0 : Fin 3).castSucc))
  let v1 := CategoryTheory.SimplicialThickening.mk (ULift.up ((1 : Fin 3).castSucc))
  let p01 : (v0 ⟶[SSet] v1).obj (op (SimplexCategory.mk 1)) :=
    CategoryTheory.Functor.const _ |>.obj
      ⟨{k | k.down = 0 ∨ k.down = 1}, Or.inl rfl, Or.inr rfl,
        by rintro ⟨k⟩ (hk | hk) <;> change (0 : Fin 4) ≤ k <;> subst hk <;> decide,
        by rintro ⟨k⟩ (hk | hk) <;> change k ≤ (1 : Fin 4) <;> subst hk <;> decide⟩
  let q13 : (v1 ⟶[SSet] extractionLast.{u} 2).obj (op (SimplexCategory.mk 1)) :=
    { obj
        | ⟨0, _⟩ => ⟨{k | k.down = 1 ∨ k.down = 3}, Or.inl rfl, Or.inr rfl,
            by rintro ⟨k⟩ (hk | hk) <;> change (1 : Fin 4) ≤ k <;> subst hk <;> decide,
            by rintro ⟨k⟩ (hk | hk) <;> change k ≤ (3 : Fin 4) <;> subst hk <;> decide⟩
        | ⟨1, _⟩ => ⟨{k | k.down = 1 ∨ k.down = 2 ∨ k.down = 3}, Or.inl rfl, Or.inr (Or.inr rfl),
            by rintro ⟨k⟩ (hk | hk | hk) <;> change (1 : Fin 4) ≤ k <;> subst hk <;> decide,
            by rintro ⟨k⟩ (hk | hk | hk) <;> change k ≤ (3 : Fin 4) <;> subst hk <;> decide⟩
      map {a b} f := by
        have hab : a.val ≤ b.val := leOfHom f
        refine ⟨⟨⟨?_⟩⟩⟩
        intro k hk
        fin_cases a <;> fin_cases b
        · exact hk
        · rcases hk with hk | hk
          · exact Or.inl hk
          · exact Or.inr (Or.inr hk)
        · exact absurd hab (by decide)
        · exact hk
      map_id _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
      map_comp _ _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _ }
  have hcomp_eq :
      (extractionFirst.{u} 2 ⟶[SSet] extractionLast.{u} 2).map
          (SimplexCategory.δ (0 : Fin 3)).op (extractionPathSimplex 2) =
        (CategoryTheory.eComp SSet v0 v1 (extractionLast.{u} 2)).app
          (op (SimplexCategory.mk 1)) (p01, q13) := by
    refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
      (h_map := fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext ⟨k⟩
    fin_cases a
    · change (k ≤ (1 : Fin 3).castSucc ∨ k = Fin.last 3) ↔ ((k = 0 ∨ k = 1) ∨ (k = 1 ∨ k = 3))
      revert k; decide
    · change (k ≤ (2 : Fin 3).castSucc ∨ k = Fin.last 3) ↔
        ((k = 0 ∨ k = 1) ∨ (k = 1 ∨ k = 2 ∨ k = 3))
      revert k; decide
  rw [hcomp_eq]
  have hfac := rightMappingSpaceSimplex_map_factor_through_middle C z 0 1
    (op (SimplexCategory.mk 1)) p01 q13
  refine hfac.trans ?_
  have hmap := rightMappingSpaceSimplex_map C (SimplexCategory.δ (0 : Fin 3)) z
  have hR :
      HEq
        (((rightMappingSpaceSimplex C
            ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
                (SimplexCategory.δ (0 : Fin 3)).op z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1))
        ((((CategoryTheory.SimplicialNerve C).map
            (finalAdjoinHom (SimplexCategory.δ (0 : Fin 3))).op
              (rightMappingSpaceSimplex C z)).map
            (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
              (op (SimplexCategory.mk 1)) (extractionPathSimplex 1)) := by
    rw [hmap]
  refine HEq.trans ?_ hR.symm
  let G := CategoryTheory.SimplicialThickening.functor
    (finalAdjoinHom (SimplexCategory.δ (0 : Fin 3))).toOrderHom.uliftMap
  have hx : G.obj (extractionFirst.{u} 1) = v1 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  have hy : G.obj (extractionLast.{u} 1) = extractionLast.{u} 2 := by
    change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
    congr 1
  refine (map_app_heq_of_obj_eq' C (rightMappingSpaceSimplex C z) hx hy
    (op (SimplexCategory.mk 1)) _ _ ?_).symm
  apply path_nerve_heq_of_obj_eq hx hy (op (SimplexCategory.mk 1))
  intro a
  ext ⟨k⟩
  change (∃ t : ULift.{u, 0} (Fin 3),
      t ∈ (extractionPath.{u} (n := 1) a).I ∧
      (finalAdjoinHom (SimplexCategory.δ (0 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
    ULift.up k ∈ (q13.obj a).I
  rw [show (∃ t : ULift.{u, 0} (Fin 3),
        t ∈ (extractionPath.{u} (n := 1) a).I ∧
        (finalAdjoinHom (SimplexCategory.δ (0 : Fin 3))).toOrderHom.uliftMap t = ULift.up k) ↔
      (∃ t : Fin 3, (t ≤ a.castSucc ∨ t = Fin.last 2) ∧
        (finalAdjoinHom (SimplexCategory.δ (0 : Fin 3))).toOrderHom t = k) from
    ⟨fun ⟨⟨t⟩, ht, htk⟩ ↦ ⟨t, ht, congrArg ULift.down htk⟩,
     fun ⟨t, ht, htk⟩ ↦ ⟨ULift.up t, ht, congrArg ULift.up htk⟩⟩]
  fin_cases a
  · change _ ↔ (k = 1 ∨ k = 3)
    revert k; decide
  · change _ ↔ (k = 1 ∨ k = 2 ∨ k = 3)
    revert k; decide

/-- The `d₀` face of the lower triangle is the degenerate `1`-simplex at the terminal vertex
`const ⦋0⦌ ⦋2⦌ 2` of `z`. -/
theorem rightMappingSpaceLowerTriangle_d0 {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op
        (rightMappingSpaceLowerTriangle C z) =
      (X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin 1)).op
        (rightMappingSpaceRawExtraction C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
              (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).op z)) := by
  apply eq_of_heq
  dsimp only [rightMappingSpaceLowerTriangle, rightMappingSpaceRawExtraction]
  rw [map_eqToHom_app, map_eqToHom_app]
  refine (eqToHom_app_heq' _ _ _).trans ?_
  refine HEq.trans ?_ (eqToHom_app_heq' _ _ _).symm
  have hnat := ConcreteCategory.congr_hom
    (((rightMappingSpaceSimplex C z).map (extractionFirst.{u} 2) (extractionLast.{u} 2)).naturality
      (SimplexCategory.δ (0 : Fin 3)).op) lowerTrianglePathSimplex
  simp only [ConcreteCategory.comp_apply] at hnat
  refine (heq_of_eq hnat.symm).trans ?_
  let v0 := CategoryTheory.SimplicialThickening.mk (ULift.up ((0 : Fin 3).castSucc))
  let v2 := CategoryTheory.SimplicialThickening.mk (ULift.up ((2 : Fin 3).castSucc))
  let p02 : (v0 ⟶[SSet] v2).obj (op (SimplexCategory.mk 1)) :=
    { obj
        | ⟨0, _⟩ => ⟨{k | k.down = 0 ∨ k.down = 2}, Or.inl rfl, Or.inr rfl,
            by rintro ⟨k⟩ (hk | hk) <;> change (0 : Fin 4) ≤ k <;> subst hk <;> decide,
            by rintro ⟨k⟩ (hk | hk) <;> change k ≤ (2 : Fin 4) <;> subst hk <;> decide⟩
        | ⟨1, _⟩ => ⟨{k | k.down = 0 ∨ k.down = 1 ∨ k.down = 2}, Or.inl rfl, Or.inr (Or.inr rfl),
            by rintro ⟨k⟩ (hk | hk | hk) <;> change (0 : Fin 4) ≤ k <;> subst hk <;> decide,
            by rintro ⟨k⟩ (hk | hk | hk) <;> change k ≤ (2 : Fin 4) <;> subst hk <;> decide⟩
      map {a b} f := by
        have hab : a.val ≤ b.val := leOfHom f
        refine ⟨⟨⟨?_⟩⟩⟩
        intro k hk
        fin_cases a <;> fin_cases b
        · exact hk
        · rcases hk with hk | hk
          · exact Or.inl hk
          · exact Or.inr (Or.inr hk)
        · exact absurd hab (by decide)
        · exact hk
      map_id _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
      map_comp _ _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _ }
  let q23_0 : (v2 ⟶[SSet] extractionLast.{u} 2).obj (op (SimplexCategory.mk 0)) :=
    CategoryTheory.Functor.const _ |>.obj
      ⟨{k | k.down = 2 ∨ k.down = 3}, Or.inl rfl, Or.inr rfl,
        by rintro ⟨k⟩ (hk | hk) <;> change (2 : Fin 4) ≤ k <;> subst hk <;> decide,
        by rintro ⟨k⟩ (hk | hk) <;> change k ≤ (3 : Fin 4) <;> subst hk <;> decide⟩
  let q23 : (v2 ⟶[SSet] extractionLast.{u} 2).obj (op (SimplexCategory.mk 1)) :=
    (v2 ⟶[SSet] extractionLast.{u} 2).map (SimplexCategory.σ (0 : Fin 1)).op q23_0
  have hcomp_eq :
      (extractionFirst.{u} 2 ⟶[SSet] extractionLast.{u} 2).map
          (SimplexCategory.δ (0 : Fin 3)).op lowerTrianglePathSimplex =
        (CategoryTheory.eComp SSet v0 v2 (extractionLast.{u} 2)).app
          (op (SimplexCategory.mk 1)) (p02, q23) := by
    refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
      (h_map := fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext ⟨k⟩
    fin_cases a
    · change (k = 0 ∨ k = 2 ∨ k = 3) ↔ ((k = 0 ∨ k = 2) ∨ (k = 2 ∨ k = 3))
      revert k; decide
    · change (k ≤ (2 : Fin 3).castSucc ∨ k = Fin.last 3) ↔
        ((k = 0 ∨ k = 1 ∨ k = 2) ∨ (k = 2 ∨ k = 3))
      revert k; decide
  rw [hcomp_eq]
  have hfac := rightMappingSpaceSimplex_map_factor_through_middle C z 0 2
    (op (SimplexCategory.mk 1)) p02 q23
  refine hfac.trans ?_
  have hnat_q :
      ((rightMappingSpaceSimplex C z).map v2 (extractionLast.{u} 2)).app
          (op (SimplexCategory.mk 1)) q23 =
        ((rightMappingSpaceSimplex C z).obj v2 ⟶[SSet]
          (rightMappingSpaceSimplex C z).obj (extractionLast.{u} 2)).map
            (SimplexCategory.σ (0 : Fin 1)).op
            (((rightMappingSpaceSimplex C z).map v2 (extractionLast.{u} 2)).app
              (op (SimplexCategory.mk 0)) q23_0) := by
    have hn := ConcreteCategory.congr_hom
      (((rightMappingSpaceSimplex C z).map v2 (extractionLast.{u} 2)).naturality
        (SimplexCategory.σ (0 : Fin 1)).op) q23_0
    exact hn
  rw [hnat_q]
  have hmap := rightMappingSpaceSimplex_map C
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2) z
  have hR_0 :
      HEq
        (((rightMappingSpaceSimplex C z).map v2 (extractionLast.{u} 2)).app
          (op (SimplexCategory.mk 0)) q23_0)
        (((rightMappingSpaceSimplex C
            ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
                (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).op z)).map
            (extractionFirst.{u} 0) (extractionLast.{u} 0)).app
              (op (SimplexCategory.mk 0)) (extractionPathSimplex 0)) := by
    have hR :
        HEq
          (((rightMappingSpaceSimplex C
              ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
                (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
                  (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).op z)).map
              (extractionFirst.{u} 0) (extractionLast.{u} 0)).app
                (op (SimplexCategory.mk 0)) (extractionPathSimplex 0))
          ((((CategoryTheory.SimplicialNerve C).map
              (finalAdjoinHom
                (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)).op
                (rightMappingSpaceSimplex C z)).map
              (extractionFirst.{u} 0) (extractionLast.{u} 0)).app
                (op (SimplexCategory.mk 0)) (extractionPathSimplex 0)) := by
      rw [hmap]
    refine HEq.trans ?_ hR.symm
    let G := CategoryTheory.SimplicialThickening.functor
      (finalAdjoinHom
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)).toOrderHom.uliftMap
    have hx : G.obj (extractionFirst.{u} 0) = v2 := by
      change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
      congr 1
    have hy : G.obj (extractionLast.{u} 0) = extractionLast.{u} 2 := by
      change CategoryTheory.SimplicialThickening.mk (ULift.up _) = _
      congr 1
    refine (map_app_heq_of_obj_eq' C (rightMappingSpaceSimplex C z) hx hy
      (op (SimplexCategory.mk 0)) _ _ ?_).symm
    apply path_nerve_heq_of_obj_eq hx hy (op (SimplexCategory.mk 0))
    intro a
    ext ⟨k⟩
    fin_cases a
    change (∃ t : ULift.{u, 0} (Fin 2),
        t ∈ (extractionPath.{u} (n := 0) 0).I ∧
        (finalAdjoinHom (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)).toOrderHom.uliftMap t =
          ULift.up k) ↔
      (k = 2 ∨ k = 3)
    rw [show (∃ t : ULift.{u, 0} (Fin 2),
          t ∈ (extractionPath.{u} (n := 0) 0).I ∧
          (finalAdjoinHom (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)).toOrderHom.uliftMap t =
            ULift.up k) ↔
        (∃ t : Fin 2, (t ≤ (0 : Fin 1).castSucc ∨ t = Fin.last 1) ∧
          (finalAdjoinHom (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)).toOrderHom t = k) from
      ⟨fun ⟨⟨t⟩, ht, htk⟩ ↦ ⟨t, ht, congrArg ULift.down htk⟩,
       fun ⟨t, ht, htk⟩ ↦ ⟨ULift.up t, ht, congrArg ULift.up htk⟩⟩]
    revert k; decide
  have hmap_heq : ∀ {A₁ A₂ : SSet.{u}} (hA : A₁ = A₂) {x₁ : A₁.obj (op (SimplexCategory.mk 0))}
      {x₂ : A₂.obj (op (SimplexCategory.mk 0))},
      HEq x₁ x₂ →
      HEq (A₁.map (SimplexCategory.σ (0 : Fin 1)).op x₁)
        (A₂.map (SimplexCategory.σ (0 : Fin 1)).op x₂) := by
    rintro A _ rfl _ _ h
    cases eq_of_heq h
    rfl
  exact hmap_heq (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
    ((rightMappingSpaceSimplex_obj_castSucc C z 2).trans
      (rightMappingSpaceSimplex_obj_castSucc C _ 0).symm)
    ((rightMappingSpaceSimplex_obj_last C z).trans
      (rightMappingSpaceSimplex_obj_last C _).symm)) hR_0

end GeneralSimplicial

/-! ## Section 3: Strict `hoFunctor` isomorphism and `π₀` bijection -/

section HomotopyCategoryIso

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

/-- On `0`-simplices, `rightMappingSpaceRawExtraction C` is the two-sided inverse to
`coherentArrowRightMappingSpaceMap C`. -/
theorem coherentArrowRightMappingSpaceMap_rawExtraction_zero {X Y : C}
    (x : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 0))) :
    (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 0))
      (rightMappingSpaceRawExtraction C x) = x := by
  obtain ⟨h, rfl⟩ := coherentArrowRightMappingSpaceMap_app_zero_surjective C (X := X) (Y := Y) x
  rw [rightMappingSpaceRawExtraction_forward]

/-- On `1`-simplices, `rightMappingSpaceRawExtraction C` is the two-sided inverse to
`coherentArrowRightMappingSpaceMap C`. -/
theorem coherentArrowRightMappingSpaceMap_rawExtraction_one {X Y : C}
    (e : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 1))) :
    (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1))
      (rightMappingSpaceRawExtraction C e) = e := by
  obtain ⟨h, rfl⟩ := coherentArrowRightMappingSpaceMap_app_one_surjective C (X := X) (Y := Y) e
  rw [rightMappingSpaceRawExtraction_forward]

/-- Raw extraction commutes with `δ i` from dimension `1` to dimension `0`. -/
theorem rightMappingSpaceRawExtraction_d_one {X Y : C} (i : Fin 2)
    (e : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 1))) :
    (X ⟶[SSet] Y).map (SimplexCategory.δ i).op (rightMappingSpaceRawExtraction C e) =
      rightMappingSpaceRawExtraction C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
            (SimplexCategory.δ i).op e) := by
  apply (coherentArrowRightMappingSpaceMap_app_zero_bijective C (X := X) (Y := Y)).1
  rw [coherentArrowRightMappingSpaceMap_rawExtraction_zero]
  have hnat := ConcreteCategory.congr_hom
    ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).naturality
      (SimplexCategory.δ i).op) (rightMappingSpaceRawExtraction C e)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat, coherentArrowRightMappingSpaceMap_rawExtraction_one]

/-- Raw extraction commutes with `σ 0` from dimension `0` to dimension `1`. -/
theorem rightMappingSpaceRawExtraction_s_zero {X Y : C}
    (x : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 0))) :
    (X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin 1)).op (rightMappingSpaceRawExtraction C x) =
      rightMappingSpaceRawExtraction C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
            (SimplexCategory.σ (0 : Fin 1)).op x) := by
  apply (coherentArrowRightMappingSpaceMap_app_one_bijective C (X := X) (Y := Y)).1
  rw [coherentArrowRightMappingSpaceMap_rawExtraction_one]
  have hnat := ConcreteCategory.congr_hom
    ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).naturality
      (SimplexCategory.σ (0 : Fin 1)).op) (rightMappingSpaceRawExtraction C x)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat, coherentArrowRightMappingSpaceMap_rawExtraction_zero]

/-- Extract an edge in `X ⟶[SSet] Y` from an edge in `rightMappingSpace (SimplicialNerve C)`. -/
def rightMappingSpaceExtractEdge {X Y : C}
    {x y : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)) _⦋0⦌}
    (e : SSet.Edge x y) :
    SSet.Edge (rightMappingSpaceRawExtraction C x) (rightMappingSpaceRawExtraction C y) :=
  SSet.Edge.mk (rightMappingSpaceRawExtraction C e.edge)
    (by
      change (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 2)).op
          (rightMappingSpaceRawExtraction C e.edge) = _
      rw [rightMappingSpaceRawExtraction_d_one C (1 : Fin 2) e.edge]
      exact congrArg (rightMappingSpaceRawExtraction C) e.src_eq)
    (by
      change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 2)).op
          (rightMappingSpaceRawExtraction C e.edge) = _
      rw [rightMappingSpaceRawExtraction_d_one C (0 : Fin 2) e.edge]
      exact congrArg (rightMappingSpaceRawExtraction C) e.tgt_eq)

theorem rightMappingSpaceExtractEdge_id {X Y : C}
    (x : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)) _⦋0⦌) :
    rightMappingSpaceExtractEdge C (SSet.Edge.id x) =
      SSet.Edge.id (rightMappingSpaceRawExtraction C x) := by
  apply SSet.Edge.ext
  change rightMappingSpaceRawExtraction C
      ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
          (SimplexCategory.σ (0 : Fin 1)).op x) =
    (X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin 1)).op (rightMappingSpaceRawExtraction C x)
  exact (rightMappingSpaceRawExtraction_s_zero C x).symm

theorem rightMappingSpaceExtractEdge_map {X Y : C}
    {x y : (X ⟶[SSet] Y) _⦋0⦌} (e : SSet.Edge x y) :
    (rightMappingSpaceExtractEdge C
        (e.map (coherentArrowRightMappingSpaceMap C))).edge = e.edge :=
  rightMappingSpaceRawExtraction_forward C e.edge

/-- The inverse functor on homotopy categories
`ho(rightMappingSpace (SimplicialNerve C) x y) ⥤ ho(X ⟶[SSet] Y)`, constructed directly
from the dimension-2 square decomposition without requiring Kan enrichment. -/
def coherentArrowRightMappingSpaceHoInv (X Y : C) :
    SSet.HomotopyCategory
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)) ⥤
    SSet.HomotopyCategory (X ⟶[SSet] Y) :=
  SSet.Truncated.HomotopyCategory.lift
    (obj := fun x ↦ SSet.HomotopyCategory.mk (rightMappingSpaceRawExtraction C x))
    (map := fun {x y} e ↦ SSet.HomotopyCategory.homMk (rightMappingSpaceExtractEdge C e))
    (map_id := fun x ↦ by
      have h := rightMappingSpaceExtractEdge_id C x
      change SSet.HomotopyCategory.homMk (rightMappingSpaceExtractEdge C (SSet.Edge.id x)) =
        𝟙 (SSet.HomotopyCategory.mk (rightMappingSpaceRawExtraction C x))
      rw [h, SSet.HomotopyCategory.homMk_id])
    (map_comp := fun {x₀ x₁ x₂ e₀₁ e₁₂ e₀₂} c ↦ by
      let z := c.simplex
      let upper := rightMappingSpaceUpperTriangle C z
      let lower := rightMappingSpaceLowerTriangle C z
      let diagEdge : (X ⟶[SSet] Y) _⦋1⦌ :=
        (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper
      have hd2_u : (X ⟶[SSet] Y).δ 2 upper = (rightMappingSpaceExtractEdge C e₀₁).edge := by
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op upper =
          rightMappingSpaceRawExtraction C e₀₁.edge
        rw [rightMappingSpaceUpperTriangle_d2 C z, ← c.d₂]
        rfl
      have hd0_u : (X ⟶[SSet] Y).δ 0 upper = (rightMappingSpaceExtractEdge C e₁₂).edge := by
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op upper =
          rightMappingSpaceRawExtraction C e₁₂.edge
        rw [rightMappingSpaceUpperTriangle_d0 C z, ← c.d₀]
        rfl
      have hd2_l : (X ⟶[SSet] Y).δ 2 lower = (rightMappingSpaceExtractEdge C e₀₂).edge := by
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op lower =
          rightMappingSpaceRawExtraction C e₀₂.edge
        rw [rightMappingSpaceLowerTriangle_d2 C z, ← c.d₁]
        rfl
      have hx2_eq :
          (rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
              (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).op z = x₂ := by
        have hcomp :
            SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2 =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
        rw [hcomp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        change (rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0
              ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
                (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0 z) = x₂
        have hd0_z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0 z = e₁₂.edge := c.d₀
        rw [hd0_z]
        exact e₁₂.tgt_eq
      have hd0_l : (X ⟶[SSet] Y).δ 0 lower =
          (SSet.Edge.id (rightMappingSpaceRawExtraction C x₂)).edge := by
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op lower =
          (X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin 1)).op (rightMappingSpaceRawExtraction C x₂)
        rw [rightMappingSpaceLowerTriangle_d0 C z, hx2_eq]
      have hdiag_src : (X ⟶[SSet] Y).δ 1 diagEdge = rightMappingSpaceRawExtraction C x₀ := by
        have hsim : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 2)).op
            ((X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hsim, op_comp,
          Functor.map_comp, ConcreteCategory.comp_apply]
        change (X ⟶[SSet] Y).δ 1 ((X ⟶[SSet] Y).δ 2 upper) = _
        rw [hd2_u]
        exact (rightMappingSpaceExtractEdge C e₀₁).src_eq
      have hdiag_tgt : (X ⟶[SSet] Y).δ 0 diagEdge = rightMappingSpaceRawExtraction C x₂ := by
        have hsim : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
        change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 2)).op
            ((X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hsim, op_comp,
          Functor.map_comp, ConcreteCategory.comp_apply]
        change (X ⟶[SSet] Y).δ 0 ((X ⟶[SSet] Y).δ 0 upper) = _
        rw [hd0_u]
        exact (rightMappingSpaceExtractEdge C e₁₂).tgt_eq
      let diag : SSet.Edge (rightMappingSpaceRawExtraction C x₀)
          (rightMappingSpaceRawExtraction C x₂) :=
        SSet.Edge.mk diagEdge hdiag_src hdiag_tgt
      have hUpperComp :
          SSet.Edge.CompStruct
            (rightMappingSpaceExtractEdge C e₀₁)
            (rightMappingSpaceExtractEdge C e₁₂) diag :=
        SSet.Edge.CompStruct.mk upper hd2_u hd0_u rfl
      have hLowerComp :
          SSet.Edge.CompStruct
            (rightMappingSpaceExtractEdge C e₀₂)
            (SSet.Edge.id (rightMappingSpaceRawExtraction C x₂)) diag :=
        SSet.Edge.CompStruct.mk lower hd2_l hd0_l (rightMappingSpaceUpperLower_d1 C z).symm
      have h1 := SSet.HomotopyCategory.homMk_comp_homMk hUpperComp
      have h2 := SSet.HomotopyCategory.homMk_comp_homMk hLowerComp
      rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at h2
      exact h1.trans h2.symm)

private theorem coherentArrowRightMappingSpaceHoInv_map_homMk (X Y : C)
    {x y : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)) _⦋0⦌}
    (e : SSet.Edge x y) :
    (coherentArrowRightMappingSpaceHoInv C X Y).map (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (rightMappingSpaceExtractEdge C e) :=
  Category.id_comp _

theorem coherentArrowRightMappingSpaceHo_comp_inv (X Y : C) :
    SSet.mapHomotopyCategory (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)) ⋙
      coherentArrowRightMappingSpaceHoInv C X Y = 𝟭 _ := by
  refine CategoryTheory.Functor.ext_of_iso (CategoryTheory.NatIso.ofComponents
    (fun x ↦ eqToIso (by
      cases x with | mk x =>
      change SSet.HomotopyCategory.mk
        (rightMappingSpaceRawExtraction C ((coherentArrowRightMappingSpaceMap C).app _ x)) =
        SSet.HomotopyCategory.mk x
      rw [rightMappingSpaceRawExtraction_forward]))
    (fun {x y} f ↦ by
      induction f using SSet.HomotopyCategory.hom_rec with
      | homMk e =>
        rename_i x₀ y₀
        have hx : rightMappingSpaceRawExtraction C ((coherentArrowRightMappingSpaceMap C).app _ x₀) = x₀ :=
          rightMappingSpaceRawExtraction_forward C x₀
        have hy : rightMappingSpaceRawExtraction C ((coherentArrowRightMappingSpaceMap C).app _ y₀) = y₀ :=
          rightMappingSpaceRawExtraction_forward C y₀
        have heq_hom : ∀ {a b a' b' : (X ⟶[SSet] Y) _⦋0⦌} (ha : a = a') (hb : b = b')
            (e₁ : SSet.Edge a b) (e₂ : SSet.Edge a' b'),
            e₁.edge = e₂.edge →
            SSet.HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hb) =
            eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ SSet.HomotopyCategory.homMk e₂ := by
          rintro a b _ _ rfl rfl e₁ e₂ he
          simp [SSet.Edge.ext he]
        simpa only [Functor.comp_map, Functor.id_map, eqToIso.hom,
          SSet.mapHomotopyCategory_map_homMk, coherentArrowRightMappingSpaceHoInv_map_homMk] using
          heq_hom hx hy (rightMappingSpaceExtractEdge C (e.map (coherentArrowRightMappingSpaceMap C))) e
            (rightMappingSpaceExtractEdge_map C e)
      | comp f g hf hg =>
        simp only [Functor.comp_map, Functor.id_map, eqToIso.hom] at hf hg ⊢
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf,
          Category.assoc])) ?_ ?_
  · intro x; cases x with | mk x =>
    change SSet.HomotopyCategory.mk
      (rightMappingSpaceRawExtraction C ((coherentArrowRightMappingSpaceMap C).app _ x)) =
      SSet.HomotopyCategory.mk x
    rw [rightMappingSpaceRawExtraction_forward]
  · intro x; rfl

theorem coherentArrowRightMappingSpaceHo_inv_comp (X Y : C) :
    coherentArrowRightMappingSpaceHoInv C X Y ⋙
      SSet.mapHomotopyCategory (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext_of_iso (CategoryTheory.NatIso.ofComponents
    (fun x ↦ eqToIso (by
      cases x with | mk x =>
      change SSet.HomotopyCategory.mk
        ((coherentArrowRightMappingSpaceMap C).app _ (rightMappingSpaceRawExtraction C x)) =
        SSet.HomotopyCategory.mk x
      rw [coherentArrowRightMappingSpaceMap_rawExtraction_zero]))
    (fun {x y} f ↦ by
      induction f using SSet.HomotopyCategory.hom_rec with
      | homMk e =>
        rename_i x₀ y₀
        have hx : (coherentArrowRightMappingSpaceMap C).app _ (rightMappingSpaceRawExtraction C x₀) = x₀ :=
          coherentArrowRightMappingSpaceMap_rawExtraction_zero C x₀
        have hy : (coherentArrowRightMappingSpaceMap C).app _ (rightMappingSpaceRawExtraction C y₀) = y₀ :=
          coherentArrowRightMappingSpaceMap_rawExtraction_zero C y₀
        have heq_hom : ∀ {B : SSet.{u}} {a b a' b' : B _⦋0⦌} (ha : a = a') (hb : b = b')
            (e₁ : SSet.Edge a b) (e₂ : SSet.Edge a' b'),
            e₁.edge = e₂.edge →
            SSet.HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hb) =
            eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ SSet.HomotopyCategory.homMk e₂ := by
          rintro B a b _ _ rfl rfl e₁ e₂ he
          simp [SSet.Edge.ext he]
        simpa only [Functor.comp_map, Functor.id_map, eqToIso.hom,
          coherentArrowRightMappingSpaceHoInv_map_homMk, SSet.mapHomotopyCategory_map_homMk] using
          heq_hom hx hy
            ((rightMappingSpaceExtractEdge C e).map (coherentArrowRightMappingSpaceMap C)) e
            (coherentArrowRightMappingSpaceMap_rawExtraction_one C e.edge)
      | comp f g hf hg =>
        simp only [Functor.comp_map, Functor.id_map, eqToIso.hom] at hf hg ⊢
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf,
          Category.assoc])) ?_ ?_
  · intro x; cases x with | mk x =>
    change SSet.HomotopyCategory.mk
      ((coherentArrowRightMappingSpaceMap C).app _ (rightMappingSpaceRawExtraction C x)) =
      SSet.HomotopyCategory.mk x
    rw [coherentArrowRightMappingSpaceMap_rawExtraction_zero]
  · intro x; rfl

/-- `SSet.hoFunctor.map (coherentArrowRightMappingSpaceMap C)` is a strict isomorphism in `Cat`
for every simplicial category `C` (without requiring Kan enrichment). -/
def coherentArrowRightMappingSpaceMap_hoFunctor_iso (X Y : C) :
    SSet.hoFunctor.obj (X ⟶[SSet] Y) ≅
      SSet.hoFunctor.obj
        (rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)) where
  hom := SSet.hoFunctor.map (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))
  inv := (coherentArrowRightMappingSpaceHoInv C X Y).toCatHom
  hom_inv_id := by
    apply CategoryTheory.Cat.Hom.ext
    exact coherentArrowRightMappingSpaceHo_comp_inv C X Y
  inv_hom_id := by
    apply CategoryTheory.Cat.Hom.ext
    exact coherentArrowRightMappingSpaceHo_inv_comp C X Y

theorem coherentArrowRightMappingSpaceMap_hoFunctor_isIso (X Y : C) :
    IsIso (SSet.hoFunctor.map (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))) :=
  ⟨⟨(coherentArrowRightMappingSpaceMap_hoFunctor_iso C X Y).inv,
    (coherentArrowRightMappingSpaceMap_hoFunctor_iso C X Y).hom_inv_id,
    (coherentArrowRightMappingSpaceMap_hoFunctor_iso C X Y).inv_hom_id⟩⟩

theorem coherentArrowRightMappingSpaceMap_hoFunctor_isEquivalence (X Y : C) :
    (SSet.mapHomotopyCategory (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))).IsEquivalence :=
  (CategoryTheory.Equivalence.mk
    (SSet.mapHomotopyCategory (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)))
    (coherentArrowRightMappingSpaceHoInv C X Y)
    (eqToIso (coherentArrowRightMappingSpaceHo_comp_inv C X Y).symm)
    (eqToIso (coherentArrowRightMappingSpaceHo_inv_comp C X Y))).isEquivalence_functor

end HomotopyCategoryIso

/-! ## Section 4: Exact `∂Δ[2]` boundary lifting for quasicategory-enriched `C` -/

section BoundaryLiftTwo

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
  [∀ A B : C, SSet.Quasicategory (A ⟶[SSet] B)]

/-- For any quasicategory-enriched (in particular Kan-enriched) simplicial category `C`, every
`2`-simplex `z` of `rightMappingSpace (SimplicialNerve C) x y` has a `2`-simplex `h` in
`X ⟶[SSet] Y` whose image under `coherentArrowRightMappingSpaceMap C` matches all three faces
`d₀ z`, `d₁ z`, `d₂ z`. -/
theorem coherentArrowRightMappingSpaceMap_exists_boundary_lift_two {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 2))) :
    ∃ h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk 2)),
      ∀ i : Fin 3,
        (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1))
            ((X ⟶[SSet] Y).map (SimplexCategory.δ i).op h) =
          (rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
              (SimplexCategory.δ i).op z := by
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, hc⟩ := SSet.Edge.CompStruct.exists_of_simplex z
  subst hc
  let upper := rightMappingSpaceUpperTriangle C c.simplex
  let lower := rightMappingSpaceLowerTriangle C c.simplex
  let diagEdge : (X ⟶[SSet] Y) _⦋1⦌ :=
    (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper
  have hd2_u : (X ⟶[SSet] Y).δ 2 upper = (rightMappingSpaceExtractEdge C e₀₁).edge := by
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op upper =
      rightMappingSpaceRawExtraction C e₀₁.edge
    rw [rightMappingSpaceUpperTriangle_d2 C c.simplex, ← c.d₂]
    rfl
  have hd0_u : (X ⟶[SSet] Y).δ 0 upper = (rightMappingSpaceExtractEdge C e₁₂).edge := by
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op upper =
      rightMappingSpaceRawExtraction C e₁₂.edge
    rw [rightMappingSpaceUpperTriangle_d0 C c.simplex, ← c.d₀]
    rfl
  have hd2_l : (X ⟶[SSet] Y).δ 2 lower = (rightMappingSpaceExtractEdge C e₀₂).edge := by
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (2 : Fin 3)).op lower =
      rightMappingSpaceRawExtraction C e₀₂.edge
    rw [rightMappingSpaceLowerTriangle_d2 C c.simplex, ← c.d₁]
    rfl
  have hx2_eq :
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map
          (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).op c.simplex = x₂ := by
    have hcomp :
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2 =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
    rw [hcomp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    change (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0 c.simplex) = x₂
    rw [c.d₀]
    exact e₁₂.tgt_eq
  have hd0_l : (X ⟶[SSet] Y).δ 0 lower =
      (SSet.Edge.id (rightMappingSpaceRawExtraction C x₂)).edge := by
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 3)).op lower =
      (X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin 1)).op (rightMappingSpaceRawExtraction C x₂)
    rw [rightMappingSpaceLowerTriangle_d0 C c.simplex, hx2_eq]
  have hdiag_src : (X ⟶[SSet] Y).δ 1 diagEdge = rightMappingSpaceRawExtraction C x₀ := by
    have hsim : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 2)).op
        ((X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hsim, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply]
    change (X ⟶[SSet] Y).δ 1 ((X ⟶[SSet] Y).δ 2 upper) = _
    rw [hd2_u]
    exact (rightMappingSpaceExtractEdge C e₀₁).src_eq
  have hdiag_tgt : (X ⟶[SSet] Y).δ 0 diagEdge = rightMappingSpaceRawExtraction C x₂ := by
    have hsim : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; decide
    change (X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin 2)).op
        ((X ⟶[SSet] Y).map (SimplexCategory.δ (1 : Fin 3)).op upper) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hsim, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply]
    change (X ⟶[SSet] Y).δ 0 ((X ⟶[SSet] Y).δ 0 upper) = _
    rw [hd0_u]
    exact (rightMappingSpaceExtractEdge C e₁₂).tgt_eq
  let diag : SSet.Edge (rightMappingSpaceRawExtraction C x₀)
      (rightMappingSpaceRawExtraction C x₂) :=
    SSet.Edge.mk diagEdge hdiag_src hdiag_tgt
  let hUpperComp :
      SSet.Edge.CompStruct
        (rightMappingSpaceExtractEdge C e₀₁)
        (rightMappingSpaceExtractEdge C e₁₂) diag :=
    SSet.Edge.CompStruct.mk upper hd2_u hd0_u rfl
  let hLowerComp :
      SSet.Edge.CompStruct
        (rightMappingSpaceExtractEdge C e₀₂)
        (SSet.Edge.id (rightMappingSpaceRawExtraction C x₂)) diag :=
    SSet.Edge.CompStruct.mk lower hd2_l hd0_l (rightMappingSpaceUpperLower_d1 C c.simplex).symm
  let hFill :
      SSet.Edge.CompStruct
        (rightMappingSpaceExtractEdge C e₀₁)
        (rightMappingSpaceExtractEdge C e₁₂)
        (rightMappingSpaceExtractEdge C e₀₂) :=
    SSet.Edge.CompStruct.ofTruncated
      (SSet.Truncated.Edge.assoc'
        hUpperComp.toTruncated
        (SSet.Truncated.Edge.CompStruct.compId _)
        (SSet.Truncated.Edge.HomotopyL.symm hLowerComp.toTruncated))
  refine ⟨hFill.simplex, fun i ↦ ?_⟩
  fin_cases i
  · change (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1))
        ((X ⟶[SSet] Y).δ 0 hFill.simplex) =
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 0 c.simplex
    rw [hFill.d₀, c.d₀]
    exact coherentArrowRightMappingSpaceMap_rawExtraction_one C e₁₂.edge
  · change (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1))
        ((X ⟶[SSet] Y).δ 1 hFill.simplex) =
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 1 c.simplex
    rw [hFill.d₁, c.d₁]
    exact coherentArrowRightMappingSpaceMap_rawExtraction_one C e₀₂.edge
  · change (coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1))
        ((X ⟶[SSet] Y).δ 2 hFill.simplex) =
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).δ 2 c.simplex
    rw [hFill.d₂, c.d₂]
    exact coherentArrowRightMappingSpaceMap_rawExtraction_one C e₀₁.edge

/-- Any `∂Δ[2]` boundary in `X ⟶[SSet] Y` whose image under `coherentArrowRightMappingSpaceMap C`
extends to a `2`-simplex of `rightMappingSpace (SimplicialNerve C) x y` already extends to a
`2`-simplex of `X ⟶[SSet] Y`. -/
theorem coherentArrowRightMappingSpaceMap_boundary_two_lift {X Y : C}
    (u : (SSet.boundary (2 : ℕ) : SSet.{u}) ⟶ (X ⟶[SSet] Y))
    (v : (Δ[2] : SSet.{u}) ⟶
      rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y))
    (hcomm : (SSet.boundary (2 : ℕ)).ι ≫ v =
      u ≫ coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)) :
    ∃ l : (Δ[2] : SSet.{u}) ⟶ (X ⟶[SSet] Y), (SSet.boundary (2 : ℕ)).ι ≫ l = u := by
  obtain ⟨h, hh⟩ :=
    coherentArrowRightMappingSpaceMap_exists_boundary_lift_two C (SSet.yonedaEquiv v)
  refine ⟨SSet.yonedaEquiv.symm h, ?_⟩
  rw [← cancel_mono (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))]
  rw [Category.assoc, ← hcomm]
  apply SSet.boundary.hom_ext
  intro i
  simp only [SSet.boundary.ι_ι_assoc]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      (SSet.yonedaEquiv.symm h ≫ coherentArrowRightMappingSpaceMap C)) =
    SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ v)
  rw [yonedaEquiv_stdSimplex_map_comp', yonedaEquiv_stdSimplex_map_comp']
  have hnat := ConcreteCategory.congr_hom
    ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).naturality
      (SimplexCategory.δ i).op) h
  simp only [ConcreteCategory.comp_apply] at hnat
  have hyon : SSet.yonedaEquiv (SSet.yonedaEquiv.symm h ≫
      coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)) =
      (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).app (op (SimplexCategory.mk 2)) h := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hyon, ← hnat]
  exact hh i

end BoundaryLiftTwo

/-! ## Section 5: Kan-enriched reductions to `IsBicategoricalEquivalence` -/

section KanReductions

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
  [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)]

/-- On Kan-enriched `C`, `coherentArrowRightMappingSpaceQCatMap C X Y` induces an equivalence of
homotopy categories. -/
theorem coherentArrowRightMappingSpaceQCatMap_hoFunctor_isEquivalence (X Y : C) :
    (SSet.mapHomotopyCategory
      (coherentArrowRightMappingSpaceQCatMap C X Y).hom).IsEquivalence :=
  coherentArrowRightMappingSpaceMap_hoFunctor_isEquivalence C X Y

/-- Mapping-cylinder RLP reduction: if the counit mapping-cylinder projection of
`coherentArrowRightMappingSpaceQCatMap C X Y` has the right lifting property against all
monomorphisms of simplicial sets, then `coherentArrowRightMappingSpaceQCatMap C X Y` is a
bicategorical equivalence. -/
theorem coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP
    (X Y : C)
    (hp : (monomorphisms SSet.{u}).rlp
      (counitMappingCylinderProj (coherentArrowRightMappingSpaceQCatMap C X Y))) :
    IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y) :=
  isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP
    (coherentArrowRightMappingSpaceQCatMap C X Y) hp

/-- Simplicial retraction-homotopy reduction: any simplicial retraction `r` of
`coherentArrowRightMappingSpaceMap C` together with a simplicial homotopy edge from `r ≫ i` to
`𝟙` yields `IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y)`. -/
theorem coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_retract_homotopy
    (X Y : C)
    (r : rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y) ⟶ (X ⟶[SSet] Y))
    (hir : coherentArrowRightMappingSpaceMap C (X := X) (Y := Y) ≫ r = 𝟙 (X ⟶[SSet] Y))
    (e : SSet.Edge
      (SSet.unitHomEquiv
        ((ihom (rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y))).obj
            (rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)))
        (MonoidalClosed.curry' (r ≫ coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))))
      (SSet.unitHomEquiv
        ((ihom (rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y))).obj
            (rightMappingSpace (CategoryTheory.SimplicialNerve C)
              (coherentNerveVertex C X) (coherentNerveVertex C Y)))
        (MonoidalClosed.curry' (𝟙 _)))) :
    IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y) :=
  ⟨bicategoricalEquivalence_of_kan_retract_homotopy
    (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)) r hir e, rfl⟩

end KanReductions

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
